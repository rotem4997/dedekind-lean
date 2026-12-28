import DedekindGrid
import DedekindCompute
import DedekindFast
import Std.Data.HashMap

/-!
# Fast evaluation of sums over a lattice of 64-bit masks (no Mathlib)

The lattice is given by the array `D` of its elements, as sets of points of the 6-cube.  Loops are spread over tasks;
`Task.spawn f` is by definition the value of `f`.
-/

namespace Dedekind.Fold

open Dedekind.Gram Dedekind.Grid

/-- `∑ i < n, f i` on 16 tasks -/
@[inline] def psum (n : Nat) (f : Nat → Nat) : Nat :=
  let ts := Array.ofFn (n := 16) fun k => Task.spawn fun _ => sumTo n fun i => if i % 16 = k.1 then f i else 0
  sumTo 16 fun k => (ts[k]!).get

/-- the array of `f i`, `i < n`, on 16 tasks -/
@[inline] def parr {α : Type} [Inhabited α] (n : Nat) (f : Nat → α) : Array α :=
  let ts := Array.ofFn (n := 16) fun k => Task.spawn fun _ =>
    Array.ofFn (n := n) fun i => if i.1 % 16 = k.1 then f i.1 else default
  Array.ofFn (n := n) fun i => (ts[i.1 % 16]!).get[i.1]!

/-- a row of bytes -/
@[inline] def brow (n : Nat) (f : Nat → Nat) : ByteArray := ByteArray.mk (Array.ofFn (n := n) fun i => (f i.1).toUInt8)

@[inline] def bget (b : ByteArray) (i : Nat) : Nat := (b.get! i).toNat

/-! ### Positions of the masks.  Nothing here is trusted: `latOk` checks every use. -/

def slot (m : UInt64) : Nat := ((m * (0x9fb21c651e98df25 : UInt64)) >>> (44 : UInt64)).toNat

/-- open addressing; a slot is a pair (high half and index, low half) -/
def mkH (D : Array UInt64) : Array Nat := Id.run do
  let mut H := Array.replicate 2097152 0
  for i in [0:D.size] do
    let m := D[i]!
    let mut s := slot m
    for _ in [0:4096] do
      if H[2 * s]! = 0 then break
      s := (s + 1) % 1048576
    H := (H.set! (2 * s) ((i + 1) * 4294967296 + (m >>> (32 : UInt64)).toNat)).set! (2 * s + 1) (m &&& (0xffffffff : UInt64)).toNat
  return H

def probe (H : Array Nat) (hi lo : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, s =>
    let a := H[2 * s]!
    -- a shift and a mask: the literal `2 ^ 32` would be built again from a string at each call
    if a &&& 4294967295 = hi && H[2 * s + 1]! = lo then a >>> 32 - 1 else if a = 0 then 0 else probe H hi lo k ((s + 1) % 1048576)

@[inline] def posOf (H : Array Nat) (m : UInt64) : Nat :=
  probe H (m >>> (32 : UInt64)).toNat (m &&& (0xffffffff : UInt64)).toNat H.size (slot m)

/-! ### The masks -/

/-- a word of transpositions on the numbers of the points -/
def wQ (w : Word) (x : Nat) : Nat := w.foldl (fun x t => swapP t.1 t.2 x) x

def pt (m : UInt64) (x : Nat) : Bool := (m >>> x.toUInt64) &&& 1 == 1

/-- the masks of the monotone functions of six variables that are invariant under the words `ws` (not trusted) -/
def mkD (ws : List Word) : Array UInt64 :=
  let pts := (List.range 64).reverse
  let orb (x : Nat) : List Nat := (List.range 6).foldl (fun l _ => (l ++ l.flatMap fun y => ws.map fun w => wQ w y).eraseDups) [x]
  let msk (l : List Nat) : UInt64 := l.foldl (fun m y => m ||| ((1 : UInt64) <<< y.toUInt64)) 0
  let step (S : Array UInt64) (x : Nat) : Array UInt64 :=
    let o := orb x
    if o.any (· > x) then S else
    let mo := msk o
    let up := msk ((o.flatMap fun y => (List.range 6).map fun b => y ||| 1 <<< b).filter fun y => !o.contains y)
    S.foldl (fun R s => if s &&& up == up then R.push (s ||| mo) else R) S
  -- points by falling rank, so that everything above a point comes first
  let ord := (List.range 7).reverse.flatMap fun r => pts.filter fun x => (List.range 6).countP (fun b => x.testBit b) == r
  (ord.foldl step #[0]).qsort (· < ·)

/-- `D` consists of `N` different monotone masks invariant under `ws`, and `posOf` finds each of them -/
def latOk (ws : List Word) (N : Nat) (D : Array UInt64) (H : Array Nat) : Bool :=
  D.size == N && ws.all (wordOk 6) && (List.range N).all fun i =>
    let m := D[i]!
    posOf H m == i &&
    (List.range 64).all fun x => !pt m x ||
      ((List.range 6).all (fun b => x.testBit b || pt m (x ^^^ 2 ^ b)) && ws.all fun w => pt m (wQ w x))

/-! ### Loops.  The flag `b` chooses the order (`true`) or the reversed order (`false`), so that each loop is written once. -/

/-- `x ≤ y`, in the reversed order for `b = false` -/
@[inline] def leB (b : Bool) (x y : UInt64) : Bool := if b then x &&& y == x else x &&& y == y

/-- the meet, in the reversed order for `b = false` -/
@[inline] def opB (b : Bool) (x y : UInt64) : UInt64 := if b then x &&& y else x ||| y

/-- the number of `t` with `X t ≤ m` -/
def cntLoop (b : Bool) (X : Array UInt64) (m : UInt64) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k + 1, i, acc => cntLoop b X m k (i + 1) (acc + if leB b X[i]! m then 1 else 0)

/-- the sum of the `k t` with `X t ≤ m` -/
def addLoop (b : Bool) (X : Array UInt64) (v : Array Nat) (m : UInt64) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k + 1, i, acc => addLoop b X v m k (i + 1) (acc + if leB b X[i]! m then v[i]! else 0)

/-- `∑ a, F (a ⊓ c) * G (a ⊔ c)` -/
def twLoop (D : Array UInt64) (H F G : Array Nat) (c : UInt64) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k + 1, i, acc =>
    twLoop D H F G c k (i + 1) (acc + F[posOf H (D[i]! &&& c)]! * G[posOf H (D[i]! ||| c)]!)

/-- `∑ t, P (l t) * Q (l t)` for rows of bytes -/
def dotLoop (P Q : ByteArray) (l : Array Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k + 1, i, acc => dotLoop P Q l k (i + 1) (acc + bget P l[i]! * bget Q l[i]!)

/-- `∑ b, P (m b) * Q (j b)` for rows of bytes -/
def rowLoop (P Q : ByteArray) (m j : Array Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k + 1, i, acc => rowLoop P Q m j k (i + 1) (acc + bget P m[i]! * bget Q j[i]!)

/-! ### Maps from `[3]²`, with a twist -/

/-- the elements fixed by `sg` -/
def fixd (N : Nat) (sg : Array Nat) : Array Nat := ((List.range N).filter fun i => sg[i]! == i).toArray

/-- one half of the sum: `u ↦ ∑ p ≤ u, #{x ≤ p ⊓ σ p : σ x = x}` modulo 256 -/
def half1 (b : Bool) (D : Array UInt64) (H sg fx : Array Nat) : Array Nat :=
  let N := D.size
  let X := fx.map fun i => D[i]!
  let h := parr N fun w => cntLoop b X D[w]! fx.size 0 0
  let k := parr N fun p => h[posOf H (opB b D[p]! D[sg[p]!]!)]!
  parr N fun u => addLoop b D k D[u]! N 0 0 % 256

/-- the number of twisted maps modulo 256 (as a sum that is only correct modulo 256) -/
def twist (D : Array UInt64) (H sg : Array Nat) : Nat :=
  let fx := fixd D.size sg
  let F := half1 true D H sg fx
  let G := half1 false D H sg fx
  psum fx.size fun t => twLoop D H F G D[fx[t]!]! D.size 0 0

/-- the masks after the permutation `w` of the variables, as positions -/
def sgT (D : Array UInt64) (H : Array Nat) (w : Word) : Array Nat :=
  parr D.size fun i =>
    let m := D[i]!
    posOf H ((List.range 64).foldl (fun s x => if pt m (wQ w x) then s ||| ((1 : UInt64) <<< x.toUInt64) else s) 0)

/-- `sg` is the permutation of the masks given by `w`, and it is an involution -/
def sgOk (D : Array UInt64) (sg : Array Nat) (w : Word) : Bool :=
  wordOk 6 w && (List.range D.size).all fun i => decide (sg[i]! < D.size) && sg[sg[i]!]! == i &&
    (List.range 64).all fun x => pt D[sg[i]!]! x == pt D[i]! (wQ w x)

/-! ### Maps from `[3]²` -/

/-- the elements below `u` -/
def lst (b : Bool) (D : Array UInt64) (u : Nat) : Array Nat :=
  ((List.range D.size).filter fun x => leB b D[x]! D[u]!).toArray

/-- `∑ x ≤ u ⊓ v, #[x, u] * #[x, v]`, modulo 256 -/
def quadB (b : Bool) (D : Array UInt64) (H : Array Nat) : Array ByteArray :=
  let N := D.size
  let dl := parr N (lst b D)
  let I := parr N fun u =>
    let X := dl[u]!.map fun i => D[i]!
    brow N fun x => if leB b D[x]! D[u]! then cntLoop (!b) X D[x]! X.size 0 0 else 0
  parr N fun u => let Iu := I[u]!; brow N fun v =>
    let l := dl[posOf H (opB b D[u]! D[v]!)]!; dotLoop Iu I[v]! l l.size 0 0

/-- the number of monotone maps from `[3]²` modulo 256 (as a sum that is only correct modulo 256) -/
def gridB (D : Array UInt64) (H : Array Nat) : Nat :=
  let N := D.size
  let F := quadB true D H
  let G := quadB false D H
  psum N fun c =>
    let m := Array.ofFn (n := N) fun a => posOf H (D[a.1]! &&& D[c]!)
    let j := Array.ofFn (n := N) fun a => posOf H (D[a.1]! ||| D[c]!)
    sumTo N fun a => rowLoop F[m[a]!]! G[j[a]!]! m j N 0 0

/-- everything needed: the masks and the table of positions -/
def gridL (ws : List Word) (N : Nat) : Option Nat :=
  let D := mkD ws; let H := mkH D
  if latOk ws N D H then some (gridB D H % 256) else none

def twistL (ws : List Word) (N : Nat) (w : Word) : Option Nat :=
  let D := mkD ws; let H := mkH D
  let sg := sgT D H w
  if latOk ws N D H && sgOk D sg w then some (twist D H sg % 256) else none

end Dedekind.Fold
