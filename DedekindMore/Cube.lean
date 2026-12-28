import DedekindTwo.TwoSym

/-!
# Three swaps: a sum over the centre of `[3]²` of a sum of squares (no Mathlib)

For the centre `c` there is a table with a row for each element below `c` and a column for each element above `c`.
Sums over intervals are made by adding rows to each other, for one join-prime element at a time.  A row is one natural
number, so an addition of rows is one addition of large numbers and one mask.
-/

namespace Dedekind.Fold

open Dedekind.Gram Dedekind.Grid

/-! ### Rows of numbers modulo 128, each row in one natural number with 8 bits for an entry -/

/-- the row of `m` entries with all bits but the highest set -/
def maskL (m : Nat) : Nat := (2 ^ (8 * m) - 1) / 255 * 127

/-- one join-prime element: rows from `t` on -/
def stepR (nx lo ix : Array Nat) (l M : Nat) : Nat → Nat → Array Nat → Array Nat
  | 0, _, v => v
  | k + 1, t, v =>
    let a := ix[nx[lo[t]!]!]!
    stepR nx lo ix l M k (t + 1) (if a < l then v.set! t ((v[t]! + v[a]!) &&& M) else v)

/-- all join-prime elements from number `k` on -/
def zetaR (nx : Array (Array Nat)) (lo ix : Array Nat) (l M : Nat) : Nat → Nat → Array Nat → Array Nat
  | 0, _, v => v
  | m + 1, k, v => zetaR nx lo ix l M m (k + 1) (stepR nx[k]! lo ix l M l 0 v)

/-- add row `t ⊔ c` of `R` to row `t ⊓ c` -/
def cenT (b : Bool) (D : Array UInt64) (H ix1 ix2 R : Array Nat) (c : UInt64) (M : Nat) : Nat → Nat → Array Nat → Array Nat
  | 0, _, v => v
  | k + 1, t, v =>
    let p := ix1[posOf H (opB b D[t]! c)]!
    cenT b D H ix1 ix2 R c M k (t + 1) (v.set! p ((v[p]! + R[ix2[posOf H (opB (!b) D[t]! c)]!]!) &&& M))

/-- the sum of the squares of the `k` lowest entries of a word -/
def sq8 : Nat → UInt64 → Nat → Nat
  | 0, _, acc => acc
  | k + 1, x, acc => let a := (x &&& 255).toNat; sq8 k (x >>> 8) (acc + a * a)

/-- the sum of the squares of `32 * 2 ^ k` entries, for the list of the places to cut -/
def sqN : List (Nat × Nat) → Nat → Nat
  | [], v => sq8 8 (v >>> 192).toUInt64 (sq8 8 (v >>> 128).toUInt64 (sq8 8 (v >>> 64).toUInt64 (sq8 8 v.toUInt64 0)))
  | (h, m) :: l, v => if v = 0 then 0 else sqN l (v >>> h) + sqN l (v &&& m)

/-- the places to cut, `k` times, the largest one first -/
def cuts : Nat → List (Nat × Nat)
  | 0 => []
  | k + 1 => (256 * 2 ^ k, 2 ^ (256 * 2 ^ k) - 1) :: cuts k

/-- the places in the list `f` -/
def placeL (f : Array Nat) : Nat → Nat → Array Nat → Array Nat
  | 0, _, a => a
  | k + 1, i, a => placeL f k (i + 1) (a.set! f[i]! i)

/-- the term of the centre `c`; `f1` are the elements below it and `f2` the elements above it -/
def cubeB (b : Bool) (D : Array UInt64) (H : Array Nat) (nx : Array (Array Nat)) (cs : List (Nat × Nat)) (c : UInt64)
    (f1 f2 : Array Nat) : Nat :=
  let l1 := f1.size; let l2 := f2.size
  let ix1 := placeL f1 l1 0 (Array.replicate (D.size + 1) l1)
  let ix2 := placeL f2 l2 0 (Array.replicate (D.size + 1) l2)
  let M := maskL l2
  let R := zetaR nx f2 ix2 l2 M nx.size 0 (zetaR nx f2 ix2 l2 M nx.size 0 (Array.ofFn (n := l2) fun q => 1 <<< (8 * q.1)))
  let v := cenT b D H ix1 ix2 R c M D.size 0 (Array.replicate l1 0)
  let v := zetaR nx f1 ix1 l1 M nx.size 0 (zetaR nx f1 ix1 l1 M nx.size 0 v)
  sumTo l1 fun t => sqN cs v[t]!

/-- the term of the centre `m`; the shorter side is packed -/
def cubeIn (D : Array UInt64) (H : Array Nat) (n1 n2 : Array (Array Nat)) (cs : List (Nat × Nat)) (m : Nat) : Nat :=
  let c := D[m]!
  let f1 := sel D.size fun i => leB true D[i]! c
  let f2 := sel D.size fun i => leB false D[i]! c
  if f2.size ≤ f1.size then cubeB true D H n1 cs c f1 f2 else cubeB false D H n2 cs c f2 f1

/-- the sum over the centres; a function of its own, so that the tables are made once -/
@[noinline] def cubeSum (D : Array UInt64) (H R : Array Nat) (n1 n2 : Array (Array Nat)) (cs : List (Nat × Nat)) : Nat :=
  redSum D.size R (cubeIn D H n1 n2 cs)

/-- for each join-prime element `J k`, the elements that it covers something for: `x ↦ x ⊔ J k` -/
def nxT (b : Bool) (D : Array UInt64) (H J : Array Nat) : Array (Array Nat) :=
  parr J.size fun k => Array.ofFn (n := D.size) fun i =>
    if !leB b D[J[k]!]! D[i.1]! && (List.range J.size).all (fun l => l == k || !leB b D[J[l]!]! D[J[k]!]! || leB b D[J[l]!]! D[i.1]!)
    then posOf H (opB (!b) D[i.1]! D[J[k]!]!) else D.size

/-- `J` are join-prime elements, `M` the largest elements not above them, and every element is a join of some of the `J` -/
def primOk (b : Bool) (D : Array UInt64) (J M : Array Nat) : Bool :=
  (List.range J.size).all (fun k => decide (J[k]! < D.size) && decide (M[k]! < D.size) && !leB b D[J[k]!]! D[M[k]!]! &&
    (List.range J.size).all (fun l => l == k || !leB b D[J[l]!]! D[J[k]!]! || decide (k < l)) &&
    (List.range D.size).all fun i => leB b D[J[k]!]! D[i]! || leB b D[i]! D[M[k]!]!) &&
  (List.range D.size).all fun i =>
    J.foldl (fun m j => if leB b D[j]! D[i]! then opB (!b) m D[j]! else m) (if b then 0 else 0xffffffffffffffff) == D[i]!

/-- the join-prime elements and their partners (not trusted) -/
def mkPrim (D : Array UInt64) (H : Array Nat) : Array Nat × Array Nat :=
  let l := (List.range 64).map fun x =>
    (D.foldl (fun m d => if pt d x then m &&& d else m) 0xffffffffffffffff, D.foldl (fun m d => if pt d x then m else m ||| d) 0)
  let wt (m : UInt64) : Nat := (List.range 64).countP (pt m)
  let l := (l.eraseDups).toArray.qsort fun p q => wt p.1 > wt q.1
  (l.map fun p => posOf H p.1, l.map fun p => posOf H p.2)

/-- the maps from `[3]²` to the lattice given by `ws`, with symmetries `sy`, modulo 256 -/
def cube (ws sy : List Word) (N : Nat) : Option Nat :=
  let D := mkD ws; let H := mkH D
  let T := sy.map (sgT D H)
  let Rd := mkRed D.size T
  let P := mkPrim D H
  let J := P.1; let M := P.2
  if latOk ws N D H && sy.all (fun w => sgOk D (sgT D H w) w) && redOk D.size T Rd.1 Rd.2 && primOk true D J M &&
      primOk false D M.reverse J.reverse then
    let n1 := nxT true D H J
    let n2 := nxT false D H M.reverse
    let cs := cuts 13
    if D.size ≤ 32 * 2 ^ 13 then some (cubeSum D H Rd.1 n1 n2 cs % 256) else none
  else none

end Dedekind.Fold
