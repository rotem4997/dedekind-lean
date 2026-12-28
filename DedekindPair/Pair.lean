import DedekindPair.Steps

/-!
# Sums over all monotone functions of six variables, as pairs of functions of five variables (no Mathlib)

`D` lists the monotone functions of five variables as 32-bit masks; a function of six variables is a pair `(i, j)` with
`D i ⊆ D j`, its values at the last variable `0` and `1`.  A table is an array of rows of bytes: entry `i` of row `j`.
-/

namespace Dedekind.Fold

open Dedekind.Gram Dedekind.Grid

/-- the masks of the monotone functions of five variables (not trusted) -/
def mkD5 : Array UInt64 :=
  (List.range 5).foldl (fun S k => S.flatMap fun hi => (S.filter fun lo => lo &&& hi == lo).map fun lo =>
    lo ||| (hi <<< (2 ^ k).toUInt64)) #[0, 1]

def mask6 (D : Array UInt64) (i j : Nat) : UInt64 := D[i]! ||| (D[j]! <<< (32 : UInt64))

@[inline] def val6 (D : Array UInt64) (i j : Nat) : Bool := leB true D[i]! D[j]!

/-- the masks are right, `N` of them, `N6` pairs, and `posOf` finds every meet and join -/
def pairOk (N N6 : Nat) (D : Array UInt64) (H : Array Nat) : Bool :=
  D.size == N && ((List.range N).all fun i =>
    posOf H D[i]! == i && D[i]! >>> (32 : UInt64) == 0 &&
    (List.range 32).all fun x => !pt D[i]! x || (List.range 5).all fun b => x.testBit b || pt D[i]! (x ^^^ 2 ^ b)) &&
  ((List.range N).all fun i => (List.range N).all fun j =>
    let a := posOf H (D[i]! &&& D[j]!); let o := posOf H (D[i]! ||| D[j]!)
    decide (a < N) && D[a]! == D[i]! &&& D[j]! && decide (o < N) && D[o]! == D[i]! ||| D[j]!) &&
  (sumTo N fun j => sumTo N fun i => if val6 D i j then 1 else 0) == N6

/-- `∑ t, P (l t)` for a row of bytes -/
def rowSum (P : ByteArray) (l : Array Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k + 1, i, acc => rowSum P l k (i + 1) (acc + bget P l[i]!)

/-- in each row, the sums over everything below -/
def rowZ (n : Nat) (dl : Array (Array Nat)) (G : Array ByteArray) : Array ByteArray :=
  parr n fun r => let g := G[r]!; brow n fun c => let l := dl[c]!; rowSum g l l.size 0 0

/-- zero outside the pairs `D i ⊆ D j` -/
def maskT (D : Array UInt64) (G : Array ByteArray) : Array ByteArray :=
  parr D.size fun j => let g := G[j]!; brow D.size fun i => if val6 D i j then bget g i else 0

/-- `∑ t, P (m (l t)) * Q (j (l t))` -/
def triLoop (P Q : ByteArray) (m j l : Array Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k + 1, i, acc => let a := l[i]!; triLoop P Q m j l k (i + 1) (acc + bget P m[a]! * bget Q j[a]!)

/-- `∑ a, U (a ⊓ c) * V (a ⊔ c)` for `c = (ci, cj)` -/
def bigIn (D : Array UInt64) (H : Array Nat) (dl : Array (Array Nat)) (U V : Array ByteArray) (ci cj : Nat) : Nat :=
  let n := D.size
  let x := D[ci]!; let y := D[cj]!
  let mi := Array.ofFn (n := n) fun t => posOf H (D[t.1]! &&& x)
  let mj := Array.ofFn (n := n) fun t => posOf H (D[t.1]! &&& y)
  let ui := Array.ofFn (n := n) fun t => posOf H (D[t.1]! ||| x)
  let uj := Array.ofFn (n := n) fun t => posOf H (D[t.1]! ||| y)
  sumTo n fun j => let l := dl[j]!; triLoop U[mj[j]!]! V[uj[j]!]! mi ui l l.size 0 0

/-- is the function fixed by the word `w`? -/
def fix6 (D : Array UInt64) (w : Word) (i j : Nat) : Bool :=
  let m := mask6 D i j
  (List.range 64).all fun x => pt m (wQ w x) == pt m x

/-- the elements fixed by `w`, as a table of `0` and `1` -/
def fixT (D : Array UInt64) (w : Word) : Array ByteArray :=
  parr D.size fun j => brow D.size fun i => if val6 D i j && fix6 D w i j then 1 else 0

/-- the action of a word in the first five variables on the masks -/
def act5 (D : Array UInt64) (H : Array Nat) (w : Word) : Array Nat :=
  Array.ofFn (n := D.size) fun i =>
    let m := D[i.1]!
    posOf H ((List.range 32).foldl (fun s x => if pt m (wQ w x) then s ||| ((1 : UInt64) <<< x.toUInt64) else s) 0)

/-- `s` is that action, on both halves of the 6-cube, and `u` commutes with `w` -/
def act5Ok (D : Array UInt64) (w u : Word) (s : Array Nat) : Bool :=
  wordOk 6 u && ((List.range 32).all fun x => decide (wQ u x < 32) && wQ u (x + 32) == wQ u x + 32) &&
  ((List.range 64).all fun x => wQ u (wQ w x) == wQ w (wQ u x)) &&
  ((List.range D.size).all fun i => decide (s[i]! < D.size) &&
    (List.range 32).all fun x => pt D[s[i]!]! x == pt D[i]! (wQ u x)) &&
  (List.range D.size).all fun i => (List.range D.size).all fun j => val6 D s[i]! s[j]! == val6 D i j

/-- a map of the pairs, numbered `j * n + i` -/
@[inline] def pmap (n : Nat) (s : Array Nat) (e : Nat) : Nat := s[e / n]! * n + s[e % n]!

def mkRedF (n : Nat) (T : List (Array Nat)) : Array Nat × Array Nat := Id.run do
  let N := n * n
  let mut R := Array.replicate N N
  let mut d := Array.replicate N 0
  for i in [0:N] do
    if R[i]! == N then
      R := R.set! i i
      let mut q := #[i]
      let mut k := 0
      while k < q.size do
        let x := q[k]!
        k := k + 1
        for s in T do
          let y := pmap n s x
          if R[y]! == N then
            R := R.set! y i
            d := d.set! y (d[x]! + 1)
            q := q.push y
  return (R, d)

def redOkF (n : Nat) (T : List (Array Nat)) (R d : Array Nat) : Bool :=
  (List.range (n * n)).all fun i => R[i]! == i || T.any fun s =>
    let y := pmap n s i; R[y]! == R[i]! && decide (d[y]! < d[i]!)

/-- `∑ F i j` over the pairs with `Fx i j = 1`, evaluated at the representatives, modulo 256 -/
@[inline] def pairSum (n : Nat) (Fx : Array ByteArray) (R : Array Nat) (F : Nat → Nat → Nat) : Nat :=
  let V := parr n fun j => let fx := Fx[j]!; brow n fun i => if bget fx i == 1 && R[j * n + i]! == j * n + i then F i j else 0
  sumTo n fun j => let fx := Fx[j]!; sumTo n fun i => if bget fx i == 1 then let r := R[j * n + i]!; bget V[r / n]! (r % n) else 0

/-- the twisted maps from `[3]²` to all monotone functions of six variables, twist `w`, symmetries `sy`; modulo 256 -/
def bigTw (w : Word) (sy : List Word) (N N6 : Nat) : Option Nat :=
  let D := mkD5; let H := mkH D
  let T := sy.map (act5 D H)
  let Rd := mkRedF D.size T
  let st := mkSteps D H; let su := revSt st
  if pairOk N N6 D H && wordOk 6 w && (List.range 64).all (fun x => wQ w (wQ w x) == x) &&
      sy.all (fun u => act5Ok D w u (act5 D H u)) && redOkF D.size T Rd.1 Rd.2 && stepsOk true D st &&
      stepsOk false D su then
    let n := D.size
    let Fx := fixT D w
    let dl := parr n (lst true D)
    let U := zetaS n st (maskT D (zetaS n st Fx))
    let V := zetaS n su (maskT D (zetaS n su Fx))
    some (pairSum n Fx Rd.1 (fun i j => bigIn D H dl U V i j) % 256)
  else none

end Dedekind.Fold
