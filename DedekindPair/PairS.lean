import DedekindPair.Pair

/-!
# Exchange of two swaps together with duality, on all monotone functions of six variables (no Mathlib)
-/

namespace Dedekind.Fold

open Dedekind.Gram Dedekind.Grid

/-- is the function fixed by the word `w` followed by duality? -/
def fixD (D : Array UInt64) (w : Word) (i j : Nat) : Bool :=
  let m := mask6 D i j
  (List.range 64).all fun x => pt m (wQ w x ^^^ 63) == !pt m x

/-- the elements fixed by `w` followed by duality, as a table of `0` and `1` -/
def fixDT (D : Array UInt64) (w : Word) : Array ByteArray :=
  parr D.size fun j => brow D.size fun i => if val6 D i j && fixD D w i j then 1 else 0

/-- for each `i ≤ x`, the elements of its list `l` that are at most `x` -/
def cutL (D : Array UInt64) (l : Array (Array Nat)) (x : UInt64) : Array (Array Nat) :=
  Array.ofFn (n := D.size) fun i => if leB true D[i.1]! x then l[i.1]!.filter (fun k => leB true D[k]! x) else #[]

/-- in the rows `≤ y`, the sums over the lists -/
def cutZ (D : Array UInt64) (l : Array (Array Nat)) (y : UInt64) (G : Array ByteArray) : Array ByteArray :=
  Array.ofFn (n := D.size) fun r => if leB true D[r.1]! y then
    let g := G[r.1]!; brow D.size fun c => let l := l[c]!; rowSum g l l.size 0 0 else ByteArray.empty

def cutT (D : Array UInt64) (x : UInt64) (G : Array ByteArray) : Array ByteArray :=
  Array.ofFn (n := D.size) fun r => if leB true D[r.1]! x then brow D.size fun c => bget G[c]! r else ByteArray.empty

/-- `∑ x ≤ c, (∑ p ∈ [x, c], S p)²` for `c = (ci, cj)` -/
def dualIn (D : Array UInt64) (ul : Array (Array Nat)) (S : Array ByteArray) (ci cj : Nat) : Nat :=
  let x := D[ci]!; let y := D[cj]!
  let K := cutZ D (cutL D ul y) x (cutT D x (cutZ D (cutL D ul x) y S))
  sumTo D.size fun j => if leB true D[j]! y then
    sumTo D.size fun i => if leB true D[i]! x && val6 D i j then let k := bget K[i]! j; k * k else 0 else 0

/-- the twisted dual maps from `[3]²` to all monotone functions of six variables, twist `w`, symmetries `sy`; modulo 256 -/
def bigTwD (w : Word) (sy : List Word) (N N6 : Nat) : Option Nat :=
  let D := mkD5; let H := mkH D
  let T := sy.map (act5 D H)
  let Rd := mkRedF D.size T
  let su := revSt (mkSteps D H)
  if pairOk N N6 D H && wordOk 6 w && (List.range 64).all (fun x => wQ w (wQ w x) == x) &&
      sy.all (fun u => act5Ok D w u (act5 D H u)) && redOkF D.size T Rd.1 Rd.2 &&
      stepsOk false D su then
    let n := D.size
    let Fx := fixDT D w
    let ul := parr n (lst false D)
    let S := maskT D (zetaS n su Fx)
    some (pairSum n Fx Rd.1 (fun i j => dualIn D ul S i j) % 256)
  else none

end Dedekind.Fold
