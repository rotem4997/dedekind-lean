import DedekindPair.Pair

/-!
# Four variables permuted by the regular Klein four-group, and one more word on the other six (no Mathlib)
-/

namespace Dedekind.Fold

open Dedekind.Gram Dedekind.Grid

/-- the functions of five variables fixed by `w` (not trusted) -/
def mkD5w (w : Word) : Array UInt64 := mkD5.filter fun m => (List.range 32).all fun x => pt m (wQ w x) == pt m x

/-- `w` moves only the first five variables and fixes all masks -/
def invOk (D : Array UInt64) (w : Word) : Bool :=
  wordOk 6 w && ((List.range 64).all fun x => wQ w (wQ w x) == x) &&
  ((List.range 32).all fun x => decide (wQ w x < 32) && wQ w (x + 32) == wQ w x + 32) &&
  (List.range D.size).all fun i => (List.range 32).all fun x => pt D[i]! (wQ w x) == pt D[i]! x

/-- as `mkSteps`, for masks fixed by `w`: a point is removed together with its image (not trusted, see `stepsOk`) -/
def mkStepsW (D : Array UInt64) (H : Array Nat) (w : Word) : Array Nat := Id.run do
  let mut s := #[]
  for c in [0:32] do
    let x := 31 - c
    if wQ w x ≤ x then
      let b := ((1 : UInt64) <<< x.toUInt64) ||| ((1 : UInt64) <<< (wQ w x).toUInt64)
      for i in [0:D.size] do
        let m := D[i]!
        if m &&& b != 0 then
          let k := posOf H (m ^^^ b)
          if k < D.size && D[k]! == m ^^^ b then s := s.push (i * 8192 + k)
  return s

/-- `val6` as a table -/
def allT (D : Array UInt64) : Array ByteArray := parr D.size fun j => brow D.size fun i => if val6 D i j then 1 else 0

/-- entry `k` of row `i`: the number of elements between `D i` and `D k` -/
def ivT (D : Array UInt64) (st : Array Nat) : Array ByteArray :=
  rowS D.size st (parr D.size fun i => brow D.size fun k => if leB true D[i]! D[k]! then 1 else 0)

def meetT (D : Array UInt64) (H : Array Nat) : Array (Array Nat) :=
  parr D.size fun i => Array.ofFn (n := D.size) fun k => posOf H (D[k.1]! &&& D[i]!)

/-- `∑ v, |↓u| * |↑v| * #[u, v]³` for `u = (u0, u1)` -/
def kleinIn (D : Array UInt64) (dl M : Array (Array Nat)) (C U V : Array ByteArray) (u0 u1 : Nat) : Nat :=
  let ls := Array.ofFn (n := D.size) fun v1 => dl[v1.1]!.filter fun k => leB true D[u1]! D[k]!
  let c := C[u0]!
  let d := bget U[u1]! u0
  sumTo D.size fun v1 => if leB true D[u1]! D[v1]! then
    let l := ls[v1]!
    sumTo D.size fun v0 => if leB true D[u0]! D[v0]! && val6 D v0 v1 then
      let m := M[v0]!
      let k := rowSum2 c m l l.size 0 0
      d * bget V[v1]! v0 * (k * k * k) else 0 else 0
where
  /-- `∑ t, P (m (l t))` -/
  rowSum2 (P : ByteArray) (m l : Array Nat) : Nat → Nat → Nat → Nat
    | 0, _, acc => acc
    | k + 1, i, acc => rowSum2 P m l k (i + 1) (acc + bget P m[l[i]!]!)

/-- the count, modulo 256 -/
def klein (w : Word) (sy : List Word) (N N6 : Nat) : Option Nat :=
  let D := mkD5w w; let H := mkH D
  let T := sy.map (act5 D H)
  let Rd := mkRedF D.size T
  let st := mkStepsW D H w; let su := revSt st
  if pairOk N N6 D H && invOk D w && sy.all (fun u => act5Ok D w u (act5 D H u)) && redOkF D.size T Rd.1 Rd.2 &&
      stepsOk true D st && stepsOk false D su then
    let n := D.size
    let Fx := allT D
    let dl := parr n (lst true D)
    let U := zetaS n st Fx
    let V := zetaS n su Fx
    let C := ivT D st
    let M := meetT D H
    some (pairSum n Fx Rd.1 (fun i j => kleinIn D dl M C U V i j) % 256)
  else none

end Dedekind.Fold
