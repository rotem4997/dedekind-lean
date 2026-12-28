import DedekindPair.PairS
import DedekindPair.Klein

/-!
# Two swaps and duality: a sum over pairs of functions of six variables (no Mathlib)
-/

namespace Dedekind.Fold

open Dedekind.Gram Dedekind.Grid

/-- position of the dual of `D i`, composed with `w` (not trusted) -/
def dualT (D : Array UInt64) (H : Array Nat) (w : Word) : Array Nat :=
  Array.ofFn (n := D.size) fun i => let m := D[i.1]!
    posOf H ((List.range 32).foldl (fun s x => if pt m (wQ w x ^^^ 31) then s else s ||| ((1 : UInt64) <<< x.toUInt64)) 0)

def dualOk (D : Array UInt64) (w : Word) (T : Array Nat) : Bool :=
  wordOk 6 w && ((List.range 64).all fun x => wQ w (wQ w x) == x) &&
  ((List.range 32).all fun x => decide (wQ w x < 32) && wQ w (x + 32) == wQ w x + 32) &&
  ((List.range D.size).all fun i => decide (T[i]! < D.size) &&
    (List.range 32).all fun x => pt D[T[i]!]! x == !pt D[i]! (wQ w x ^^^ 31)) &&
  (List.range D.size).all fun i => (List.range D.size).all fun j => val6 D T[j]! T[i]! == val6 D i j

/-- entry `x` becomes `c (m x)`, for `x` in the list -/
def fillL (c : ByteArray) (m l : Array Nat) : Nat → Nat → ByteArray → ByteArray
  | 0, _, v => v
  | k + 1, i, v => let x := l[i]!; fillL c m l k (i + 1) (v.set! x (c.get! m[x]!))

/-- the last sum, over the first halves `k` in the list `l` -/
def quadRow (ok : Array Bool) (T m j l : Array Nat) (v U S : ByteArray) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | r + 1, i, acc => let k := l[i]!
    quadRow ok T m j l v U S r (i + 1) (if ok[k]! then acc + bget v T[k]! * (bget U m[k]! * bget S j[k]!) else acc)

def wt (a b : Nat) : Nat := if b < a then 2 else if a = b then 1 else 0

/-- the sum over all `q = (q0, q1)` for `p = (p0, p1)` -/
def quadIn (D : Array UInt64) (H T kp st : Array Nat) (dl M : Array (Array Nat)) (C U S : Array ByteArray) (z : ByteArray)
    (p0 p1 : Nat) : Nat :=
  let n := D.size
  let x := D[p0]!; let y := D[p1]!
  if leB true x D[T[p1]!]! then
    let st' := st.filter fun e => leB true y D[stB e]!
    let up := ((List.range n).filter fun k => leB true y D[k]!).toArray
    let ok := Array.ofFn (n := n) fun k => leB true y D[T[k.1]!]!
    let m := Array.ofFn (n := n) fun k => posOf H (x &&& D[k.1]!)
    let j := Array.ofFn (n := n) fun k => posOf H (x ||| D[k.1]!)
    let c := C[p0]!
    sumTo n fun q1 => if decide (kp[q1]! ≤ kp[p1]!) && leB true x D[T[q1]!]! then
      let v := runSt st' st'.size 0 (fillL c M[T[q1]!]! up up.size 0 z)
      wt kp[p1]! kp[q1]! * quadRow ok T m j dl[q1]! v U[posOf H (y &&& D[q1]!)]! S[posOf H (y ||| D[q1]!)]! dl[q1]!.size 0 0
      else 0
  else 0

def popc (m : UInt64) : Nat := (List.range 32).foldl (fun s x => if pt m x then s + 1 else s) 0

/-- the count, modulo 256 -/
def quad (w : Word) (sy : List Word) (N N6 : Nat) : Option Nat :=
  let D := mkD5; let H := mkH D
  let As := sy.map (act5 D H)
  let Rd := mkRedF D.size As
  let T := dualT D H w
  let kp := D.map popc
  let st := mkSteps D H; let su := revSt st
  if pairOk N N6 D H && dualOk D w T && sy.all (fun u => act5Ok D w u (act5 D H u)) && redOkF D.size As Rd.1 Rd.2 &&
      As.all (fun s => (List.range D.size).all fun i => kp[s[i]!]! == kp[i]!) && stepsOk true D st && stepsOk false D su then
    let n := D.size
    let Fx := allT D
    let dl := parr n (lst true D)
    let U := zetaS n st Fx
    let S := zetaS n su (fixDT D w)
    let C := ivT D st
    let M := meetT D H
    let z := brow n fun _ => 0
    some (pairSum n Fx Rd.1 (fun i j => quadIn D H T kp st dl M C U S z i j) % 256)
  else none

end Dedekind.Fold
