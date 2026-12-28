import DedekindPair.Pair

/-!
# The dihedral group of the square on two pairs of variables, with a twist (no Mathlib)
-/

namespace Dedekind.Fold

open Dedekind.Gram Dedekind.Grid

/-- as `bigIn`, with the meet and join of `a` and its image in place of `a`; `lo` and `hi` are their positions -/
def wrIn (D : Array UInt64) (H lo hi : Array Nat) (dl : Array (Array Nat)) (U V : Array ByteArray) (ci cj : Nat) : Nat :=
  let n := D.size
  let x := D[ci]!; let y := D[cj]!
  let mi := Array.ofFn (n := n) fun t => posOf H (D[lo[t.1]!]! &&& x)
  let mj := Array.ofFn (n := n) fun t => posOf H (D[lo[t.1]!]! &&& y)
  let ui := Array.ofFn (n := n) fun t => posOf H (D[hi[t.1]!]! ||| x)
  let uj := Array.ofFn (n := n) fun t => posOf H (D[hi[t.1]!]! ||| y)
  sumTo n fun j => let l := dl[j]!; triLoop U[mj[j]!]! V[uj[j]!]! mi ui l l.size 0 0

/-- zero outside the elements fixed by the twist -/
def maskF (D : Array UInt64) (Fx G : Array ByteArray) : Array ByteArray :=
  parr D.size fun j => let g := G[j]!; let f := Fx[j]!; brow D.size fun i => if bget f i == 1 then bget g i else 0

/-- the count for the twist `w` and the symmetries `sy`, modulo 256 -/
def wreath (w : Word) (sy : List Word) (N N6 : Nat) : Option Nat :=
  let D := mkD5; let H := mkH D
  let T := sy.map (act5 D H)
  let Rd := mkRedF D.size T
  let st := mkSteps D H; let su := revSt st
  let sw := act5 D H w
  if pairOk N N6 D H && wordOk 6 w && (List.range 64).all (fun x => wQ w (wQ w x) == x) &&
      sy.all (fun u => act5Ok D w u (act5 D H u)) && redOkF D.size T Rd.1 Rd.2 && stepsOk true D st &&
      stepsOk false D su && act5Ok D w w sw then
    let n := D.size
    let Fx := fixT D w
    let dl := parr n (lst true D)
    let U := zetaS n st (maskF D Fx (zetaS n st Fx))
    let V := zetaS n su (maskF D Fx (zetaS n su Fx))
    let lo := Array.ofFn (n := n) fun t => posOf H (D[t.1]! &&& D[sw[t.1]!]!)
    let hi := Array.ofFn (n := n) fun t => posOf H (D[t.1]! ||| D[sw[t.1]!]!)
    some (pairSum n Fx Rd.1 (fun i j => wrIn D H lo hi dl U V i j) % 256)
  else none

end Dedekind.Fold
