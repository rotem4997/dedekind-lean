import DedekindHalf.Fold

/-!
# Two commuting twists: the sums of `Dedekind.TwoTwist`, evaluated on 64-bit masks (no Mathlib)
-/

namespace Dedekind.Fold

open Dedekind.Gram Dedekind.Grid

/-- the indices below `N` with `P`, in order -/
def sel (N : Nat) (P : Nat → Bool) : Array Nat := ((List.range N).filter P).toArray

/-- row `k`, entry `t`: the number of `c` in `f` with `x t ≤ c ≤ u k`, modulo 256 (`x t` in `f0`, `u k` in `f`) -/
def itab (b : Bool) (D : Array UInt64) (f0 f : Array Nat) : Array ByteArray :=
  parr f.size fun k =>
    let u := D[f[k]!]!
    let X := (sel f.size fun c => leB b D[f[c]!]! u).map fun c => D[f[c]!]!
    brow f0.size fun t => let x := D[f0[t]!]!; if leB b x u then cntLoop (!b) X x X.size 0 0 else 0

/-- row `i`, entry `j`: `∑ x ∈ f0, #[x, f1 i] * #[x, f2 j]`, modulo 256 -/
def stab (b : Bool) (D : Array UInt64) (f0 f1 f2 : Array Nat) : Array ByteArray :=
  let I1 := itab b D f0 f1
  let I2 := itab b D f0 f2
  parr f1.size fun i =>
    let P := I1[i]!
    let u := D[f1[i]!]!
    let l := sel f0.size fun t => leB b D[f0[t]!]! u
    brow f2.size fun j => dotLoop P I2[j]! l l.size 0 0

/-- the places of the indices in the list `f` (not trusted, see `ixOk`) -/
def mkIx (N : Nat) (f : Array Nat) : Array Nat := Id.run do
  let mut a := Array.replicate N 0
  for k in [0:f.size] do a := a.set! f[k]! k
  return a

def ixOk (f ix : Array Nat) : Bool := (List.range f.size).all fun k => ix[f[k]!]! == k

/-- the sum over the middle value, the two tables given -/
def twoSum (D : Array UInt64) (H sg tg f0 ix1 ix2 : Array Nat) (A B : Array ByteArray) : Nat :=
  let n := f0.size
  psum D.size fun m =>
    let u1 := D[posOf H (D[m]! &&& D[sg[m]!]!)]!
    let u2 := D[posOf H (D[m]! &&& D[tg[m]!]!)]!
    let v1 := D[posOf H (D[m]! ||| D[sg[m]!]!)]!
    let v2 := D[posOf H (D[m]! ||| D[tg[m]!]!)]!
    let a1 := Array.ofFn (n := n) fun t => ix1[posOf H (u1 &&& D[f0[t.1]!]!)]!
    let a2 := Array.ofFn (n := n) fun t => ix2[posOf H (u2 &&& D[f0[t.1]!]!)]!
    let b1 := Array.ofFn (n := n) fun t => ix1[posOf H (v1 ||| D[f0[t.1]!]!)]!
    let b2 := Array.ofFn (n := n) fun t => ix2[posOf H (v2 ||| D[f0[t.1]!]!)]!
    sumTo n fun q => rowLoop A[a1[q]!]! B[b2[q]!]! a2 b1 n 0 0

/-- everything, modulo 256; `w1` acts with the first swap and `w2` with the second -/
def twoL (ws : List Word) (N : Nat) (w1 w2 : Word) : Option Nat :=
  let D := mkD ws; let H := mkH D
  let sg := sgT D H w1; let tg := sgT D H w2
  let f1 := fixd D.size sg; let f2 := fixd D.size tg
  let f0 := sel D.size fun i => sg[i]! == i && tg[i]! == i
  let ix1 := mkIx D.size f1; let ix2 := mkIx D.size f2
  if latOk ws N D H && sgOk D sg w1 && sgOk D tg w2 && (List.range D.size).all (fun i => sg[tg[i]!]! == tg[sg[i]!]!)
    && ixOk f1 ix1 && ixOk f2 ix2 then
    some (twoSum D H sg tg f0 ix1 ix2 (stab true D f0 f1 f2) (stab false D f0 f2 f1) % 256)
  else none

end Dedekind.Fold
