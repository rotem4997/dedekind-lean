import DedekindTwo.Two

/-!
# Two commuting twists, one representative of each orbit of the middle value (no Mathlib)
-/

namespace Dedekind.Fold

open Dedekind.Gram Dedekind.Grid

/-- the term of one middle value -/
def twoIn (D : Array UInt64) (H sg tg f0 ix1 ix2 : Array Nat) (A B : Array ByteArray) (m : Nat) : Nat :=
  let n := f0.size
  let u1 := D[posOf H (D[m]! &&& D[sg[m]!]!)]!
  let u2 := D[posOf H (D[m]! &&& D[tg[m]!]!)]!
  let v1 := D[posOf H (D[m]! ||| D[sg[m]!]!)]!
  let v2 := D[posOf H (D[m]! ||| D[tg[m]!]!)]!
  let a1 := Array.ofFn (n := n) fun t => ix1[posOf H (u1 &&& D[f0[t.1]!]!)]!
  let a2 := Array.ofFn (n := n) fun t => ix2[posOf H (u2 &&& D[f0[t.1]!]!)]!
  let b1 := Array.ofFn (n := n) fun t => ix1[posOf H (v1 ||| D[f0[t.1]!]!)]!
  let b2 := Array.ofFn (n := n) fun t => ix2[posOf H (v2 ||| D[f0[t.1]!]!)]!
  sumTo n fun q => rowLoop A[a1[q]!]! B[b2[q]!]! a2 b1 n 0 0

/-- representatives of the orbits of the maps `T` and the distances from them (not trusted, see `redOk`) -/
def mkRed (n : Nat) (T : List (Array Nat)) : Array Nat × Array Nat := Id.run do
  let mut R := Array.replicate n n
  let mut d := Array.replicate n 0
  for i in [0:n] do
    if R[i]! == n then
      R := R.set! i i
      let mut q := #[i]
      let mut k := 0
      while k < q.size do
        let x := q[k]!
        k := k + 1
        for s in T do
          let y := s[x]!
          if R[y]! == n then
            R := R.set! y i
            d := d.set! y (d[x]! + 1)
            q := q.push y
  return (R, d)

/-- each `i` is its own representative or is one step from an index with the same one -/
def redOk (n : Nat) (T : List (Array Nat)) (R d : Array Nat) : Bool :=
  (List.range n).all fun i => R[i]! == i || T.any fun s => R[s[i]!]! == R[i]! && decide (d[s[i]!]! < d[i]!)

/-- the sum of `F` over `i < n`, evaluated at the representatives only, modulo 256 -/
@[inline] def redSum (n : Nat) (R : Array Nat) (F : Nat → Nat) : Nat :=
  let V := parr n fun i => if R[i]! == i then F i % 256 else 0
  sumTo n fun i => V[R[i]!]!

def commOk (n : Nat) (s t : Array Nat) : Bool := (List.range n).all fun i => s[t[i]!]! == t[s[i]!]!

/-- as `twoL`, with the symmetries `sy` -/
def twoLR (ws : List Word) (N : Nat) (w1 w2 : Word) (sy : List Word) : Option Nat :=
  let D := mkD ws; let H := mkH D
  let sg := sgT D H w1; let tg := sgT D H w2
  let f1 := fixd D.size sg; let f2 := fixd D.size tg
  let f0 := sel D.size fun i => sg[i]! == i && tg[i]! == i
  let ix1 := mkIx D.size f1; let ix2 := mkIx D.size f2
  let T := sy.map (sgT D H)
  let Rd := mkRed D.size T
  if latOk ws N D H && sgOk D sg w1 && sgOk D tg w2 && commOk D.size sg tg
    && ixOk f1 ix1 && ixOk f2 ix2 && sy.all (fun w => sgOk D (sgT D H w) w && commOk D.size sg (sgT D H w)
      && commOk D.size tg (sgT D H w)) && redOk D.size T Rd.1 Rd.2 then
    let A := stab true D f0 f1 f2
    let B := stab false D f0 f2 f1
    some (redSum D.size Rd.1 (twoIn D H sg tg f0 ix1 ix2 A B) % 256)
  else none

end Dedekind.Fold
