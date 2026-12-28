import DedekindTwo.TwoSym

/-!
# Sums over everything below, one point at a time (no Mathlib)
-/

namespace Dedekind.Fold

open Dedekind.Gram Dedekind.Grid

/-! ### Sums over everything below, one point at a time.  A step `e` adds entry `e % 8192` to entry `e / 8192`. -/

@[inline] def stA (e : Nat) : Nat := e >>> 13
@[inline] def stB (e : Nat) : Nat := e &&& 8191

/-- the steps (not trusted, see `stepsOk`) -/
def mkSteps (D : Array UInt64) (H : Array Nat) : Array Nat := Id.run do
  let mut s := #[]
  for c in [0:32] do
    let b := (1 : UInt64) <<< (31 - c).toUInt64
    for i in [0:D.size] do
      let m := D[i]!
      if m &&& b != 0 then
        let k := posOf H (m ^^^ b)
        if k < D.size && D[k]! == m ^^^ b then s := s.push (i * 8192 + k)
  return s

def runSt (s : Array Nat) : Nat → Nat → ByteArray → ByteArray
  | 0, _, v => v
  | k + 1, i, v => let e := s[i]!; runSt s k (i + 1) (v.set! (stA e) (v.get! (stA e) + v.get! (stB e)))

/-- the steps stay inside, go up (down for `b = false`), and send each unit vector to the elements above it (below it) -/
def stepsOk (b : Bool) (D : Array UInt64) (s : Array Nat) : Bool :=
  let n := D.size
  (s.all fun e => decide (stA e < n) && decide (stB e < n) && leB b D[stB e]! D[stA e]!) &&
  ((parr n fun k => let v := runSt s s.size 0 (brow n fun x => if x == k then 1 else 0)
    (List.range n).all fun x => bget v x == if leB b D[k]! D[x]! then 1 else 0).all id)

/-- the steps for the reversed order -/
def revSt (s : Array Nat) : Array Nat := s.reverse.map fun e => stB e * 8192 + stA e

/-- in each row, the sums over everything below -/
def rowS (n : Nat) (s : Array Nat) (G : Array ByteArray) : Array ByteArray :=
  parr n fun r => let g := G[r]!; runSt s s.size 0 (brow n fun c => bget g c)

def transp (n : Nat) (G : Array ByteArray) : Array ByteArray := parr n fun r => brow n fun c => bget G[c]! r

/-- the sums over everything below, in both places -/
def zetaS (n : Nat) (s : Array Nat) (G : Array ByteArray) : Array ByteArray := transp n (rowS n s (transp n (rowS n s G)))

end Dedekind.Fold
