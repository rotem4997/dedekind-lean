import DedekindCompute.Gram
import Std.Data.HashMap

/-!
# Counting monotone maps `[3]² → L` (no Mathlib)
-/

namespace Dedekind.Grid

open Dedekind.Gram

/-- `∑ i < n` of `F i` where `q i` holds -/
@[inline] def sumIf (n : Nat) (q : Nat → Bool) (F : Nat → Nat) : Nat := sumTo n fun i => if q i then F i else 0

/-- `u, v ↦ ∑ p ≤ u, ∑ q ≤ v, d (p ⊓ q)` as a flat table; `le`, `mt` are the relation and the meet -/
def quad (N : Nat) (le : Nat → Nat → Bool) (mt : Nat → Nat → Nat) (d : Array Nat) : Array Nat :=
  let F1 := Array.ofFn (n := N * N) fun i =>
    sumIf N (fun p => le p (i.1 / N)) fun p => d[mt p (i.1 % N)]!
  Array.ofFn (n := N * N) fun i =>
    sumIf N (fun q => le q (i.1 % N)) fun q => F1[i.1 / N * N + q]!

/-- number of elements below each element -/
def down (N : Nat) (le : Nat → Nat → Bool) : Array Nat :=
  Array.ofFn (n := N) fun z => sumIf N (fun w => le w z.1) fun _ => 1

/-- the number of monotone maps from `[3]²` to the lattice given by `le, mt, jn` -/
def grid (N : Nat) (le : Nat → Nat → Bool) (mt jn : Nat → Nat → Nat) : Nat :=
  let F := quad N le mt (down N le)
  let G := quad N (fun i j => le j i) jn (down N fun i j => le j i)
  sumTo N fun a => sumTo N fun b => sumTo N fun c =>
    F[mt a c * N + mt b c]! * G[jn a c * N + jn b c]!

/-- masks of the monotone functions on the `6`-cube that are invariant under `(0 1)`, `(2 3)`, `(4 5)`,
from the monotone functions on `[3]³` -/
def masks6 : Array Nat :=
  let P := (List.range 27).toArray
  let ok (f : Nat) : Bool := P.all fun x => !f.testBit x ||
    ((x % 3 == 2 || f.testBit (x + 1)) && (x / 3 % 3 == 2 || f.testBit (x + 3)) && (x / 9 == 2 || f.testBit (x + 9)))
  -- build up-sets by adding points from the top down
  let sets := (List.range 27).reverse.foldl (fun (S : Array Nat) x =>
    S.foldl (fun (R : Array Nat) f =>
      let g := f ||| 1 <<< x
      if (x % 3 == 2 || f.testBit (x + 1)) && (x / 3 % 3 == 2 || f.testBit (x + 3)) && (x / 9 == 2 || f.testBit (x + 9))
      then (R.push f).push g else R.push f) #[]) #[0]
  (sets.filter ok).map fun f => sumTo 64 fun v =>
    let b (i : Nat) := v / 2 ^ i % 2
    if f.testBit ((b 0 + b 1) + 3 * (b 2 + b 3) + 9 * (b 4 + b 5)) then 2 ^ v else 0

/-- `D.idxOf` for all pairs by hashing; the result is checked -/
def pairT (D : Array Nat) (op : Nat → Nat → Nat) : Array Nat :=
  let pos : Std.HashMap Nat Nat := D.foldl (init := {}) fun m x => m.insert x m.size
  Array.ofFn (n := D.size * D.size) fun i => pos.getD (op D[i.1 / D.size]! D[i.1 % D.size]!) 0

def T6 : Tab :=
  let D := masks6
  { D := D
    le := Array.ofFn (n := D.size * D.size) fun i => D[i.1 / D.size]! &&& D[i.1 % D.size]! == D[i.1 / D.size]!
    mt := pairT D (· &&& ·)
    jn := pairT D (· ||| ·) }

/-- the tables say what they should about the masks -/
def tabOk (T : Tab) (N : Nat) : Bool :=
  T.D.size == N && (List.range N).all fun i => decide (T.D[i]! < 2 ^ 64) && (List.range N).all fun j =>
    (T.leF i j == (T.D[i]! &&& T.D[j]! == T.D[i]!)) &&
    decide (T.mtF i j < N) && (T.D[T.mtF i j]! == T.D[i]! &&& T.D[j]!) &&
    decide (T.jnF i j < N) && (T.D[T.jnF i j]! == T.D[i]! ||| T.D[j]!) &&
    (T.D[i]! != T.D[j]! || i == j)

/-- every mask is an up-set of the `6`-cube -/
def monoOk (D : Array Nat) (N : Nat) : Bool :=
  (List.range 64).all fun x => (List.range 64).all fun y => x &&& y != x ||
    (List.range N).all fun i => !D[i]!.testBit x || D[i]!.testBit y

def grid6 (N : Nat) : Nat := grid N T6.leF T6.mtF T6.jnF

end Dedekind.Grid
