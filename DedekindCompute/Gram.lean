/-
Copyright (c) 2026. Released under Apache 2.0 license.

The Gram-table evaluation of one interval term of `M (n + 4)`.
No Mathlib here: this file is compiled to native code.
-/
namespace Dedekind.Gram

/-- `∑ i < n, f i`, as a loop. -/
@[specialize] def sumLoop (f : Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | m + 1, i, acc => sumLoop f m (i + 1) (acc + f i)

@[inline] def sumTo (n : Nat) (f : Nat → Nat) : Nat := sumLoop f n 0 0

/-- Scalar product of the first `k` entries of two arrays. -/
def dot (k : Nat) (r s : Array Nat) : Nat := sumTo k fun t => r[t]! * s[t]!

/-- Indices of the interval `[x, y]`. -/
def ivl (N : Nat) (le : Nat → Nat → Bool) (x y : Nat) : Array Nat :=
  ((List.range N).filter fun i => le x i && le i y).toArray

/-- `#[x, z]` for every `z`. -/
def botT (N : Nat) (le : Nat → Nat → Bool) (x : Nat) : Array Nat :=
  Array.ofFn (n := N) fun z => sumTo N fun w => if le x w && le w z then 1 else 0

/-- `#[z, y]` for every `z`. -/
def topT (N : Nat) (le : Nat → Nat → Bool) (y : Nat) : Array Nat :=
  Array.ofFn (n := N) fun z => sumTo N fun w => if le z w && le w y then 1 else 0

/-- All intervals `[p, q]` with `p ≤ q` taken from `I`. -/
def pairs (le : Nat → Nat → Bool) (I : Array Nat) : Array (Nat × Nat) :=
  I.flatMap fun p => (I.filter fun q => le p q).map fun q => (p, q)

/-- The rows `κ_d([p, q]) = #[x, d ⊓ p] * #[d ⊔ q, y]`, `d` running over `I`. -/
def rows (mt jn : Nat → Nat → Nat) (I bt tp : Array Nat) (iv : Array (Nat × Nat)) :
    Array (Array Nat) :=
  iv.map fun e => Array.ofFn (n := I.size) fun t => bt[mt I[t]! e.1]! * tp[jn I[t]! e.2]!

/-- The Gram matrix of the rows, as one flat table. -/
def gram (k : Nat) (row : Array (Array Nat)) : Array Nat :=
  Array.ofFn (n := row.size * row.size) fun i =>
    dot k row[i.1 / row.size]! row[i.1 % row.size]!

/-- Position of `[p, q]` in `iv`, at index `p * N + q`. Its output is checked, not trusted. -/
def posT (N : Nat) (iv : Array (Nat × Nat)) : Array Nat := Id.run do
  let mut a := Array.replicate (N * N) 0
  for i in [0:iv.size] do
    a := a.set! (iv[i]!.1 * N + iv[i]!.2) i
  return a

/-- For fixed `a, b`, the positions of the intervals `[a ⊓ c, b ⊔ c]`. -/
def lift (N : Nat) (mt jn : Nat → Nat → Nat) (I pos : Array Nat) (a b : Nat) : Array Nat :=
  Array.ofFn (n := I.size) fun c => pos[mt I[a]! I[c]! * N + jn I[b]! I[c]!]!

/-- Every position used is right. -/
def liftOk (N : Nat) (mt jn : Nat → Nat → Nat) (I pos : Array Nat) (iv : Array (Nat × Nat)) :
    Bool :=
  (List.range I.size).all fun a => (List.range I.size).all fun b =>
    let u := lift N mt jn I pos a b
    (List.range I.size).all fun c =>
      decide (u[c]! < iv.size) && iv[u[c]!]! == (mt I[a]! I[c]!, jn I[b]! I[c]!)

/-- The trace term of one pair `a, b`. -/
def pairTerm (k C : Nat) (G U V : Array Nat) : Nat :=
  sumTo k fun c =>
    let u := U[c]! * C
    let v := V[c]!
    sumTo k fun f => G[u + V[f]!]! * G[U[f]! * C + v]!

/-- The contribution of the interval `[x, y]` to `M (n + 4)`; `0` if a check fails. -/
def term (N : Nat) (le : Nat → Nat → Bool) (mt jn : Nat → Nat → Nat) (x y : Nat) : Nat :=
  let I := ivl N le x y
  let iv := pairs le I
  let pos := posT N iv
  if liftOk N mt jn I pos iv then
    let G := gram I.size (rows mt jn I (botT N le x) (topT N le y) iv)
    sumTo I.size fun a => sumTo I.size fun b =>
      pairTerm I.size iv.size G (lift N mt jn I pos a b) (lift N mt jn I pos b a)
  else 0

/-! ### The lattice of monotone functions on the `n`-cube, as bit masks -/

/-- Is the mask `f` an up-set of the `n`-cube? -/
def isUp (n f : Nat) : Bool :=
  (List.range (2 ^ n)).all fun u => (List.range n).all fun b =>
    !(f.testBit u) || f.testBit (u ||| 1 <<< b)

/-- The masks of all monotone functions of `n ≤ 4` variables. -/
def masks (n : Nat) : Array Nat :=
  ((List.range (2 ^ 2 ^ n)).filter (isUp n)).toArray

/-- Tables of a finite lattice on `0, …, N - 1`. -/
structure Tab where
  D : Array Nat
  le : Array Bool
  mt : Array Nat
  jn : Array Nat

def mkTab (D : Array Nat) : Tab :=
  let N := D.size
  { D := D
    le := Array.ofFn (n := N * N) fun i => D[i.1 / N]! &&& D[i.1 % N]! == D[i.1 / N]!
    mt := Array.ofFn (n := N * N) fun i => D.idxOf (D[i.1 / N]! &&& D[i.1 % N]!)
    jn := Array.ofFn (n := N * N) fun i => D.idxOf (D[i.1 / N]! ||| D[i.1 % N]!) }

def Tab.N (T : Tab) : Nat := T.D.size
def Tab.leF (T : Tab) (i j : Nat) : Bool := T.le[i * T.D.size + j]!
def Tab.mtF (T : Tab) (i j : Nat) : Nat := T.mt[i * T.D.size + j]!
def Tab.jnF (T : Tab) (i j : Nat) : Nat := T.jn[i * T.D.size + j]!

def Tab.term (T : Tab) (x y : Nat) : Nat := Gram.term T.N T.leF T.mtF T.jnF x y

def T2 : Tab := mkTab (masks 2)
def T3 : Tab := mkTab (masks 3)
def T4 : Tab := mkTab (masks 4)

/-- Sum over all intervals, without symmetry (for small tests). -/
def Tab.total (T : Tab) : Nat :=
  sumTo T.N fun x => sumTo T.N fun y => if T.leF x y then T.term x y else 0

/-! ### Representatives of intervals under coordinate permutations and duality (untrusted) -/

def insertAll (a : Nat) : List Nat → List (List Nat)
  | [] => [[a]]
  | b :: l => (a :: b :: l) :: (insertAll a l).map (b :: ·)

def permsOf : List Nat → List (List Nat)
  | [] => [[]]
  | a :: l => (permsOf l).flatMap (insertAll a)

/-- image of the mask `f` of a function of `n` variables -/
def imMask (n : Nat) (p : List Nat) (dual : Bool) (f : Nat) : Nat :=
  sumTo (2 ^ n) fun u =>
    let v := sumTo n fun b => if u.testBit b then 1 <<< p[b]! else 0
    if (if dual then !(f.testBit (2 ^ n - 1 - v)) else f.testBit v) then 1 <<< u else 0

/-- table of `(x, y) ↦` least image of the interval `[x, y]` -/
def canonT (n : Nat) (T : Tab) : Array (Nat × Nat) :=
  let N := T.N
  let ps := permsOf (List.range n)
  let im (d : Bool) := (ps.map fun p => T.D.map fun f => T.D.idxOf (imMask n p d f)).toArray
  let A := im false
  let B := im true
  Array.ofFn (n := N * N) fun i =>
    let x := i.1 / N
    let y := i.1 % N
    let m := A.foldl (fun m g => min m (g[x]! * N + g[y]!)) (N * N)
    let m := B.foldl (fun m g => min m (g[y]! * N + g[x]!)) m
    (m / N, m % N)

def C4 : Array (Nat × Nat) := canonT 4 T4
def r4 (e : Nat × Nat) : Nat × Nat := C4[e.1 * 168 + e.2]!

/-- all intervals of the lattice of monotone functions of four variables -/
def P4 : List (Nat × Nat) :=
  ((List.range 168).flatMap fun x => (List.range 168).map fun y => (x, y)).filter
    fun e => T4.leF e.1 e.2

/-- One job: check the claimed values `(x, y, weight, value)` of a list of interval terms. -/
def job (T : Tab) (l : List (Nat × Nat × Nat × Nat)) : Bool :=
  l.all fun e => T.term e.1 e.2.1 == e.2.2.2 && e.2.2.2 != 0

end Dedekind.Gram
