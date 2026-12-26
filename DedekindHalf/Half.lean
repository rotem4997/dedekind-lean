import DedekindSplit

/-!
# Counts with some values prescribed (no Mathlib)
-/

namespace Dedekind

/-- values prescribed at points of the cube -/
abbrev Lits := List (Nat × Bool)

/-- the classes left after prescribing the values `l`; every point must be the chosen point of a class that is not
decided yet, and its value must not contradict itself -/
def cutL (n : Nat) (T : DTab) : Lits → W6 → Option W6
  | [], s => some s
  | (x, a) :: l, s =>
    let p := T.cls[x]!
    if decide (x < 2 ^ n) && s.bit p && (T.rep[p]! == x) && !(if a then T.bad1[p]! else T.bad0[p]!) then
      cutL n T l (s.diff (if a then T.r1[p]! else T.r0[p]!)) else none

def allC (T : DTab) : W6 := W6.ofNat (classMask T.V fun _ => true)

/-- `countD` with prescribed values; the count modulo `2 ^ 30` -/
def countL (n : Nat) (gens : Gens) (sy : List SymStep) (l : Lits) : Option Nat :=
  let T := mkDTab n gens
  if gensOk n gens && T.ok n gens && sy.all (fun s => stepOk n gens s && piOk6 n T s) then
    let ts := sy.map fun s => let π := stepPi6 n T s; permTab6 T.V fun c => π[c]!
    match cutL n T l (allC T) with
    | none => none
    | some m => (cntD (normS ts) T (2 * T.V + 2) false m (@Std.HashMap.emptyWithCapacity W6 Nat _ hashV 1024)).map Prod.fst
  else none

/-- the symmetry `s` carries the classes left by `l` to the classes left by `l'` -/
def mirrorOk (n : Nat) (gens : Gens) (s : SymStep) (l l' : Lits) : Bool :=
  let T := mkDTab n gens
  gensOk n gens && T.ok n gens && stepOk n gens s && piOk6 n T s &&
    match cutL n T l (allC T), cutL n T l' (allC T) with
    | some m, some m' => applyT6 (permTab6 T.V fun c => (stepPi6 n T s)[c]!) m == m'
    | _, _ => false

end Dedekind
