import DedekindCompute.Basic

/-!
# The memoised count up to coordinate symmetries and duality (no Mathlib)

As `countSym`, but a set `S` of points may also be replaced by `{¬x | x ∈ S}`.
-/

namespace Dedekind

/-- one symmetry step: a coordinate permutation, or `none` for `x ↦ ¬x` -/
abbrev SymStep := Option (List (Nat × Nat))

def negTab (n : Nat) : List (Nat × Nat) := (List.range n).reverse.map fun b => (2 ^ b, zM n b)

def negF (ms : List (Nat × Nat)) (A : Nat) : Nat :=
  ms.foldl (fun A t => ((A &&& t.2) <<< t.1) ||| ((A >>> t.1) &&& t.2)) A

/-- prepared steps: `Bool = true` marks negation -/
def prepStep (n : Nat) : SymStep → Bool × List (Nat × Nat)
  | none => (true, negTab n)
  | some w => (false, w.map (prepSwap n))

def stepF (s : Bool × List (Nat × Nat)) (A : Nat) : Nat := if s.1 then negF s.2 A else wMF s.2 A

/-- apply the steps one after the other and keep the smallest image seen -/
def walk : List (Bool × List (Nat × Nat)) → Nat → Nat → Nat
  | [], _, b => b
  | s :: sy, c, b => let c' := stepF s c; walk sy c' (if c' < b then c' else b)

/-- the memoised recursion; `rd` replaces a set by an equivalent one -/
@[specialize] def cntR (rd : Nat → Nat) (tab : Array (Option Row)) (piv : Nat → Nat) :
    Nat → Nat → Memo → Option (Nat × Memo)
  | 0, _, _ => none
  | k+1, S0, m =>
    if S0 = 0 then some (1, m) else
    let S := rd S0
    match m[S]? with
    | some v => some (v, m)
    | none =>
      let p := piv S
      if S.testBit p then
        match tab[p]? with
        | some (some r) =>
          match (if r.bad1 then some (0, m) else cntR rd tab piv k (diffM S r.r1) m) with
          | none => none
          | some (v1, m1) =>
            match (if r.bad0 then some (0, m1) else cntR rd tab piv k (diffM S r.r0) m1) with
            | none => none
            | some (v0, m0) => some (v1 + v0, m0.insert S (v1 + v0))
        | _ => none
      else none

def stepOk (n : Nat) (gens : Gens) : SymStep → Bool
  | none => true
  | some w => symOk n gens w

def countDual (n : Nat) (gens : Gens) (sy : List SymStep) (piv : Nat → Nat) : Option Nat :=
  if gensOk n gens && sy.all (stepOk n gens) then
    let st := sy.map (prepStep n)
    (cntR (fun S => walk st S S) (mkTab n gens) piv (2^n + 1) (fullM n)
      (@Std.HashMap.emptyWithCapacity Nat Nat _ maskHash 1024)).map Prod.fst
  else none

end Dedekind
