import Dedekind.Main8

/-- The eighth Dedekind number: there are exactly 56130437228687557907788 monotone Boolean functions
of 8 variables. Everything in this statement is a Lean core or Mathlib definition. -/
theorem dedekind_eight [Fintype {f : (Fin 8 → Bool) → Bool // Monotone f}] :
    Fintype.card {f : (Fin 8 → Bool) → Bool // Monotone f} = 56130437228687557907788 :=
  card_monotone_eight

#print axioms dedekind_eight
