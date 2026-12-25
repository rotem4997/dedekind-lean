import Dedekind.Statement
import Dedekind.Data.M8exact

/-!
# The eighth Dedekind number, stated with Mathlib definitions only
-/

/-- The number of monotone Boolean functions of 8 variables. -/
theorem card_monotone_eight [Fintype {f : (Fin 8 → Bool) → Bool // Monotone f}] :
    Fintype.card {f : (Fin 8 → Bool) → Bool // Monotone f} = 56130437228687557907788 := by
  rw [← Dedekind.M_eq_fintype_card]; exact Dedekind.Collapse.M8_exact

/-- The number of antichains of subsets of an 8-element set. -/
theorem card_antichain_eight
    [Fintype {A : Finset (Finset (Fin 8)) // IsAntichain (· ⊆ ·) (A : Set (Finset (Fin 8)))}] :
    Fintype.card {A : Finset (Finset (Fin 8)) // IsAntichain (· ⊆ ·) (A : Set (Finset (Fin 8)))} =
      56130437228687557907788 := by
  rw [← Nat.card_eq_fintype_card, ← Dedekind.M_eq_antichains]; exact Dedekind.Collapse.M8_exact

/-- The first statement with `Nat.card`, which needs no `Fintype` instance. -/
theorem natCard_monotone_eight :
    Nat.card {f : (Fin 8 → Bool) → Bool // Monotone f} = 56130437228687557907788 :=
  Dedekind.Collapse.M8_exact
