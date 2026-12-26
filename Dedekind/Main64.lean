import Dedekind.Statement
import Dedekind.Data.Final64

/-!
# The tenth Dedekind number modulo 302400, stated with Mathlib definitions only
-/

/-- The number of monotone Boolean functions of 10 variables, modulo 64. -/
theorem natCard_monotone_ten_modEq_64 :
    Nat.card {f : (Fin 10 → Bool) → Bool // Monotone f} ≡ 48 [MOD 64] :=
  Dedekind.M10_mod_64

/-- The number of monotone Boolean functions of 10 variables, modulo 302400. -/
theorem natCard_monotone_ten_modEq_302400 :
    Nat.card {f : (Fin 10 → Bool) → Bool // Monotone f} ≡ 237616 [MOD 302400] :=
  Dedekind.M10_mod_302400

/-- The same with `Fintype.card`. -/
theorem card_monotone_ten_modEq_302400 [Fintype {f : (Fin 10 → Bool) → Bool // Monotone f}] :
    Fintype.card {f : (Fin 10 → Bool) → Bool // Monotone f} ≡ 237616 [MOD 302400] := by
  rw [← Dedekind.M_eq_fintype_card]; exact Dedekind.M10_mod_302400

/-- The number of antichains of subsets of a 10-element set, modulo 302400. -/
theorem card_antichain_ten_modEq_302400
    [Fintype {A : Finset (Finset (Fin 10)) // IsAntichain (· ⊆ ·) (A : Set (Finset (Fin 10)))}] :
    Fintype.card {A : Finset (Finset (Fin 10)) // IsAntichain (· ⊆ ·) (A : Set (Finset (Fin 10)))} ≡
      237616 [MOD 302400] := by
  rw [← Nat.card_eq_fintype_card, ← Dedekind.M_eq_antichains]; exact Dedekind.M10_mod_302400
