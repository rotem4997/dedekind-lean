import Dedekind.Statement
import Dedekind.Data.Final128

/-!
# The tenth Dedekind number modulo 604800, stated with Mathlib definitions only
-/

/-- The number of monotone Boolean functions of 10 variables, modulo 128. -/
theorem natCard_monotone_ten_modEq_128 :
    Nat.card {f : (Fin 10 → Bool) → Bool // Monotone f} ≡ 48 [MOD 128] :=
  Dedekind.M10_mod_128

/-- The number of monotone Boolean functions of 10 variables, modulo 604800. -/
theorem natCard_monotone_ten_modEq_604800 :
    Nat.card {f : (Fin 10 → Bool) → Bool // Monotone f} ≡ 237616 [MOD 604800] :=
  Dedekind.M10_mod_604800

/-- The same with `Fintype.card`. -/
theorem card_monotone_ten_modEq_604800 [Fintype {f : (Fin 10 → Bool) → Bool // Monotone f}] :
    Fintype.card {f : (Fin 10 → Bool) → Bool // Monotone f} ≡ 237616 [MOD 604800] := by
  rw [← Dedekind.M_eq_fintype_card]; exact Dedekind.M10_mod_604800

/-- The number of antichains of subsets of a 10-element set, modulo 604800. -/
theorem card_antichain_ten_modEq_604800
    [Fintype {A : Finset (Finset (Fin 10)) // IsAntichain (· ⊆ ·) (A : Set (Finset (Fin 10)))}] :
    Fintype.card {A : Finset (Finset (Fin 10)) // IsAntichain (· ⊆ ·) (A : Set (Finset (Fin 10)))} ≡
      237616 [MOD 604800] := by
  rw [← Nat.card_eq_fintype_card, ← Dedekind.M_eq_antichains]; exact Dedekind.M10_mod_604800
