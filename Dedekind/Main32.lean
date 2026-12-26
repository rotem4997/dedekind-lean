import Dedekind.Statement
import Dedekind.Data.Final32

/-!
# The tenth Dedekind number modulo 151200, stated with Mathlib definitions only
-/

/-- The number of monotone Boolean functions of 10 variables, modulo 151200. -/
theorem card_monotone_ten_modEq_151200 [Fintype {f : (Fin 10 → Bool) → Bool // Monotone f}] :
    Fintype.card {f : (Fin 10 → Bool) → Bool // Monotone f} ≡ 86416 [MOD 151200] := by
  rw [← Dedekind.M_eq_fintype_card]; exact Dedekind.M10_mod_151200

/-- The number of antichains of subsets of a 10-element set, modulo 151200. -/
theorem card_antichain_ten_modEq_151200
    [Fintype {A : Finset (Finset (Fin 10)) // IsAntichain (· ⊆ ·) (A : Set (Finset (Fin 10)))}] :
    Fintype.card {A : Finset (Finset (Fin 10)) // IsAntichain (· ⊆ ·) (A : Set (Finset (Fin 10)))} ≡
      86416 [MOD 151200] := by
  rw [← Nat.card_eq_fintype_card, ← Dedekind.M_eq_antichains]; exact Dedekind.M10_mod_151200

/-- The first statement with `Nat.card`, which needs no `Fintype` instance. -/
theorem natCard_monotone_ten_modEq_151200 :
    Nat.card {f : (Fin 10 → Bool) → Bool // Monotone f} ≡ 86416 [MOD 151200] :=
  Dedekind.M10_mod_151200

/-- `2^4` is the exact power of two dividing the number of monotone Boolean functions of 10 variables. -/
theorem natCard_monotone_ten_two_adic :
    16 ∣ Nat.card {f : (Fin 10 → Bool) → Bool // Monotone f} ∧
      ¬ 32 ∣ Nat.card {f : (Fin 10 → Bool) → Bool // Monotone f} :=
  Dedekind.M10_two_adic
