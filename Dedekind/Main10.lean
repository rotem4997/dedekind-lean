import Dedekind.Statement
import Dedekind.Data.Final

/-!
# The tenth Dedekind number modulo 75600, stated with Mathlib definitions only
-/

/-- The number of monotone Boolean functions of 10 variables, modulo 75600. -/
theorem card_monotone_ten_modEq [Fintype {f : (Fin 10 → Bool) → Bool // Monotone f}] :
    Fintype.card {f : (Fin 10 → Bool) → Bool // Monotone f} ≡ 10816 [MOD 75600] := by
  rw [← Dedekind.M_eq_fintype_card]; exact Dedekind.M10_mod_75600

/-- The number of antichains of subsets of a 10-element set, modulo 75600. -/
theorem card_antichain_ten_modEq
    [Fintype {A : Finset (Finset (Fin 10)) // IsAntichain (· ⊆ ·) (A : Set (Finset (Fin 10)))}] :
    Fintype.card {A : Finset (Finset (Fin 10)) // IsAntichain (· ⊆ ·) (A : Set (Finset (Fin 10)))} ≡
      10816 [MOD 75600] := by
  rw [← Nat.card_eq_fintype_card, ← Dedekind.M_eq_antichains]; exact Dedekind.M10_mod_75600

/-- The first statement with `Nat.card`, which needs no `Fintype` instance. -/
theorem natCard_monotone_ten_modEq :
    Nat.card {f : (Fin 10 → Bool) → Bool // Monotone f} ≡ 10816 [MOD 75600] :=
  Dedekind.M10_mod_75600
