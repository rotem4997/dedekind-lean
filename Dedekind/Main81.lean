import Dedekind.Statement
import Dedekind.Data.M10mod81

/-!
# The tenth Dedekind number modulo 81, stated with Mathlib definitions only
-/

/-- The number of monotone Boolean functions of 10 variables, modulo 81. -/
theorem natCard_monotone_ten_modEq_81 :
    Nat.card {f : (Fin 10 → Bool) → Bool // Monotone f} ≡ 16 [MOD 81] :=
  (Int.natCast_modEq_iff (a := Dedekind.M 10) (b := 16) (n := 81)).1 Dedekind.M10mod81.main
