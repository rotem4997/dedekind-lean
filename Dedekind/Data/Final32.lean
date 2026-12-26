import Dedekind.Data.Final
import Dedekind.Data.M10mod32

/-! `M 10` modulo `151200 = 2^5 * 3^3 * 5^2 * 7`. -/

namespace Dedekind

theorem M10_mod_32 : M 10 ≡ 16 [MOD 32] := (Int.natCast_modEq_iff (a := M 10) (b := 16) (n := 32)).1 M10mod32.main

/-- `2^4` is the exact power of two that divides the tenth Dedekind number. -/
theorem M10_two_adic : 16 ∣ M 10 ∧ ¬ 32 ∣ M 10 := by
  have h := M10_mod_32
  unfold Nat.ModEq at h
  omega

theorem M10_mod_151200 : M 10 ≡ 86416 [MOD 151200] := by
  have a : M 10 ≡ 86416 [MOD 32] := M10_mod_32.trans (by decide)
  have b : M 10 ≡ 86416 [MOD 4725] :=
    (M10_mod_75600.of_dvd (by norm_num : 4725 ∣ 75600)).trans (by decide)
  exact (Nat.modEq_and_modEq_iff_modEq_mul (by norm_num : Nat.Coprime 32 4725)).1 ⟨a, b⟩

end Dedekind
