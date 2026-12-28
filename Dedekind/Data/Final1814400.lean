import Dedekind.Data.Final128
import Dedekind.Data.M10mod81

/-! `M 10` modulo `1814400 = 2^7 * 3^4 * 5^2 * 7`. -/

namespace Dedekind

theorem M10_mod_1814400 : M 10 ≡ 842416 [MOD 1814400] := by
  have h81 : M 10 ≡ 16 [MOD 81] := (Int.natCast_modEq_iff (a := M 10) (b := 16) (n := 81)).1 M10mod81.main
  have a : M 10 ≡ 842416 [MOD 22400] :=
    (M10_mod_604800.of_dvd (by norm_num : 22400 ∣ 604800)).trans (by decide)
  have b : M 10 ≡ 842416 [MOD 81] := h81.trans (by decide)
  exact (Nat.modEq_and_modEq_iff_modEq_mul (by norm_num : Nat.Coprime 22400 81)).1 ⟨a, b⟩

end Dedekind
