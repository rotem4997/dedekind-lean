import Dedekind.Data.Final32
import Dedekind.Data.M10mod64

/-! `M 10` modulo `302400 = 2^6 * 3^3 * 5^2 * 7`. -/

namespace Dedekind

theorem M10_mod_64 : M 10 ≡ 48 [MOD 64] := (Int.natCast_modEq_iff (a := M 10) (b := 48) (n := 64)).1 M10mod64.main

theorem M10_mod_302400 : M 10 ≡ 237616 [MOD 302400] := by
  have a : M 10 ≡ 237616 [MOD 64] := M10_mod_64.trans (by decide)
  have b : M 10 ≡ 237616 [MOD 4725] :=
    (M10_mod_75600.of_dvd (by norm_num : 4725 ∣ 75600)).trans (by decide)
  exact (Nat.modEq_and_modEq_iff_modEq_mul (by norm_num : Nat.Coprime 64 4725)).1 ⟨a, b⟩

end Dedekind
