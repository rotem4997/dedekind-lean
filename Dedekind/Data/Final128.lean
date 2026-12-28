import Dedekind.Data.Final64
import Dedekind.Data.M10mod128

/-! `M 10` modulo 128 and modulo `604800 = 2 ^ 7 · 4725`. -/

namespace Dedekind

theorem M10_mod_128 : M 10 ≡ 48 [MOD 128] := (Int.natCast_modEq_iff (a := M 10) (b := 48) (n := 128)).1 M10mod128.main

theorem M10_mod_604800 : M 10 ≡ 237616 [MOD 604800] := by
  have a : M 10 ≡ 237616 [MOD 128] := M10_mod_128.trans (by decide)
  have b : M 10 ≡ 237616 [MOD 4725] :=
    (M10_mod_75600.of_dvd (by norm_num : 4725 ∣ 75600)).trans (by decide)
  exact (Nat.modEq_and_modEq_iff_modEq_mul (by norm_num : Nat.Coprime 128 4725)).1 ⟨a, b⟩

end Dedekind
