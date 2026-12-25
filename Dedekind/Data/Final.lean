import Dedekind.Data.M10mod16
import Dedekind.Data.M10mod27
import Dedekind.Data.M10mod25
import Dedekind.Data.M10mod7

/-!
# The tenth Dedekind number modulo 75600

`M 10` is the number of monotone functions `(Fin 10 → Bool) → Bool`. The residues modulo 16 and 27 were
published by C. D. Long (Dec 2026) and calgulbenkian (Nov 2026, mod 27); modulo 7 by Pawelski and
A. & B. Szepietowski (arXiv:2611.13887). All four are proved here from the definition.
-/

namespace Dedekind

lemma crt_75600 (m : ℕ) (h16 : (m : ℤ) ≡ 0 [ZMOD 16]) (h27 : (m : ℤ) ≡ 16 [ZMOD 27]) (h25 : (m : ℤ) ≡ 16 [ZMOD 25])
    (h7 : (m : ℤ) ≡ 1 [ZMOD 7]) : m ≡ 10816 [MOD 75600] := by
  have a : m ≡ 10816 [MOD 16] := by
    rw [← Int.natCast_modEq_iff]; exact h16.trans (by decide)
  have b : m ≡ 10816 [MOD 27] := by
    rw [← Int.natCast_modEq_iff]; exact h27.trans (by decide)
  have c : m ≡ 10816 [MOD 25] := by
    rw [← Int.natCast_modEq_iff]; exact h25.trans (by decide)
  have d : m ≡ 10816 [MOD 7] := by
    rw [← Int.natCast_modEq_iff]; exact h7.trans (by decide)
  have ab := (Nat.modEq_and_modEq_iff_modEq_mul (by norm_num : Nat.Coprime 16 27)).1 ⟨a, b⟩
  have abc := (Nat.modEq_and_modEq_iff_modEq_mul (by norm_num : Nat.Coprime (16 * 27) 25)).1 ⟨ab, c⟩
  exact (Nat.modEq_and_modEq_iff_modEq_mul (by norm_num : Nat.Coprime (16 * 27 * 25) 7)).1 ⟨abc, d⟩

theorem M10_mod_75600 : M 10 ≡ 10816 [MOD 75600] :=
  crt_75600 (M 10) M10mod16.main M10mod27.main M10mod25.main M10mod7.main

/-- the same for the `Fintype.card` form of the definition -/
theorem card_mod_75600 [Fintype {f : (Fin 10 → Bool) → Bool // Monotone f}] :
    Fintype.card {f : (Fin 10 → Bool) → Bool // Monotone f} % 75600 = 10816 := by
  rw [← M_eq_fintype_card]; exact M10_mod_75600

end Dedekind
