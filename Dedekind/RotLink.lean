import Dedekind.RotTwo

/-! # The fixed points of a 3-cycle of the variables 7, 8, 9 together with a word in the first six, as twisted maps -/

namespace Dedekind.Rot

open Dedekind.Collapse Dedekind.Fold Dedekind.Gram Dedekind.Grid

lemma cyc3 (v : Fin 6 → Bool) (p q r s : Bool) :
    (Fin.append v (vt p q r s) ∘ wPerm 10 [(6, 7), (7, 8)] : Fin 10 → Bool) = Fin.append v (vt q r p s) := by
  have : wPerm 10 [(6, 7), (7, 8)] = Equiv.swap 6 7 * Equiv.swap 7 8 := by simp [wPerm]
  rw [this]; funext i; fin_cases i <;> rfl

theorem card_rot10 {s : Word} (hs : WOk 6 s) :
    Nat.card {f : Dedekind.D 10 // gEl 10 ((6, 7) :: (7, 8) :: s, false) • f = f} =
      Nat.card {g : (Fin 4 → Bool) →o E 6 // Eqv (pw s) g} := by
  refine Nat.card_congr ((splitEquiv 6).subtypeEquiv fun f => ?_)
  have hw' : WOk 10 ((6, 7) :: (7, 8) :: s) := by
    intro t ht
    simp only [List.mem_cons] at ht
    rcases ht with rfl | rfl | ht
    · decide
    · decide
    · exact wok10 hs t ht
  rw [fix_word hw', app_all]
  have e : ∀ x : Fin 10 → Bool, x ∘ wPerm 10 ((6, 7) :: (7, 8) :: s) = (x ∘ wPerm 10 [(6, 7), (7, 8)]) ∘ wPerm 10 s := by
    intro x
    have : wPerm 10 ((6, 7) :: (7, 8) :: s) = wPerm 10 [(6, 7), (7, 8)] * wPerm 10 s := by simp [wPerm, mul_assoc]
    rw [this]; rfl
  simp only [e, cyc3, app_perm hs]
  exact ⟨fun h p q r s => OrderHom.ext _ _ (funext fun v => h v p q r s),
    fun h v p q r s => congrArg (fun k : E 6 => k v) (h p q r s)⟩

end Dedekind.Rot
