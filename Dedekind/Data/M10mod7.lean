import Dedekind.Sylow
import Dedekind.Sym

/-! Generated file. -/

namespace Dedekind.M10mod7

def words : Array (Word × Bool) := #[
  ([],false),
  ([(3,4),(4,5),(5,6),(6,7),(7,8),(8,9)],false),
  ([(3,5),(4,6),(5,7),(6,8),(7,9),(8,9)],false),
  ([(3,6),(4,7),(5,8),(6,9),(7,9),(8,9)],false),
  ([(3,7),(4,8),(5,9),(6,7),(7,8),(8,9)],false),
  ([(3,8),(4,9),(5,8),(6,9),(7,8),(8,9)],false),
  ([(3,9),(4,9),(5,9),(6,9),(7,9),(8,9)],false)]

def cert : Cert := ⟨10, 7, 1, 1, words, #[
  ⟨127,[1, 2, 3, 4, 5, 6],1,some 0,[],(0,0)⟩]⟩

def r0 : Gens × ℕ := ([([(3,4),(4,5),(5,6),(6,7),(7,8),(8,9)],false), ([(3,5),(4,6),(5,7),(6,8),(7,9),(8,9)],false), ([(3,6),(4,7),(5,8),(6,9),(7,9),(8,9)],false), ([(3,7),(4,8),(5,9),(6,7),(7,8),(8,9)],false), ([(3,8),(4,9),(5,8),(6,9),(7,8),(8,9)],false), ([(3,9),(4,9),(5,9),(6,9),(7,9),(8,9)],false)], 1043977055227)
theorem r0_ok : Nat.card {f : D 10 // ∀ g ∈ r0.1, gEl 10 g • f = f} = r0.2 :=
  card_fixed_sym (sy := [[(0,1)],[(1,2)],[(4,6),(5,9),(6,9),(7,8),(8,9)]]) (path := false) (piv := pivHigh) (by native_decide)

def reps : Reps := #[r0]

theorem reps_ok : ∀ r ∈ reps.toList, Nat.card {f : D 10 // ∀ g ∈ r.1, gEl 10 g • f = f} = r.2 := by
  show ∀ r ∈ [r0], _
  exact List.forall_mem_cons.2 ⟨r0_ok, (fun _ h => absurd h List.not_mem_nil)⟩

instance : Fact (Nat.Prime cert.p) := ⟨show Nat.Prime 7 by norm_num⟩

theorem check_ok : cert.check reps 1 = true := by native_decide

theorem main : (M 10 : ℤ) ≡ 1 [ZMOD 7] := by
  have h := Cert.sound cert reps 1 check_ok reps_ok
  have e : ((cert.p : ℤ) ^ cert.k) = 7 := by show (((7 : ℕ) : ℤ) ^ 1) = 7; norm_num
  rw [e] at h
  exact h

end Dedekind.M10mod7
