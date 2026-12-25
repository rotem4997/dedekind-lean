import Dedekind.Sylow
import Dedekind.Sym
import Dedekind.Data.M10Diag
/-! Generated file. -/

namespace Dedekind.M10mod25

def words : Array (Word × Bool) := #[
  ([],false),
  ([(5,6),(6,7),(7,8),(8,9)],false),
  ([(0,1),(1,2),(2,3),(3,4)],false),
  ([(5,7),(6,8),(7,9),(8,9)],false),
  ([(0,1),(1,2),(2,3),(3,4),(5,6),(6,7),(7,8),(8,9)],false),
  ([(0,2),(1,3),(2,4),(3,4)],false),
  ([(5,8),(6,9),(7,8),(8,9)],false),
  ([(0,1),(1,2),(2,3),(3,4),(5,7),(6,8),(7,9),(8,9)],false),
  ([(0,2),(1,3),(2,4),(3,4),(5,6),(6,7),(7,8),(8,9)],false),
  ([(0,3),(1,4),(2,3),(3,4)],false),
  ([(5,9),(6,9),(7,9),(8,9)],false),
  ([(0,1),(1,2),(2,3),(3,4),(5,8),(6,9),(7,8),(8,9)],false),
  ([(0,2),(1,3),(2,4),(3,4),(5,7),(6,8),(7,9),(8,9)],false),
  ([(0,3),(1,4),(2,3),(3,4),(5,6),(6,7),(7,8),(8,9)],false),
  ([(0,4),(1,4),(2,4),(3,4)],false),
  ([(0,1),(1,2),(2,3),(3,4),(5,9),(6,9),(7,9),(8,9)],false),
  ([(0,2),(1,3),(2,4),(3,4),(5,8),(6,9),(7,8),(8,9)],false),
  ([(0,3),(1,4),(2,3),(3,4),(5,7),(6,8),(7,9),(8,9)],false),
  ([(0,4),(1,4),(2,4),(3,4),(5,6),(6,7),(7,8),(8,9)],false),
  ([(0,2),(1,3),(2,4),(3,4),(5,9),(6,9),(7,9),(8,9)],false),
  ([(0,3),(1,4),(2,3),(3,4),(5,8),(6,9),(7,8),(8,9)],false),
  ([(0,4),(1,4),(2,4),(3,4),(5,7),(6,8),(7,9),(8,9)],false),
  ([(0,3),(1,4),(2,3),(3,4),(5,9),(6,9),(7,9),(8,9)],false),
  ([(0,4),(1,4),(2,4),(3,4),(5,8),(6,9),(7,8),(8,9)],false),
  ([(0,4),(1,4),(2,4),(3,4),(5,9),(6,9),(7,9),(8,9)],false)]

def cert : Cert := ⟨10, 5, 2, 2, words, #[
  ⟨1099,[1, 3, 6, 10],1,some 0,[],(0,0)⟩,
  ⟨16933,[2, 5, 9, 14],1,some 0,[(0,5),(1,6),(2,7),(3,8),(4,9)],(0,0)⟩,
  ⟨491521,[18, 17, 16, 15],1,some 1,[(1,4),(2,3)],(0,0)⟩,
  ⟨6293761,[8, 21, 11, 22],1,some 1,[(1,2),(2,4),(3,4)],(0,0)⟩,
  ⟨8921217,[13, 7, 23, 19],1,some 1,[(1,3),(2,3),(3,4)],(0,0)⟩,
  ⟨17829905,[4, 12, 20, 24],1,some 1,[],(0,0)⟩,
  ⟨33554431,[1, 2],-5,some 2,[],(0,0)⟩]⟩

def r0 : Gens × ℕ := ([([(5,6),(6,7),(7,8),(8,9)],false), ([(5,7),(6,8),(7,9),(8,9)],false), ([(5,8),(6,9),(7,8),(8,9)],false), ([(5,9),(6,9),(7,9),(8,9)],false)], 16578128790019768076)
theorem r0_ok : Nat.card {f : D 10 // ∀ g ∈ r0.1, gEl 10 g • f = f} = r0.2 :=
  card_fixed_sym (sy := [[(0,1)],[(1,2)],[(2,3)],[(3,4)],[(6,7),(7,9),(8,9)]]) (path := false) (piv := pivHigh) (by native_decide)

def r1 : Gens × ℕ := diag
theorem r1_ok : Nat.card {f : D 10 // ∀ g ∈ r1.1, gEl 10 g • f = f} = r1.2 := diag_ok

def r2 : Gens × ℕ := ([([(5,6),(6,7),(7,8),(8,9)],false), ([(0,1),(1,2),(2,3),(3,4)],false)], 71716)
theorem r2_ok : Nat.card {f : D 10 // ∀ g ∈ r2.1, gEl 10 g • f = f} = r2.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def reps : Reps := #[r0, r1, r2]

theorem reps_ok : ∀ r ∈ reps.toList, Nat.card {f : D 10 // ∀ g ∈ r.1, gEl 10 g • f = f} = r.2 := by
  show ∀ r ∈ [r0, r1, r2], _
  exact List.forall_mem_cons.2 ⟨r0_ok, List.forall_mem_cons.2 ⟨r1_ok, List.forall_mem_cons.2 ⟨r2_ok, (fun _ h => absurd h List.not_mem_nil)⟩⟩⟩

instance : Fact (Nat.Prime cert.p) := ⟨show Nat.Prime 5 by norm_num⟩

theorem check_ok : cert.check reps 16 = true := by native_decide

theorem main : (M 10 : ℤ) ≡ 16 [ZMOD 25] := by
  have h := Cert.sound cert reps 16 check_ok reps_ok
  have e : ((cert.p : ℤ) ^ cert.k) = 25 := by show (((5 : ℕ) : ℤ) ^ 2) = 25; norm_num
  rw [e] at h
  exact h

end Dedekind.M10mod25
