import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.Index
import Mathlib.Tactic

/-!
# The small-orbit congruence

For a finite `p`-group `G` acting on a finite set `X`, the number `|X|` modulo `p^k` is determined by the
fixed-point counts of the subgroups of index `< p^k`. This is the truncated table-of-marks inversion;
in this weighted form it is stated in Christopher D. Long's `order-theory` notes (Dec 2026).
-/

open MulAction

namespace Dedekind

variable {G : Type*} [Group G] [Finite G] {X : Type*} [Finite X] [MulAction G X]

omit [Finite G] in
/-- points with a large orbit do not matter modulo `p^k` -/
lemma card_large_orbits {p k : ℕ} [Fact p.Prime] (hG : IsPGroup p G) :
    p^k ∣ Nat.card {x : X // p^k ≤ (stabilizer G x).index} := by
  classical
  let Y : SubMulAction G X :=
    { carrier := {x | p^k ≤ (stabilizer G x).index}
      smul_mem' := by
        intro g x hx
        simp only [Set.mem_ofPred_eq] at hx ⊢
        have : (stabilizer G (g • x)).index = (stabilizer G x).index := by
          rw [index_stabilizer, index_stabilizer, orbit_smul]
        rwa [this] }
  show p^k ∣ Nat.card Y
  rw [Nat.card_congr (selfEquivSigmaOrbits G Y)]
  have := Fintype.ofFinite (Quotient (orbitRel G Y))
  rw [Nat.card_sigma]
  apply Finset.dvd_sum
  intro ω _
  induction ω using Quotient.inductionOn with
  | h y =>
  obtain ⟨x, hx⟩ := y
  have h1 : Nat.card (orbit G (Quotient.out (⟦(⟨x, hx⟩ : Y)⟧ : Quotient (orbitRel G Y)))) = (stabilizer G x).index := by
    have : orbit G (Quotient.out (⟦(⟨x, hx⟩ : Y)⟧ : Quotient (orbitRel G Y))) = orbit G (⟨x, hx⟩ : Y) := by
      rw [orbit_eq_iff]
      exact (orbitRel_apply (G := G)).1 (Quotient.exact (Quotient.out_eq (s := orbitRel G Y) _))
    rw [this, ← SubMulAction.stabilizer_of_subMul (m := (⟨x, hx⟩ : Y)), index_stabilizer]
    rfl
  rw [h1]
  have hfin : Finite (orbit G x) := Set.toFinite _
  have hne : (stabilizer G x).index ≠ 0 := by
    rw [index_stabilizer]
    exact (Set.ncard_pos (Set.toFinite _)).2 ⟨x, mem_orbit_self x⟩ |>.ne'
  have : (stabilizer G x).FiniteIndex := ⟨hne⟩
  obtain ⟨m, hm⟩ := (IsPGroup.index hG (stabilizer G x))
  rw [hm]
  have hx' : p^k ≤ (stabilizer G x).index := hx
  rw [hm] at hx'
  exact pow_dvd_pow p ((Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).1 hx')

open Classical in
/-- **Small-orbit formula.** `F` lists subgroups of index `< p^k`, with integer weights `c`, so that for every
subgroup `S` of index `< p^k` the weights of the listed subgroups below `S` add up to `1`. -/
theorem small_orbit {p k : ℕ} [Fact p.Prime] (hG : IsPGroup p G) {ι : Type*} (F : Finset ι)
    (K : ι → Subgroup G) (c : ι → ℤ) (hidx : ∀ i ∈ F, (K i).index < p^k)
    (hw : ∀ S : Subgroup G, S.index < p^k → (∑ i ∈ F with K i ≤ S, c i) = 1) :
    (Nat.card X : ℤ) ≡ ∑ i ∈ F, c i * Nat.card (fixedPoints (K i) X) [ZMOD (p:ℤ)^k] := by
  classical
  have := Fintype.ofFinite X
  have h1 : ∑ i ∈ F, c i * (Nat.card (fixedPoints (K i) X) : ℤ) =
      ∑ x : X, ∑ i ∈ F with K i ≤ stabilizer G x, c i := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 2
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_fixedPoints]
    constructor
    · intro h g hg; exact h ⟨g, hg⟩
    · rintro h ⟨g, hg⟩; exact h hg
  have h2 : ∀ x : X, (∑ i ∈ F with K i ≤ stabilizer G x, c i) = if p^k ≤ (stabilizer G x).index then 0 else 1 := by
    intro x
    split_ifs with h
    · apply Finset.sum_eq_zero
      intro i hi
      simp only [Finset.mem_filter] at hi
      have h3 := Subgroup.index_antitone hi.2
      have := hidx i hi.1
      omega
    · exact hw (stabilizer G x) (not_le.1 h)
  rw [h1, Finset.sum_congr rfl fun x _ => h2 x]
  have h3 : (∑ x : X, if p^k ≤ (stabilizer G x).index then (0:ℤ) else 1) =
      Nat.card X - Nat.card {x : X // p^k ≤ (stabilizer G x).index} := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.card_univ,
      ← Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset X)) (fun x => p^k ≤ (stabilizer G x).index)]
    rw [Finset.sum_ite]
    simp
  rw [h3]
  have h4 := card_large_orbits (X := X) (k := k) hG
  rw [Int.modEq_iff_dvd]
  have h5 : ((p:ℤ)^k) ∣ (Nat.card {x : X // p^k ≤ (stabilizer G x).index} : ℤ) := by exact_mod_cast h4
  simpa using h5

end Dedekind
