import Dedekind.Sym

/-! `M 7`, exactly. First formalised by Fichte and Szeider (count-catcher, arXiv:2610.36196); this is an
independent check with our counter. -/

namespace Dedekind

theorem M7_exact : M 7 = 2414682040998 := by
  have h := card_fixed_sym (n := 7) (gens := []) (sy := [[(0,1)],[(1,2)],[(2,3)],[(3,4)],[(4,5)],[(5,6)]])
    (piv := pivHigh) (path := false) (v := 2414682040998) (by native_decide)
  rw [← h, M]
  exact Nat.card_congr (Equiv.subtypeUnivEquiv (by simp)).symm

theorem M6_exact : M 6 = 7828354 := M_eq (piv := pivHigh) (by native_decide)
theorem M5_exact : M 5 = 7581 := M_eq (piv := pivHigh) (by native_decide)

end Dedekind
