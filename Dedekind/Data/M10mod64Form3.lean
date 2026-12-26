import Dedekind.FoldLink

/-! Generated file. -/

namespace Dedekind.M10mod64

open Collapse

def s3 : Gens × ℕ := (twGens [[(0, 2), (1, 3)]] [], 212)
theorem s3_ok : Nat.card {f : D 10 // ∀ g ∈ s3.1, gEl 10 g • f = f} ≡ s3.2 [MOD 256] :=
  card_twistL (N := 24302) (by native_decide) (card_fixed (piv := pivLow) (by native_decide))

end Dedekind.M10mod64
