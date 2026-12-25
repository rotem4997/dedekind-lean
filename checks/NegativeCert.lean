import Dedekind.Data.M7mod16
import Dedekind.Data.M10mod27
open Dedekind
-- negative controls: wrong residue, one entry missing, one weight changed, wrong fixed-point number, non-symmetry
#eval (M7mod16.cert.check M7mod16.reps 6, M7mod16.cert.check M7mod16.reps 7)
#eval ({M7mod16.cert with entries := M7mod16.cert.entries.eraseIdx! 5}).check M7mod16.reps 6
#eval ((List.range 134).filter fun i => ({M7mod16.cert with entries := M7mod16.cert.entries.eraseIdx! i}).check M7mod16.reps 6)
#eval ({M10mod27.cert with entries := M10mod27.cert.entries.modify 3 fun e => {e with wt := e.wt + 27}}).check M10mod27.reps 16
#eval countWith 6 [([(0,1),(1,2)],false)] pivHigh
#eval countSym 6 [([(0,1),(1,2)],false)] [[(2,3)]] pivHigh
#print axioms Cert.sound
#print axioms card_fixed_sym
example : (∀ (n : ℕ), M n = Nat.card {f : (Fin n → Bool) → Bool // Monotone f}) := fun _ => rfl
