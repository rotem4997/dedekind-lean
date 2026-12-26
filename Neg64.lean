import Dedekind.Data.M10mod64
open Dedekind
/-! Negative controls for the mod 64 proof.  Every `#guard` below must pass: right data are accepted, wrong data are refused.
Run with `lake build Neg64` (library `Neg64` in the lakefile), so that the compiled programs are used. -/
namespace Neg64
def C := M10mod64.cert
def R := M10mod64.reps
def drop (i : Nat) : Cert := { C with entries := C.entries.eraseIdxIfInBounds i }
-- the residue
#guard C.check R 48
#guard C.check R 112
#guard [0, 16, 32, 47, 49].all fun r => !C.check R r
-- one wrong value, one missing subgroup, one wrong weight
#guard !C.check (R.modify 500 fun r => (r.1, r.2 + 1)) 48
#guard [0, 500, 6000, 12000, 16467].all fun i => !(drop i).check R 48
#guard !({ C with entries := C.entries.modify 12000 fun e => { e with wt := e.wt + 1 } } : Cert).check R 48
-- the lattice program: wrong size of the lattice, a word that is not a word of 6 variables
#guard Fold.gridL [[(0, 2), (1, 3), (2, 3)]] 494 = some 244
#guard Fold.gridL [[(0, 2), (1, 3), (2, 3)]] 495 = none
#guard Fold.gridL [[(0, 2), (1, 7)]] 494 = none
#guard Fold.twistL [[(0, 2), (1, 3), (4, 5)]] 8601 [] = none
-- the small Dedekind numbers from the counter that splits into components, modulo 2^30
#guard countD 4 [([], false)] [none] = some 168
#guard countD 5 [([], false)] [none] = some 7581
-- a symmetry that does not normalise the group is refused
#guard countD 5 [([(0, 1)], false)] [some [(1, 2)]] = none
#guard countL 5 [([], false)] [none] [(31, true), (31, false)] = none
end Neg64
