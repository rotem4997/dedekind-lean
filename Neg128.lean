import Dedekind.Data.M10mod128
open Dedekind Dedekind.M10mod128 Dedekind.Fold
/-! Negative controls for the mod 128 proof: right data are accepted, wrong data are refused. -/
namespace Neg128
def C := cert
def R := known.toArray
def drop (i : Nat) : Cert := { C with entries := C.entries.eraseIdxIfInBounds i }
#guard C.check R 48
#guard [0, 16, 47, 49, 112].all fun r => !C.check R r
-- one wrong value, one missing subgroup, one wrong weight
#guard !C.check (R.modify (R.size - 1) fun r => (r.1, r.2 + 1)) 48
#guard [0, 500, 12000, 24582].all fun i => !(drop i).check R 48
#guard !({ C with entries := C.entries.modify 24582 fun e => { e with wt := e.wt + 1 } } : Cert).check R 48
-- the lattice programs refuse a wrong size of the lattice
#guard klein [(0, 2), (1, 3)] [] 308 24302 = none
#guard cube [[(4, 5)], [(2, 3)], [(0, 1)]] [] 979 = none
end Neg128
