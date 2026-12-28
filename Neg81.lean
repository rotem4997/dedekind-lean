import Dedekind.Data.M10mod81
open Dedekind Dedekind.Fold
/-! Negative controls for the mod 81 proof.  Every `#guard` below must pass: right data are accepted, wrong data are refused.
Run with `lake build Neg81`, so that the compiled programs are used. -/
namespace Neg81
def C := M10mod81.cert
def R := M10mod81.reps 25
def drop (i : Nat) : Cert := { C with entries := C.entries.eraseIdxIfInBounds i }
-- the residue
#guard C.check R 16
#guard (List.range 81).all fun r => C.check R r == (r == 16)
-- one wrong count: exactly the counts with a non-zero total weight matter
#guard (List.range 15).all fun i => [0, 1, 2, 3, 6, 7, 8, 12, 13, 14].contains i == !C.check (R.modify i fun r => (r.1, r.2 + 1)) 16
-- the count for one 3-cycle matters modulo 27 only
#guard (List.range 81).all fun v => C.check (M10mod81.reps v) 16 == (v % 27 == 25)
-- a missing subgroup, a wrong weight, a wrong representative
#guard (List.range C.entries.size).all fun i => !(drop i).check R 16
#guard !({ C with entries := C.entries.modify 5 fun e => { e with wt := e.wt + 1 } } : Cert).check R 16
#guard !({ C with entries := C.entries.modify 0 fun e => { e with rep := some 13 } } : Cert).check R 16
-- the programs refuse words that are not of order 3, lists that are not centralisers, and a wrong size of the lattice
#guard !wordsOk [(0, 1)] cent1 norm1
#guard !wordsOk cy1 sym6 sym6
#guard wordsOk cy1 cent1 norm1 && wordsOk (cy1 ++ cy2) cent2 norm2
end Neg81
