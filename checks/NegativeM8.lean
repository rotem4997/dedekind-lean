import Dedekind.Lat4
open Dedekind.Gram
-- a wrong value, a wrong weight, a missing class, and a wrong value of a small job must be refused
#eval J8_7.length
#eval job T4 (J8_7.drop 30)
#eval job T4 [((J8_7.getD 63 default).1, (J8_7.getD 63 default).2.1, 1, (J8_7.getD 63 default).2.2.2 + 1)]
#eval (P4.map r4).isPerm (J8.flatMap fun e => List.replicate e.2.2.1 (e.1, e.2.1))
#eval (P4.map r4).isPerm (J8.tail.flatMap fun e => List.replicate e.2.2.1 (e.1, e.2.1))
#eval (P4.map r4).isPerm ((J8.map fun e => (e.1, e.2.1, 1, e.2.2.2)).flatMap fun e => List.replicate e.2.2.1 (e.1, e.2.1))
