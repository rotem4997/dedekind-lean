import DedekindRot

/-! Three 3-cycles: the program gives 16 modulo 243 (about 15 minutes on 4 cores, 9 GB). -/

namespace Dedekind.M10mod81

open Dedekind.Fold

theorem run_three : rotTwo (cy1 ++ cy2) cent2 norm2 7828354 = some 16 := by native_decide

end Dedekind.M10mod81
