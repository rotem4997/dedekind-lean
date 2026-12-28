import DedekindRot

/-! Two 3-cycles: the program gives 88 modulo 243 (about 35 minutes on 4 cores, 9 GB). -/

namespace Dedekind.M10mod81

open Dedekind.Fold

theorem run_two : rotTwo cy1 cent1 norm1 7828354 = some 88 := by native_decide

end Dedekind.M10mod81
