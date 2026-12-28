import DedekindRot

/-! One 3-cycle: the program gives 25 modulo 27. -/

namespace Dedekind.M10mod81

open Dedekind.Fold

theorem run_one : rotOneAll 4 = some 25 := by native_decide

end Dedekind.M10mod81
