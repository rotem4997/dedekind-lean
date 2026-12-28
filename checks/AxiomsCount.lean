import Dedekind.Main1814400
import Dedekind.Main128
import Dedekind.Main81
import Dedekind.Main64
import Dedekind.Main32
import Dedekind.Main10
import Dedekind.Main8
import Dedekind.Data.M7exact
import Dedekind.LemmaZ
import Dedekind.Forcing
import Lean
/-! For each theorem: the number of `native_decide` axioms, and the list of all other axioms.
Needs the full build (`build.sh`, `build128.sh`, `build81.sh`). -/
open Lean Elab Command
run_cmd do
  for n in [``natCard_monotone_ten_modEq_1814400, ``card_monotone_ten_modEq_1814400, ``card_antichain_ten_modEq_1814400,
      ``natCard_monotone_ten_modEq_128, ``natCard_monotone_ten_modEq_604800, ``card_monotone_ten_modEq_604800,
      ``card_antichain_ten_modEq_604800, ``natCard_monotone_ten_modEq_81, ``natCard_monotone_ten_modEq_64, ``natCard_monotone_ten_modEq_302400, ``card_monotone_ten_modEq_302400,
      ``card_antichain_ten_modEq_302400, ``natCard_monotone_ten_modEq_151200, ``natCard_monotone_ten_two_adic,
      ``natCard_monotone_ten_modEq, ``natCard_monotone_eight, ``card_antichain_eight, ``Dedekind.M7_exact,
      ``Dedekind.M_eq_antichains, ``Dedekind.exists_fixed_iff, ``Dedekind.Cert.sound, ``Dedekind.Cert.sound_mod,
      ``Dedekind.Collapse.M_add_four, ``Dedekind.Collapse.count_grid, ``Dedekind.Quotient.trace_quotient,
      ``Dedekind.Quotient.M_add_four_trace] do
    let a ← liftCoreM (collectAxioms n)
    let nat := a.filter fun x => (x.toString.splitOn "native_decide").length > 1
    let other := a.filter fun x => (x.toString.splitOn "native_decide").length == 1
    logInfo m!"{n}: native {nat.size}, other {other}"
