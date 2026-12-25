import Dedekind.Data.Final
import Dedekind.Data.M7exact
import Dedekind.LemmaZ
import Lean
open Lean Elab Command
#check @Dedekind.M10_mod_75600
#check @Dedekind.card_mod_75600
run_cmd do
  for n in [``Dedekind.M10_mod_75600, ``Dedekind.M7_exact, ``Dedekind.exists_fixed_iff, ``Dedekind.Cert.sound] do
    let a ← liftCoreM (collectAxioms n)
    let nat := a.filter fun x => (x.toString.splitOn "native_decide").length > 1
    let other := a.filter fun x => (x.toString.splitOn "native_decide").length == 1
    logInfo m!"{n}: native {nat.size}, other {other}"
