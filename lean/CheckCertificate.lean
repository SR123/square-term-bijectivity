import SquareCertificate
import PaperTriple
import Lean.Util.CollectAxioms

/-! Run after building the project. Scan transitive axiom dependencies in
all 14 local modules, including the original eight. No list of theorem names
is used to select the declarations that are checked. -/
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mods := #[`Cycle372Collision, `SquareGroups, `SquareTerms, `SquareSoundness, `SquareWitness, `SquareReduction, `PaperTriple, `SquareGap, `SquareSizes, `SquareOccurrence, `SquareMix, `SquareDispersion, `SquareGrowth, `SquareCertificate]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut state : Lean.CollectAxioms.State := {}
  let mut total := 0
  for mod in mods do
    let some idx := env.header.moduleNames.idxOf? mod
      | throwError "module missing: {mod}"
    let names := env.header.moduleData[idx]!.constNames
    if names.isEmpty then throwError "no declarations: {mod}"
    for nm in names do
      if (env.checked.get.find? nm).isNone then throwError "declaration missing: {nm}"
      let (_, next) := ((Lean.CollectAxioms.collect nm).run env).run state
      for ax in next.axioms do
        unless allowed.contains ax do throwError "unexpected axiom {ax} via {nm}"
      state := next
    total := total + names.size
    logInfo m!"PASS {mod} ({names.size} declarations)"
  logInfo m!"PASS {mods.size} modules, {total} declarations. Transitive axioms: {state.axioms}"

open SquareBijection SquareBijection.Full
#print ThreeSizes
#check cyclic_at_size
#check triple_sizes
#check padded_sizes
#check every_variable
#check run_tuple
#check mix_bijective
#check count_bound
#check full_reduction
#check tuple_recovery
#check mixer_full
#check count_power
#check powers_infinite
#check upper_sizes
#check upper_from_cut
#check revised_certificate
#print axioms revised_certificate
#print axioms upper_from_cut
