import Lean
import Paper1

/-! Audit only. This file is outside the proof import tree.
Check private and generated declarations too. Trace reference paths inside this
project through both the type and the body of each imported declaration. -/

open Lean

def projectDependencies (env : Environment) (root : Name) (fuel : Nat) : IO NameSet := do
  let mut seen : NameSet := {}
  let mut layer := #[root]
  for _ in [:fuel + 1] do
    if layer.isEmpty then return seen
    let mut next := #[]
    for n in layer do
      if seen.contains n then continue
      seen := seen.insert n
      let some ci := env.find? n | throw (IO.userError s!"Missing {n}")
      for d in ci.getUsedConstantsAsSet do
        let some idx := env.getModuleIdxFor? d | continue
        if (`Paper1).isPrefixOf env.header.moduleNames[idx.toNat]! then
          next := next.push d
    layer := next
  throw (IO.userError "Incomplete dependency traversal")

#eval show CoreM Unit from do
  let env ← getEnv
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut count := 0
  let mut modules := 0
  for i in [:env.header.moduleNames.size] do
    if !(`Paper1).isPrefixOf env.header.moduleNames[i]! then continue
    modules := modules + 1
    for n in env.header.moduleData[i]!.constNames do
      let axs ← collectAxioms n
      for ax in axs do
        unless allowed.contains ax do throwError "Unexpected axiom {ax} in {n}"
      count := count + 1
  IO.println s!"{modules} project modules, {count} entries checked against the axiom allowlist"
  for root in [`Paper1.super_nec, `Paper1.super_suff, `Paper1.quadratic, `Paper1.sub_nec,
      `Paper1.sub_suff, `Paper1.classification, `Paper1.converse, `Paper1.forward, `Paper1.main_goal] do
    let deps ← projectDependencies env root count
    let hasDisk := deps.contains `Paper1.DiskQC
    let usesBlock := deps.contains `Paper1.diskRadius_qc
    let expected := [`Paper1.forward, `Paper1.main_goal].contains root
    unless hasDisk == expected && usesBlock == expected do
      throwError "Unexpected disk dependency for {root}"
    IO.println s!"{root}    DiskQC={hasDisk}    diskRadius_qc={usesBlock}"
