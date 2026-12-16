import Lean
import Lean.Replay
open Lean

/- Reconstruct the dependency set from the actual terms. Include constructors and
   all members of a mutual inductive family needed to rebuild its declaration. -/
abbrev Table := Std.HashMap Name ConstantInfo

def dependencies (env : Kernel.Environment) (roots : Array Name) : IO Table := do
  let mut pending := roots
  let mut seen : Table := {}
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if seen.contains n then continue
    let some ci := env.find? n | throw <| IO.userError s!"Missing dependency {n}"
    if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"Unsafe or partial: {n}"
    seen := seen.insert n ci
    for name in ci.getUsedConstantsAsSet do
      if !seen.contains name then pending := pending.push name
    match ci with
    | .inductInfo info => pending := pending ++ info.all.toArray
    | .quotInfo _ => pending := pending.push `Eq
    | .axiomInfo _ =>
      unless [`propext, `Classical.choice, `Quot.sound].contains n do
        throw <| IO.userError s!"Unexpected axiom {n}"
    | _ => pure ()
  return seen

def verify (moduleName target : Name) : IO Unit := do
  let env ← importModules #[{module := moduleName}] {} (trustLevel := 0) (level := .private)
  let origin := env.toKernelEnv
  let some (.thmInfo _) := origin.find? target | throw <| IO.userError "Expected a theorem"
  let some idx := env.getModuleIdxFor? target | throw <| IO.userError "No originating module"
  unless env.header.moduleNames[idx.toNat]! == moduleName do
    throw <| IO.userError "Unexpected defining module"
  let terms ← dependencies origin #[target]
  let mut axioms : Array String := #[]
  let mut theorems := 0
  let mut modules : NameSet := {}
  for (n, ci) in terms do
    if let some i := env.getModuleIdxFor? n then modules := modules.insert env.header.moduleNames[i.toNat]!
    match ci with
    | .thmInfo _ => theorems := theorems + 1
    | .axiomInfo _ => axioms := axioms.push n.toString
    | _ => pure ()
  IO.println s!"Theorem {target} in {moduleName}"
  IO.println s!"Closure: {terms.size} declarations, {theorems} theorems, {modules.size} modules"
  IO.println s!"Axioms from terms: {axioms.qsort (· < ·)}"
  -- A single quotDecl adds all four quotient primitives. Install it exactly
  -- once in an empty kernel using just Quot and its prerequisites.
  let blank ← mkEmptyEnvironment 0
  let seed ← dependencies origin #[`Quot]
  let base ← blank.replay seed
  let mut rest := terms
  for (n, _) in terms do
    if (base.toKernelEnv.find? n).isSome then rest := rest.erase n
  let result := (← base.replay rest).toKernelEnv
  for (n, ci) in terms do
    let some checked := result.find? n | throw <| IO.userError s!"Missing after replay: {n}"
    unless checked.type == ci.type && checked.levelParams == ci.levelParams &&
        checked.value? (allowOpaque := true) == ci.value? (allowOpaque := true) do
      throw <| IO.userError s!"Changed declaration: {n}"
  IO.println s!"PASS: replayed {target} and verified all {terms.size} declarations from an empty kernel"

def main : IO Unit := do
  initSearchPath (← findSysroot)
  verify `Optimal.Field.Projected `Optimal.Field.projected
  verify `Reduction `WeightedPotts.weighted_variance
  verify `Pinning `WeightedPotts.pinned_variance
