import Wow422a
import Lean

/-! Axiom audit: prints the axioms of every declaration in the `Wow422a`
namespace and fails if any lies outside `propext`, `Classical.choice`,
`Quot.sound`.  Run from `formalization/`:
`lake env lean ../verification/Audit.lean` -/

open Lean Elab Command

elab "#audit_wow422a" : command => do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let names := env.constants.toList.filterMap fun (n, ci) =>
    if (`Wow422a).isPrefixOf n && !n.isInternal && ci matches .thmInfo _ then some n else none
  let names := names.toArray.qsort (·.toString < ·.toString)
  let mut bad : Nat := 0
  for n in names do
    let axs ← liftCoreM <| Lean.collectAxioms n
    let axs := axs.qsort (·.toString < ·.toString)
    if axs.any (!allowed.contains ·) then bad := bad + 1
    logInfo m!"{n}: {axs.toList}"
  logInfo m!"theorems audited: {names.size}; disallowed: {bad}"
  if bad > 0 then throwError "disallowed axioms found"

#audit_wow422a
