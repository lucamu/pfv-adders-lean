import PfvAdders

/-!
Fails unless every declaration of the project depends only on the standard
axioms `propext`, `Classical.choice` and `Quot.sound` (so no `sorry`, no
`native_decide`, no added axioms). Run with `lake env lean scripts/CheckAxioms.lean`.
-/

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let ours := env.constants.fold (init := #[]) fun acc n _ =>
    if (`PfvAdders).isPrefixOf n && !n.isInternal then acc.push n else acc
  let std := [``propext, ``Classical.choice, ``Quot.sound]
  let mut bad : Array (Name × Name) := #[]
  for n in ours do
    for a in ← collectAxioms n do
      unless std.contains a do bad := bad.push (n, a)
  if bad.isEmpty then
    logInfo m!"axiom check: {ours.size} declarations, standard axioms only"
  else
    throwError m!"non-standard axioms: {bad.toList}"
