module

public meta import Lean
public import Mathlib.Tactic.Linter.UnusedTactic

public meta section

/-!
# `traced`: print a proof step by step

`traced` runs a tactic block one step at a time. After each step it logs the
step and the goals that are left, so checking the file shows how the proof
gets from the statement to `no goals`:

```
example (a b : ℕ) (h : a = b) : b = a := by
  traced
    note "Turn the goal around"
    symm
    exact h
```

`note "…"` is a comment that shows up in the trace; outside `traced` it does
nothing.

Only the top-level steps of the block are traced: a nested block (`·`, `<;>`,
`by` inside `have`) is one step. To see which lemmas an automatic step such
as `simp` used, write `simp?` instead.

This file is not part of the library (`PfvAdders.lean` does not import
it). It is used by `PfvAdders/Trace.lean`.
-/

namespace PfvAdders.Traced

open Lean Elab Tactic

/-- `traced tacs` runs `tacs` step by step and logs each step with the goals
it leaves. -/
syntax (name := traced) "traced " tacticSeq : tactic

/-- `note "text"` prints `text` when it occurs in a `traced` block, and does
nothing otherwise. -/
syntax (name := note) "note " str : tactic

@[tactic note] def evalNote : Tactic := fun _ => pure ()

/- `note` never changes the goal; that is intended. -/
allow_unused_tactic PfvAdders.Traced.note

/-- The goals left after a step, one block per goal. -/
def goalsMsg (gs : List MVarId) : MessageData :=
  match gs with
  | [] => "  ✓ no goals"
  | [g] => m!"{g}"
  | gs => m!"{gs.length} goals:\n" ++ MessageData.joinSep (gs.map (m!"{·}")) "\n\n"

/-- The steps of a `tacticSeq`, whether written on separate lines or in
`{ … }` / with `;`. -/
def steps (seq : Syntax) : Array Syntax :=
  (seq[0][0].getSepArgs).filter (·.getKind != nullKind)

@[tactic traced] def evalTraced : Tactic := fun stx => do
  for tac in steps stx[1] do
    if tac.getKind == ``note then
      evalTactic tac
      logInfoAt tac m!"— {tac[1].isStrLit?.getD ""}"
      continue
    evalTactic tac
    logInfoAt tac m!"▶ {← PrettyPrinter.ppTactic ⟨tac⟩}\n{goalsMsg (← getUnsolvedGoals)}"

end PfvAdders.Traced
