module

public import PfvAdders.Adder.Spec
meta import PfvAdders.Adder.Spec

/-!
# Small-`n` checks

The definitions are executable, so node counts can be checked by running
them. We use a 3-bit adder (7 variables); `n = 4` works too but takes
minutes. The per-level counts show the pattern of PolyAdd's Figs. 6–8
and agree with the Python cross-check.
-/

-- These checks are the point of this file.
set_option linter.hashCommand false

namespace PfvAdders.Adder

open BDD

-- Per-level widths of `s₂` for a 3-bit adder: cin, a₀, b₀, a₁, b₁, a₂, b₂.
#guard (List.range 7).map (widthAt (sum 3 2)) == [1, 2, 1, 2, 1, 2, 2]
-- `c₂`: 1 + 3·3 = 10 internal nodes.
#guard (List.range 7).map (widthAt (carry 3 2)) == [1, 2, 1, 2, 1, 2, 1]
#guard size (sum 3 2) == 3 * 2 + 5
#guard size (carry 3 2) == 3 * 2 + 4
-- PolyAdd Lemma 1 on bits 1 … 2: `p` has 1 + 2 per bit, `g` has 1, 1, 2, 1.
#guard (List.range 7).map (widthAt (prop 3 2 1)) == [0, 0, 0, 1, 2, 1, 2]
#guard (List.range 7).map (widthAt (gen 3 2 1)) == [0, 0, 0, 1, 1, 2, 1]
#guard size (prop 3 2 1) == 3 * (2 - 1 + 1)
#guard size (gen 3 2 1) == 3 * (2 - 1) + 2

end PfvAdders.Adder
