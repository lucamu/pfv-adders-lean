# PFV Adders Lean Proofs

Machine-checked polynomial formal verification of adder circuits in Lean 4 and
Mathlib. This development accompanies a paper currently under review.

Polynomial formal verification (PFV) proves that BDD-based verification of a
whole class of circuits stays polynomial in the bitwidth `n`. The published
bounds for adders are pen-and-paper proofs. This repository proves them, and
tighter ones, in Lean for every `n`:

* **exact BDD sizes** of the sum, carry, generate and propagate functions,
  with and without carry-in, and of every bit range with a variable or
  constant carry-in;
* **verification cost** of symbolic simulation for the ripple-carry adder
  (RCA), the conditional-sum adder (CoSA) and the carry-lookahead adder (CLA)
  over *any* prefix network, instantiated for the serial, Kogge–Stone,
  Brent–Kung and all Ladner–Fischer networks, with and without carry-in;
* **functional correctness** of every circuit: it computes `a + b (+ cin)`;
* every cost bound also as an **`O(·)` statement** with one constant for all
  widths, e.g. `O(n³)` instead of `O(n⁴)` for Kogge–Stone and Ladner–Fischer.

There is no `sorry`, and every declaration depends only on Lean's three
standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Where to start

[`PfvAdders/Results.lean`](PfvAdders/Results.lean) lists every result with its
full statement and points to the file that proves it. It has one section for
the results of the accompanying paper, ordered like its sections and Table I,
and one section per formalized publication:

* R. Drechsler, *PolyAdd: Polynomial Formal Verification of Adder Circuits*,
  DDECS 2021;
* A. Mahzoon and R. Drechsler, *Late Breaking Results: Polynomial Formal
  Verification of Fast Adders*, DAC 2021;
* A. Mahzoon and R. Drechsler, *Polynomial Formal Verification of Prefix
  Adders*, ATS 2021;
* R. Drechsler and A. Mahzoon, *Towards Polynomial Formal Verification of
  AI-Generated Arithmetic Circuits*, ISDCS 2023.

## What is assumed

* **BDD size is semantic.** `size f` is the number of internal nodes of the
  reduced ordered BDD of `f`, defined by counting distinct cofactors per level.
  Terminals are not counted. No pointer-based BDD package is modeled.
* **The cost of one `ite` call is assumed**, not proved: at most
  `K · ‖F‖ · ‖G‖ · ‖H‖` with `‖F‖ = size F + 2`, the standard bound for a BDD
  package with a unique table and a computed table. It is the field `cost_le`
  of the structure `IteCost`, and every cost theorem takes it as a hypothesis.
* **Circuits** are explicit lists of gates in topological order; symbolic
  simulation makes one `ite` call per gate, with a fixed operand order.

The variable order is the interleaved order `cin, a₀, b₀, a₁, b₁, …`.

## Building

The Lean toolchain is managed by [elan](https://github.com/leanprover/elan);
the Lean and Mathlib versions are pinned in `lean-toolchain` and
`lakefile.toml` (Lean 4.37.0).

```sh
lake exe cache get    # prebuilt Mathlib
lake build
lake env lean scripts/CheckAxioms.lean   # no sorry, standard axioms only
```

To see the main proofs step by step, with the goals after every step and a
note on what each step does:

```sh
lake build PfvAdders.Util.Traced   # once
lake env lean PfvAdders/Trace.lean
```

`Trace.lean` covers PolyAdd's Theorems 1–4 and the paper's tighter bounds: the
RCA from exact sizes, the CoSA without the `log n` factor, the CLA for any
prefix network with per-node weights, `LF₀`, and any network without carry-in.
Writing `traced` in front of the steps of any other proof prints it the same
way.

## Checking everything

```sh
scripts/check.sh       # build, axiom check, cross-check up to n = 256
scripts/check.sh 10    # cross-check up to n = 1024 as in the paper (about 6 min more)
```

The script stops at the first failure.

## Empirical cross-check

`experiments/` simulates the same netlists with a small instrumented BDD
package and with CUDD 3.0.0 for `n = 4 … 1024`, checks that the output BDDs
and the exact sizes agree with the Lean results, and that the measured work
stays within the proved bounds.

* `python3 experiments/e5_crosscheck.py 10` runs the in-house package (about
  3 min, Python 3 only) and writes `experiments/out/e5_results.csv`.
* `experiments/e5_cudd.py 10` runs CUDD through the Python package `dd`
  (`experiments/requirements.txt`; `scripts/check.sh` installs it into `.venv`)
  and writes `experiments/out/e5_cudd.csv`.
* `python3 experiments/e5_plot.py` draws `experiments/out/e5_figure.pdf`
  (needs matplotlib).

The CSV files and the figure from the paper's run are included.

## Layout

* `PfvAdders/BDD/`: BDD theory, independent of adders
  * `Basic.lean`: semantic BDD size (cofactors, `width`, `size`)
  * `StateBound.lean`: the state-counting lemma; `size (f ∧ g) ≤ size f + size g`
    for functions on disjoint, ordered variable blocks
  * `Word.lean`: Boolean functions given on bit sequences
  * `CostModel.lean`: the assumed `ite` cost, gates, simulation cost
* `PfvAdders/Adder/`: the adders
  * `Spec.lean`: carry, sum, generate and propagate; correctness against `+`
  * `Steps.lean`, `SizeBounds.lean`: exact BDD sizes
  * `Circuit.lean`, `RCA.lean`, `CoSA.lean`, `CLA.lean`: the circuits and
    their cost
  * `Prefix.lean`: Kogge–Stone, Brent–Kung, Ladner–Fischer and serial prefix
    networks (completeness, node counts, cost)
  * `SpanCost.lean`: CLA cost from exact operand sizes, per network
  * `NoCin.lean`, `CLANoCin.lean`: the circuits without carry-in
  * `Asymptotics.lean`: the cost bounds as `O(·)` statements
  * `Examples.lean`: small-`n` checks by evaluation
* `PfvAdders/Results.lean`: every result, by paper
* `PfvAdders/Trace.lean`, `PfvAdders/Util/Traced.lean`: step-by-step proof
  traces (not part of `lake build`)
* `scripts/`: the full check and the axiom check
* `experiments/`: the empirical cross-check

## License

MIT, see [`LICENSE`](LICENSE).
