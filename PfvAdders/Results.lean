module

public import PfvAdders.Adder.RCA
public import PfvAdders.Adder.CoSA
public import PfvAdders.Adder.CLA
public import PfvAdders.Adder.Prefix
public import PfvAdders.Adder.SpanCost
public import PfvAdders.Adder.Asymptotics
public import PfvAdders.Adder.CLANoCin
public import PfvAdders.Adder.NoCin

@[expose] public section

/-!
# Results: every proved statement, by paper

**Start here.** This file restates the results of the development with their
full statements and points to the files that prove them. It proves nothing new:
each entry is a one-line application of a theorem elsewhere, so the kernel
checks that the statement shown here is the one proved.

The sections follow

1. the paper this development accompanies (under review), by its sections and
   Table I;
2. the published statements it formalizes:
   * R. Drechsler, *PolyAdd: Polynomial Formal Verification of Adder
     Circuits*, DDECS 2021 ("PolyAdd");
   * A. Mahzoon and R. Drechsler, *Late Breaking Results: Polynomial Formal
     Verification of Fast Adders*, DAC 2021;
   * A. Mahzoon and R. Drechsler, *Polynomial Formal Verification of Prefix
     Adders*, ATS 2021;
   * R. Drechsler and A. Mahzoon, *Towards Polynomial Formal Verification of
     AI-Generated Arithmetic Circuits*, ISDCS 2023.

## Conventions that hold throughout

* **BDD model.** BDDs are semantic: `size f` is the number of internal nodes
  of the reduced ordered BDD of `f`, counted level by level as distinct
  cofactors (`BDD/Basic.lean`). We never build pointer structures.
* **Variable order.** PolyAdd's interleaved order `cin, a₀, b₀, a₁, b₁, …`
  (variables `0, 1, 2, …`, `Adder/Spec.lean`).
* **Counting.** `size` counts internal nodes only. PolyAdd's Theorem 1 counts
  the two terminals as well; its Lemma 1 does not.
* **Cost model.** The bound `ite(F, G, H) ≤ K · ‖F‖ · ‖G‖ · ‖H‖` with
  `‖F‖ = size F + 2` is assumed, not proved: it is the field `cost_le` of the
  structure `IteCost`, which every cost theorem takes as a parameter. `K` is a
  constant of the BDD package (`BDD/CostModel.lean`).
* **Circuits.** Each adder is an explicit list of gates in topological order;
  each gate is one `ite` call with a fixed operand order. `simCost` is the sum
  of the gate costs.
* **Polynomial.** Each cost bound is a concrete polynomial in `n` times `K`.
  The `O(·)` statements use one `K` for all widths (`IteCostFamily`) and
  Mathlib's `IsBigO`.
-/

namespace PfvAdders.Results

open BDD Adder Filter Asymptotics

/-! ## The paper this development accompanies -/

/-! ### Formal model: semantic BDD size (`BDD/StateBound.lean`) -/

/-- **State-counting lemma.** If every cofactor `f|ρ` at level `i` is
`F (σ ρ)` for a state `σ ρ ∈ T`, the width at level `i` is at most the number
of states whose function depends on `xᵢ`. -/
theorem width_le_of_states {m : ℕ} {S : Type*}
    (f : BoolFun m) (i : Fin m) (T : Finset S)
    (σ : (Fin m → Bool) → S) (F : S → BoolFun m) (hσ : ∀ ρ, σ ρ ∈ T)
    (hf : ∀ ρ, cofactor f i ρ = F (σ ρ)) :
    width f i ≤ (T.filter fun s => DependsOn (F s) i).card :=
  BDD.width_le_of_states f i T σ F hσ hf

/-- **State-counting lemma, exact.** Equality holds if these states are
reachable and give distinct functions. -/
theorem width_eq_of_states {m : ℕ} {S : Type*}
    (f : BoolFun m) (i : Fin m) (T : Finset S)
    (σ : (Fin m → Bool) → S) (F : S → BoolFun m) (hσ : ∀ ρ, σ ρ ∈ T)
    (hf : ∀ ρ, cofactor f i ρ = F (σ ρ))
    (hsurj : ∀ s ∈ T, DependsOn (F s) i → ∃ ρ, σ ρ = s)
    (hinj : ∀ s ∈ T, ∀ s' ∈ T, DependsOn (F s) i → DependsOn (F s') i →
      F s = F s' → s = s') :
    width f i = (T.filter fun s => DependsOn (F s) i).card :=
  BDD.width_eq_of_states f i T σ F hσ hf hsurj hinj

/-- **Ordered conjunction lemma.** If `f` reads only variables below `L` and
`g` only variables from `L` on, then `|f ∧ g| ≤ |f| + |g|`. -/
theorem size_band_le {m : ℕ} {f g : BoolFun m} {L : ℕ}
    (hf : ReadsBelow f L) (hg : ReadsFrom g L) :
    size (band f g) ≤ size f + size g :=
  BDD.size_band_le hf hg

/-! ### Exact BDD sizes (`Adder/SizeBounds.lean`, `Adder/NoCin.lean`) -/

/-- Sum bit, with carry-in: `|sᵢ| = 3i + 5`. -/
theorem size_sum {n i : ℕ} (hi : i < n) : size (sum n i) = 3 * i + 5 := Adder.size_sum hi

/-- Carry bit, with carry-in: `|cᵢ| = 3i + 4`. -/
theorem size_carry {n i : ℕ} (hi : i < n) : size (carry n i) = 3 * i + 4 :=
  Adder.size_carry hi

/-- Propagate: `|p_{j,i}| = 3(j − i + 1)`, also for `j = i`. -/
theorem size_prop {n i j : ℕ} (hij : i ≤ j) (hj : j < n) :
    size (prop n j i) = 3 * (j - i + 1) :=
  Adder.size_prop hij hj

/-- Generate: `|g_{j,i}| = 3(j − i) + 2`, also for `j = i`. -/
theorem size_gen {n i j : ℕ} (hij : i ≤ j) (hj : j < n) :
    size (gen n j i) = 3 * (j - i) + 2 :=
  Adder.size_gen hij hj

/-- Sum bit, without carry-in: `|sᵢ| = 3i + 3`. -/
theorem size_sum_noCin {n i : ℕ} (hi : i < n) : size (ncRcaSum n i) = 3 * i + 3 :=
  Adder.size_ncRcaSum hi

/-- Carry bit, without carry-in: `|cᵢ| = 3i + 2`. -/
theorem size_carry_noCin {n i : ℕ} (hi : i < n) :
    size (ncRcaCarryIn n (i + 1)) = 3 * i + 2 :=
  Adder.size_ncRcaCarry hi

/-- **Any bit range, any carry-in.** The carry out of bits `l … l+L`, with a
carry-in that is a variable or a constant (`CarryIn`). The constant case is
what the conditional-sum adder needs. -/
theorem size_carry_range (n : ℕ) (src : CarryIn) {l L : ℕ} (hsrc : src.Valid l)
    (hn : l + L < n) :
    size (lift (m := 2 * n + 1) (carryW src l (L + 1))) =
      src.cinNodes + src.vals.card + 3 * L + 1 :=
  Adder.size_carryW n src hsrc hn

/-- **Any bit range, any carry-in.** The sum bit `l + t`. -/
theorem size_sum_range (n : ℕ) (src : CarryIn) {l t : ℕ} (hsrc : src.Valid l)
    (hn : l + t < n) :
    size (lift (m := 2 * n + 1) (sumW src l t)) =
      src.cinNodes + src.vals.card + 3 * t + 2 :=
  Adder.size_sumW n src hsrc hn

/-! ### Ripple-carry and conditional-sum adders
(`Adder/RCA.lean`, `Adder/CoSA.lean`, `Adder/NoCin.lean`) -/

/-- **RCA, correct.** The circuit computes `a + b + cin` for every `n`. -/
theorem rca_correct {n : ℕ} (x : Fin (2 * n + 1) → Bool) :
    num (fun i => rcaSum n i x) 0 n + 2 ^ n * (rcaCarryIn n n x).toNat =
      num (aw (get x)) 0 n + num (bw (get x)) 0 n + (get x 0).toNat :=
  Adder.rca_correct x

/-- **RCA, linear cost per gate.** At most `6n · K · 25 (3n + 5)`, i.e. `450 n² + O(n)`. -/
theorem rca_cost {n : ℕ} (C : IteCost (2 * n + 1)) :
    simCost C (rcaGates n) ≤ 6 * n * (C.K * (25 * (3 * n + 5))) :=
  Adder.rca_simCost_le C

/-- **RCA, Table I.** From the exact operand sizes: `61.5 n² + O(n)`. -/
theorem rca_cost_exact {n : ℕ} (C : IteCost (2 * n + 1)) :
    2 * simCost C (rcaGates n) ≤ C.K * (123 * n ^ 2 + 281 * n) :=
  Adder.rca_simCost_le_exact C

/-- **RCA without carry-in, Table I.** The same `61.5 n² + O(n)`. -/
theorem rca_cost_exact_noCin {n : ℕ} (C : IteCost (2 * n + 1)) :
    2 * simCost C (ncRcaGates n) ≤ C.K * (123 * n ^ 2 + 281 * n) :=
  Adder.rcaNc_simCost_le_exact C

/-- **CoSA, correct.** The `2ᵏ`-bit conditional-sum adder computes
`a + b + cin`. -/
theorem cosa_correct (k : ℕ) (x : Fin (2 * 2 ^ k + 1) → Bool) :
    num (fun i => cosaSum k i x) 0 (2 ^ k) + 2 ^ 2 ^ k * (cosaCarry k x).toNat =
      num (aw (get x)) 0 (2 ^ k) + num (bw (get x)) 0 (2 ^ k) + (get x 0).toNat :=
  Adder.cosa_correct k x

/-- **CoSA, without `log n`.** Summing the levels as a geometric series:
`1524 · K · 16ᵏ = O(n⁴)`. -/
theorem cosa_cost_pow (k : ℕ) (C : IteCost (2 * 2 ^ k + 1)) :
    simCost C (cosaGates k) ≤ C.K * (1524 * 16 ^ k) :=
  Adder.cosa_simCost_le_pow k C

/-- **CoSA, Table I.** From the exact sizes: `(18/14) n⁴ + O(n³) ≈ 1.29 n⁴`. -/
theorem cosa_cost_exact (k : ℕ) (C : IteCost (2 * 2 ^ k + 1)) :
    14 * simCost C (cosaGates k) ≤
      C.K * (18 * (2 ^ k) ^ 4 + 428 * (2 ^ k) ^ 3 + 2353 * (2 ^ k) ^ 2 + 938 * k * 2 ^ k +
        987 * 2 ^ k + 168) :=
  Adder.cosa_simCost_le_exact k C

/-- **CoSA without carry-in, Table I.** `(48/70) n⁴ + O(n³) ≈ 0.69 n⁴`. -/
theorem cosa_cost_exact_noCin (k : ℕ) (C : IteCost (2 * 2 ^ k + 1)) :
    70 * simCost C (ncCosaGates (2 ^ k) k) ≤
      C.K * (48 * (2 ^ k) ^ 4 + 862 * (2 ^ k) ^ 3 + 5112 * (2 ^ k) ^ 2 + 4690 * k * 2 ^ k) :=
  Adder.cosaNc_simCost_le_exact k C

/-! ### Carry-lookahead adders over any prefix network
(`Adder/CLA.lean`, `Adder/Prefix.lean`, `Adder/SpanCost.lean`) -/

/-- **CLA, correct.** For every complete prefix network, the adder computes
`a + b + cin`. -/
theorem cla_correct {n : ℕ} {nodes : List PNode} (hc : Complete n nodes) (hn : 0 < n)
    (x : Fin (2 * n + 1) → Bool) :
    num (fun i => claSum n nodes i x) 0 n + 2 ^ n * (claCarry n nodes (n - 1) x).toNat =
      num (aw (get x)) 0 n + num (bw (get x)) 0 n + (get x 0).toNat :=
  Adder.cla_correct hc hn x

/-- **Any network of `m` nodes, uniform sizes.** `O((n + m) n²)`. -/
theorem cla_cost_anyNetwork {n : ℕ} (hn : 0 < n) (nodes : List PNode)
    (C : IteCost (2 * n + 1)) :
    simCost C (claGates n nodes) ≤
      (5 * n + 3 * nodes.length) * (C.K * (5 * (6 * n + 5) ^ 2)) :=
  Adder.cla_simCost_le hn C

/-- **Any network, per-node weights.** `K (6n³ + 68n² + 134n + Σ weight)`, where
a node joining `x` upper and `y` lower bits weighs `18x² + 54xy + 30x + 30y + 14`
(`PNode.weight`). -/
theorem cla_cost_weights {n : ℕ} (nodes : List PNode) (C : IteCost (2 * n + 1)) :
    simCost C (claGates n nodes) ≤
      C.K * (6 * n ^ 3 + 68 * n ^ 2 + 134 * n + (nodes.map PNode.weight).sum) :=
  Adder.cla_simCost_le_span nodes C

/-- The serial network is complete for every `n`. -/
theorem serial_complete (n : ℕ) : Complete n (serialPrefix n) := serialPrefix_complete n

/-- Kogge–Stone with `k` levels is complete for every `n ≤ 2ᵏ`. -/
theorem koggeStone_complete {n k : ℕ} (hn : n ≤ 2 ^ k) : Complete n (koggeStone n k) :=
  Adder.koggeStone_complete hn

/-- Brent–Kung is complete for `n = 2ᵏ`. -/
theorem brentKung_complete (k : ℕ) : Complete (2 ^ k) (brentKung k) :=
  Adder.brentKung_complete k

/-- Every Ladner–Fischer network `LF_r` is complete for `n = 2ᵏ`. -/
theorem ladnerFischer_complete (r k : ℕ) : Complete (2 ^ k) (ladnerFischer r k) :=
  Adder.ladnerFischer_complete r k

/-- `LF₀` (Sklansky's network) is complete for `n = 2ᵏ`. -/
theorem sklansky_complete (k : ℕ) : Complete (2 ^ k) (sklansky k 0) :=
  Adder.sklansky_complete k

/-- **Serial, Table I.** `6n³ + O(n²)`. -/
theorem serial_cost (n : ℕ) (C : IteCost (2 * n + 1)) :
    simCost C (claGates n (serialPrefix n)) ≤ C.K * (6 * n ^ 3 + 110 * n ^ 2 + 238 * n) :=
  serialPrefix_simCost_le_span n C

/-- **Brent–Kung, Table I.** `6n³ + O(n² log n)`. -/
theorem brentKung_cost (k : ℕ) (C : IteCost (2 * 2 ^ k + 1)) :
    2 * simCost C (claGates (2 ^ k) (brentKung k)) ≤
      C.K * (12 * (2 ^ k) ^ 3 + 202 * (2 ^ k) ^ 2 + 288 * 2 ^ k + 27 * k * (2 ^ k) ^ 2 +
        60 * k * 2 ^ k) :=
  brentKung_simCost_le_span k C

/-- **`LF₀`, Table I.** `11.5 n³ + O(n²)`. -/
theorem sklansky_cost (k : ℕ) (C : IteCost (2 * 2 ^ k + 1)) :
    2 * simCost C (claGates (2 ^ k) (sklansky k 0)) ≤
      C.K * (23 * (2 ^ k) ^ 3 + 217 * (2 ^ k) ^ 2 + 268 * 2 ^ k + 32 * k * 2 ^ k) :=
  sklansky_simCost_le_span k C

/-- **`LF_r`, Table I.** For `n = 2^(i+r)`: `(6 + 5.5/2^r) n³ + O(n² log n)`. -/
theorem ladnerFischer_cost (r i : ℕ) (C : IteCost (2 * 2 ^ (i + r) + 1)) :
    2 * simCost C (claGates (2 ^ (i + r)) (ladnerFischer r (i + r))) ≤
      C.K * (12 * (2 ^ (i + r)) ^ 3 + 136 * (2 ^ (i + r)) ^ 2 + 268 * 2 ^ (i + r) +
        204 * r * (2 ^ (i + r)) ^ 2 +
        (2 ^ r) ^ 2 * (11 * (2 ^ i) ^ 3 + 81 * (2 ^ i) ^ 2 + 32 * i * 2 ^ i)) :=
  ladnerFischer_simCost_le_span r i C

/-- **Kogge–Stone, Table I.** `(333/21) n³ + O(n²) ≈ 15.9 n³`. -/
theorem koggeStone_cost (k : ℕ) (C : IteCost (2 * 2 ^ k + 1)) :
    21 * simCost C (claGates (2 ^ k) (koggeStone (2 ^ k) k)) ≤
      C.K * (333 * (2 ^ k) ^ 3 + 2352 * (2 ^ k) ^ 2 + 294 * k * 2 ^ k + 1071 * 2 ^ k + 612) :=
  koggeStone_simCost_le_exact k C

/-! ### The circuit without carry-in (`Adder/CLANoCin.lean`) -/

/-- **Correct.** For every complete network, the circuit computes `a + b`. -/
theorem noCin_correct {n : ℕ} {nodes : List PNode} (hc : Complete n nodes) (hn : 0 < n)
    (x : Fin (2 * n + 1) → Bool) :
    num (fun i => ncSum n nodes i x) 0 n + 2 ^ n * (ncCarry n nodes (n - 1) x).toNat =
      num (aw (get x)) 0 n + num (bw (get x)) 0 n :=
  nc_correct hc hn x

/-- **Any network, per-node weights.** The output stage costs `38n² + O(n)`. -/
theorem noCin_cost_weights {n : ℕ} (nodes : List PNode) (C : IteCost (2 * n + 1)) :
    simCost C (ncGates n nodes) ≤
      C.K * (38 * n ^ 2 + 67 * n + (nodes.map PNode.weight).sum) :=
  nc_simCost_le_span C

/-- **Any network of `m` nodes.** `O((n + m) n²)`. -/
theorem noCin_cost_anyNetwork {n : ℕ} (nodes : List PNode) (C : IteCost (2 * n + 1)) :
    simCost C (ncGates n nodes) ≤
      C.K * (38 * n ^ 2 + 67 * n + nodes.length * (72 * n ^ 2 + 60 * n + 14)) :=
  nc_simCost_le_anyNetwork C

/-- **Serial, Table I.** `80n² + 171n`. -/
theorem noCin_serial_cost (n : ℕ) (C : IteCost (2 * n + 1)) :
    simCost C (ncGates n (serialPrefix n)) ≤ C.K * (80 * n ^ 2 + 171 * n) :=
  serialPrefix_nc_simCost_le n C

/-- **Brent–Kung, Table I.** `13.5 n² log₂ n + O(n²)`. -/
theorem noCin_brentKung_cost (k : ℕ) (C : IteCost (2 * 2 ^ k + 1)) :
    2 * simCost C (ncGates (2 ^ k) (brentKung k)) ≤
      C.K * (27 * k * (2 ^ k) ^ 2 + 142 * (2 ^ k) ^ 2 + 60 * k * 2 ^ k + 154 * 2 ^ k) :=
  brentKung_nc_simCost_le k C

/-- **`LF₀`, Table I.** `5.5 n³ + O(n²)`. -/
theorem noCin_sklansky_cost (k : ℕ) (C : IteCost (2 * 2 ^ k + 1)) :
    2 * simCost C (ncGates (2 ^ k) (sklansky k 0)) ≤
      C.K * (11 * (2 ^ k) ^ 3 + 157 * (2 ^ k) ^ 2 + 134 * 2 ^ k + 32 * k * 2 ^ k) :=
  sklansky_nc_simCost_le k C

/-- **`LF_r`, Table I.** `(5.5/2^r) n³ + O(n² log n)`. -/
theorem noCin_ladnerFischer_cost (r i : ℕ) (C : IteCost (2 * 2 ^ (i + r) + 1)) :
    2 * simCost C (ncGates (2 ^ (i + r)) (ladnerFischer r (i + r))) ≤
      C.K * (76 * (2 ^ (i + r)) ^ 2 + 134 * 2 ^ (i + r) + 204 * r * (2 ^ (i + r)) ^ 2 +
        (2 ^ r) ^ 2 * (11 * (2 ^ i) ^ 3 + 81 * (2 ^ i) ^ 2 + 32 * i * 2 ^ i)) :=
  ladnerFischer_nc_simCost_le r i C

/-- **Kogge–Stone, Table I.** `(207/21) n³ + O(n²) ≈ 9.9 n³`. -/
theorem noCin_koggeStone_cost (k : ℕ) (C : IteCost (2 * 2 ^ k + 1)) :
    21 * simCost C (ncGates (2 ^ k) (koggeStone (2 ^ k) k)) ≤
      C.K * (207 * (2 ^ k) ^ 3 + 1722 * (2 ^ k) ^ 2 + 294 * k * 2 ^ k + 612) :=
  koggeStone_nc_simCost_le_exact k C

/-! ### `O(·)` with one constant for all widths (`Adder/Asymptotics.lean`,
`Adder/CLANoCin.lean`) -/

/-- RCA: `O(n²)`. -/
theorem rca_isBigO (C : IteCostFamily) :
    (fun n => (simCost (C.at (2 * n + 1)) (rcaGates n) : ℝ)) =O[atTop]
      fun n => (n : ℝ) ^ 2 :=
  Adder.rca_isBigO C

/-- CoSA: `O(n⁴)` for `n = 2ᵏ`. -/
theorem cosa_isBigO (C : IteCostFamily) :
    (fun k => (simCost (C.at (2 * 2 ^ k + 1)) (cosaGates k) : ℝ)) =O[atTop]
      fun k => ((2 : ℝ) ^ k) ^ 4 :=
  Adder.cosa_isBigO C

/-- Serial prefix: `O(n³)`. -/
theorem serial_isBigO (C : IteCostFamily) :
    (fun n => (simCost (C.at (2 * n + 1)) (claGates n (serialPrefix n)) : ℝ)) =O[atTop]
      fun n => (n : ℝ) ^ 3 :=
  serialPrefix_isBigO C

/-- Brent–Kung: `O(n³)` for `n = 2ᵏ`. -/
theorem brentKung_isBigO (C : IteCostFamily) :
    (fun k => (simCost (C.at (2 * 2 ^ k + 1)) (claGates (2 ^ k) (brentKung k)) : ℝ)) =O[atTop]
      fun k => ((2 : ℝ) ^ k) ^ 3 :=
  Adder.brentKung_isBigO C

/-- `LF₀`: `O(n³)` for `n = 2ᵏ`. -/
theorem sklansky_isBigO (C : IteCostFamily) :
    (fun k => (simCost (C.at (2 * 2 ^ k + 1)) (claGates (2 ^ k) (sklansky k 0)) : ℝ))
      =O[atTop] fun k => ((2 : ℝ) ^ k) ^ 3 :=
  sklansky_isBigO_cube C

/-- `LF_r`: `O(n³)` for `n = 2^(i+r)`. -/
theorem ladnerFischer_isBigO (C : IteCostFamily) (r : ℕ) :
    (fun i => (simCost (C.at (2 * 2 ^ (i + r) + 1))
      (claGates (2 ^ (i + r)) (ladnerFischer r (i + r))) : ℝ)) =O[atTop]
      fun i => ((2 : ℝ) ^ (i + r)) ^ 3 :=
  Adder.ladnerFischer_isBigO C r

/-- Kogge–Stone with `⌈log₂ n⌉` levels: `O(n³)` for every `n`. -/
theorem koggeStone_isBigO (C : IteCostFamily) :
    (fun n => (simCost (C.at (2 * n + 1)) (claGates n (koggeStone n (Nat.clog 2 n))) : ℝ))
      =O[atTop] fun n => (n : ℝ) ^ 3 :=
  koggeStone_isBigO_cube C

/-- Without carry-in, serial: `O(n²)`. -/
theorem noCin_serial_isBigO (C : IteCostFamily) :
    (fun n => (simCost (C.at (2 * n + 1)) (ncGates n (serialPrefix n)) : ℝ)) =O[atTop]
      fun n => (n : ℝ) ^ 2 :=
  serialPrefix_nc_isBigO C

/-- Without carry-in, Brent–Kung: `O(n² log n)` for `n = 2ᵏ`. -/
theorem noCin_brentKung_isBigO (C : IteCostFamily) :
    (fun k => (simCost (C.at (2 * 2 ^ k + 1)) (ncGates (2 ^ k) (brentKung k)) : ℝ)) =O[atTop]
      fun k => ((2 : ℝ) ^ k) ^ 2 * k :=
  brentKung_nc_isBigO C


/-! ## PolyAdd (Drechsler, DDECS 2021)

Each statement of PolyAdd under its Lean name, with the paper's wording and
what differs. -/

namespace PolyAdd

/-- **Theorem 1.1.** *"The sum bit sᵢ of an adder has the BDD size bounded by
3 · i + 7."*

Exact count: `3i + 5` internal nodes, i.e. `3i + 7` with the two terminals.
The bound is therefore tight. -/
theorem theorem1_sum {n i : ℕ} (hi : i < n) : size (sum n i) = 3 * i + 5 :=
  Adder.size_sum hi

/-- **Theorem 1.2.** *"The carry bit cᵢ of an adder has the BDD size bounded
by 3 · i + 6."*

Exact count: `3i + 4` internal nodes, i.e. `3i + 6` with terminals; tight. -/
theorem theorem1_carry {n i : ℕ} (hi : i < n) : size (carry n i) = 3 * i + 4 :=
  Adder.size_carry hi

/-- **Lemma 1.1.** *"Function p_{j,i} has the BDD size bounded by
3 · (j − i + 1) (j > i)."*

Exact count, without terminals as in PolyAdd, and also for `j = i`. -/
theorem lemma1_prop {n i j : ℕ} (hij : i ≤ j) (hj : j < n) :
    size (prop n j i) = 3 * (j - i + 1) :=
  Adder.size_prop hij hj

/-- **Lemma 1.2.** *"Function g_{j,i} has the BDD size bounded by
3 · (j − i) + 2 (j > i)."*

Exact count, without terminals, and also for `j = i`. -/
theorem lemma1_gen {n i j : ℕ} (hij : i ≤ j) (hj : j < n) :
    size (gen n j i) = 3 * (j - i) + 2 :=
  Adder.size_gen hij hj

/-- The equation `cᵢ = g_{i,0} + p_{i,0} · c₋₁` of Section III-C, on words.
(`Adder/Spec.lean`) -/
theorem carry_eq_gen_prop (w : Word) (i : ℕ) :
    carryW .var 0 (i + 1) w =
      (carryW (.const false) 0 (i + 1) w || (propW 0 (i + 1) w && w 0)) :=
  carry_eq_gen_or_prop_and_cin w i

/-- **Remark 2.** *"If for each internal signal the size of the BDD
representation and the number of gates in the circuit is polynomially
bounded in the number of inputs n, the whole circuit can be formally verified
in polynomial time due to the polynomially bounded synthesis operations on
BDDs."*

For a list of gates whose operands all have at most `B` internal nodes,
symbolic simulation costs at most `#gates · K (B+2)³`. If `#gates` and `B`
are polynomial in `n`, so is the cost. (`BDD/CostModel.lean`) -/
theorem remark2 {m : ℕ} (C : IteCost m) (gs : List (Gate m)) {B : ℕ}
    (h : ∀ g ∈ gs, g.SizeLe B) : simCost C gs ≤ gs.length * (C.K * (B + 2) ^ 3) :=
  simCost_le C gs h

/-- **Remark 2, per gate.** Symbolic simulation costs at most `K` times the sum
of the gate weights (the products of the `ite` arguments' node counts). -/
theorem remark2_perGate {m : ℕ} (C : IteCost m) (gs : List (Gate m)) :
    simCost C gs ≤ C.K * (gs.map Gate.weight).sum :=
  simCost_le_weight C gs

/-- **Theorem 2.** *"The BDD for the RCA can be constructed polynomially."*

The ripple-carry adder has `6n` gates (PolyAdd's full adder
`fa₁ = a·b + c·(a+b)`, `fa₀ = c ⊕ (a ⊕ b)`). Every gate has at most one
operand that grows with `n`, so its weight is at most `25 (3n+5)` and the cost
has degree 2. The XOR takes the carry as its first operand:
`x ⊕ y = ite(x, ¬y, y)` counts `y` twice, so with the order `(a ⊕ b) ⊕ c` the
product bound gives degree 3. Remark 2's uniform bound gives degree 4
(`rca_simCost_le_uniform`). (`Adder/RCA.lean`, also `rca_correct`) -/
theorem theorem2 (n : ℕ) (C : IteCost (2 * n + 1)) :
    simCost C (rcaGates n) ≤ 6 * n * (C.K * (25 * (3 * n + 5))) :=
  rca_simCost_le C

/-- **Theorem 3.** *"The BDD for the CoSA can be constructed polynomially."*

The conditional-sum adder has width `n = 2ᵏ` and `2ᵏ (k+7) − 1` gates. Every
internal signal is a sum or carry of a bit range with constant carry-in, which
PolyAdd leaves implicit and which is needed to apply Theorem 1 inside the
recursion (`Results.size_carry_range`). (`Adder/CoSA.lean`, also
`cosa_correct`; without the `log n` factor: `Results.cosa_cost_pow`) -/
theorem theorem3 (k : ℕ) (C : IteCost (2 * 2 ^ k + 1)) :
    simCost C (cosaGates k) ≤ 2 ^ k * (k + 7) * (C.K * (3 * 2 ^ k + 5) ^ 3) :=
  cosa_simCost_le k C

/-- **Theorem 4.** *"The BDD for the CLA can be constructed polynomially."*

For the Sklansky network with `n = 2ᵏ`, which is complete and has `k·2ᵏ⁻¹`
nodes: `O(n³ log n)`. The size bounds hold for every prefix network
(`Results.cla_cost_anyNetwork`); each product `P_u · G_l` inside the prefix
operator has at most `|P_u| + |G_l|` nodes (`Results.size_band_le`), a step
the proof leaves implicit. (`Adder/CLA.lean`, also `sklansky_correct`) -/
theorem theorem4 (k : ℕ) (C : IteCost (2 * 2 ^ k + 1)) :
    simCost C (claGates (2 ^ k) (sklansky k 0)) ≤
      2 ^ k * (3 * k + 5) * (C.K * (5 * (6 * 2 ^ k + 5) ^ 2)) :=
  sklansky_simCost_le k C

end PolyAdd

/-! ## Fast adders (Mahzoon and Drechsler, DAC 2021, late-breaking results)

The paper reports quadratic cost for the RCA, supported by a fitted curve, and
`11.0 n⁴ + O(n³)` for the CoSA (sizes with terminals, constant arguments left out).
Both are covered by `Results.rca_cost_exact` (`61.5 n² + O(n)`) and
`Results.cosa_cost_exact` (`1.29 n⁴ + O(n³)`). Its sub-block sizes need a
constant carry-in: `Results.size_carry_range` and `Results.size_sum_range`.
-/

/-! ## Prefix adders (Mahzoon and Drechsler, ATS 2021)

The circuit has no carry-in. The paper prices a prefix node by the single
product `|G_u| · |P_u| · |G_l|` (its Eq. (21)), which makes every node cubic.
It gives `O(n²)` for the serial network, `0.64 n⁴ + O(n³)` for its
Ladner–Fischer network (`LF₀`) and `1.16 n⁴ + O(n³)` for Kogge–Stone. With the
inner result of the prefix operator computed first, each node is quadratic:

* serial: `Results.noCin_serial_cost` (`80n² + 171n`);
* `LF₀`: `Results.noCin_sklansky_cost` (`5.5 n³ + O(n²)`);
* Kogge–Stone: `Results.noCin_koggeStone_cost` (`9.9 n³ + O(n²)`);
* correctness for every complete network: `Results.noCin_correct`.

Its sizes, `|P[m:n]| = 3(m − n) + 5` and `|G[m:n]| = 3(m − n) + 4` with the two
terminals, are `Results.size_prop` and `Results.size_gen` plus 2.
-/

/-! ## AI-generated arithmetic circuits (Drechsler and Mahzoon, ISDCS 2023)

The paper bounds any prefix network of the circuit without carry-in by `O(n⁴)`,
counting up to `n²` nodes at the worst-case operand size, and states
`|P_u ∧ G_l| = 3a + 3b + 4` (with terminals) for blocks of `a` and `b` bits.

* any network of `m` nodes: `Results.noCin_cost_anyNetwork`, `O((n + m) n²)`,
  which agrees with `O(n⁴)` at `m = n²`;
* the size of the product: `Results.size_band_le`.
-/

end PfvAdders.Results
