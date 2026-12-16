module

public import PfvAdders.Adder.Asymptotics

@[expose] public section

/-!
# The prefix adder without carry-in (Mahzoon and Drechsler, ATS 2021)

Mahzoon and Drechsler (ATS 2021) analyze a prefix adder that differs
from PolyAdd's CLA (`CLA.lean`) in two places:

* there is no carry-in, so the carry out of bit `i` is the network output
  `G_{i,0}` itself, with no `G + P · cin` gates;
* the sum is `sᵢ = c_{i-1} ⊕ pᵢ`, with the large operand first, as in
  `claSum`; an XOR counts its second operand twice (`Gate.weight_xor`).

The cin variable stays in the variable order (position `0`) but is never
read, so this adder computes `a + b` (`nc_correct`).

With the same network, the output stage drops from `6n³` (`cla_simCost_le_span`)
to `38n²` (`nc_simCost_le_span`), and the cost is the network's:

| network | cost |
|---|---|
| any network of `m` nodes | `O((n + m) n²)` |
| serial | `K (80n² + 171n)`, `O(n²)` |
| Brent–Kung, `n = 2ᵏ` | `13.5 k n² + 71n² + O(k n)`, `O(n² log n)` |
| Sklansky (`LF₀`), `n = 2ᵏ` | `5.5 n³ + O(n²)` |
| Ladner–Fischer `LF_r`, `n = 2ᵏ` | `(5.5 / 2ʳ) n³ + O(n² log n)` |
| Kogge–Stone, `n = 2ᵏ` | `(69/7) n³ + O(n²)` |

So for the circuit of the ATS 2021 paper, serial is `O(n²)` as that paper
proves, and every other network improves on its `O(n⁴)`; Brent–Kung even to `O(n² log n)`.
-/

namespace PfvAdders.Adder

open BDD Filter Asymptotics

variable (n : ℕ) (nodes : List PNode)

/-- The carry out of bit `i` without carry-in: `G_{i,0}` (`0` if the network
does not compute `[0, i]`). -/
def ncCarry (i : ℕ) : BoolFun (2 * n + 1) :=
  match claAvail n nodes i 0 with
  | some (G, _) => G
  | none => const _ false

/-- The carry into bit `i`: `0`, then `c_{i-1}`. -/
def ncCarryIn : ℕ → BoolFun (2 * n + 1)
  | 0 => const _ false
  | i + 1 => ncCarry n nodes i

/-- The sum gate `sᵢ = c_{i-1} ⊕ pᵢ`, large operand first. -/
def ncSumGate (i : ℕ) : Gate (2 * n + 1) :=
  Gate.xor (ncCarryIn n nodes i) (Gate.xor (aF n i) (bF n i)).eval

/-- The sum output `sᵢ`. -/
def ncSum (i : ℕ) : BoolFun (2 * n + 1) := (ncSumGate n nodes i).eval

/-- All gates: leaves, network, sums. -/
def ncGates : List (Gate (2 * n + 1)) :=
  leafGates n ++ (run (leafAvail n) nodes).2 ++ (List.range n).map (ncSumGate n nodes)

variable {n nodes}

/-! ## Correctness -/

lemma ncCarry_eq_of_some {i : ℕ} (h : claAvail n nodes i 0 ≠ none) :
    ncCarry n nodes i = gen n i 0 := by
  obtain ⟨f, hf⟩ := Option.ne_none_iff_exists'.1 h
  obtain ⟨-, -, rfl⟩ := claAvail_good _ _ _ hf
  rw [ncCarry, hf]

/-- The carry into bit `i` is the carry out of bits `0 … i-1` with carry-in `0`. -/
lemma ncCarryIn_eq (hc : Complete n nodes) {i : ℕ} (hi : i ≤ n) :
    ncCarryIn n nodes i = lift fun w => carryFrom w false 0 i := by
  cases i with
  | zero => rfl
  | succ i =>
    rw [ncCarryIn, ncCarry_eq_of_some (hc i (by omega))]
    simp only [gen, Nat.sub_zero]
    rfl

lemma ncSum_eq (hc : Complete n nodes) {i : ℕ} (hi : i < n) :
    ncSum n nodes i = lift fun w => sumBit w false 0 i := by
  rw [ncSum, ncSumGate, Gate.eval_xor, ncCarryIn_eq hc hi.le, xor_ab_eq]
  funext x
  simp [lift, propW, propFrom, sumBit, xor3, Bool.xor_comm]

/-- **Correctness**: with a complete network the adder computes `a + b`. -/
theorem nc_correct (hc : Complete n nodes) (hn : 0 < n) (x : Fin (2 * n + 1) → Bool) :
    num (fun i => ncSum n nodes i x) 0 n + 2 ^ n * (ncCarry n nodes (n - 1) x).toNat =
      num (aw (get x)) 0 n + num (bw (get x)) 0 n := by
  have h := carryFrom_sumBit_add (get x) false 0 n
  rw [ncCarry_eq_of_some (hc (n - 1) (by omega))]
  simp only [Bool.toNat_false, add_zero] at h
  rw [← h]
  congr 1
  · simp only [num]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [ncSum_eq hc (by omega)]
    rfl
  · simp only [gen, lift, carryW, CarryIn.val, Nat.sub_zero, Nat.sub_add_cancel hn]

/-! ## Cost -/

lemma ncCarry_size_le {i : ℕ} (hi : i < n) : size (ncCarry n nodes i) ≤ 3 * i + 2 := by
  unfold ncCarry
  split
  · rename_i G P hf
    obtain ⟨-, -, hGP⟩ := claAvail_good _ _ _ hf
    simp only [Prod.mk.injEq] at hGP
    rw [hGP.1, size_gen (Nat.zero_le i) hi]
    omega
  · simp

lemma ncSumGate_weight {i : ℕ} (hi : i < n) :
    (ncSumGate n nodes i).weight ≤ 25 * (3 * i + 2) := by
  have h : size (ncCarryIn n nodes i) + 2 ≤ 3 * i + 2 := by
    cases i with
    | zero => simp [ncCarryIn]
    | succ i =>
      have := ncCarry_size_le (n := n) (nodes := nodes) (i := i) (by omega)
      simp only [ncCarryIn]
      omega
  simp only [ncSumGate, Gate.weight_xor, BDD.nodes, size_xor_ab hi]
  nlinarith [h]

lemma sum_ncSum_le (n : ℕ) :
    ((List.range n).map fun i => 25 * (3 * i + 2)).sum ≤ 38 * n ^ 2 + 13 * n := by
  have key : ∀ n, 2 * ((List.range n).map fun i => 25 * (3 * i + 2)).sum = 75 * n ^ 2 + 25 * n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      nlinarith [ih]
  have := key n
  nlinarith

/-- Cost of the adder without carry-in, with the network's gate weights left
open: `K (38n² + 67n + W)`. The output stage is `O(n²)`. -/
theorem nc_simCost_le_run (C : IteCost (2 * n + 1)) :
    simCost C (ncGates n nodes) ≤
      C.K * (38 * n ^ 2 + 67 * n + ((run (leafAvail n) nodes).2.map Gate.weight).sum) := by
  refine (simCost_le_weight C _).trans (Nat.mul_le_mul_left _ ?_)
  have hleaf : ((leafGates n).map Gate.weight).sum ≤ 54 * n := by
    have hl : (leafGates n).length = 2 * n := by
      simp [leafGates, List.length_flatMap, mul_comm]
    have := sum_weight_le (gs := leafGates n) (W := 27) (by
      intro g hg
      simp only [leafGates, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
        or_false] at hg
      obtain ⟨k, hk, rfl | rfl⟩ := hg <;> simp [BDD.nodes, size_aF hk, size_bF hk])
    omega
  have hs : (((List.range n).map (ncSumGate n nodes)).map Gate.weight).sum ≤
      38 * n ^ 2 + 13 * n := by
    refine le_trans ?_ (sum_ncSum_le n)
    rw [List.map_map]
    apply List.sum_le_sum
    intro i hi
    exact ncSumGate_weight (List.mem_range.1 hi)
  simp only [ncGates, List.map_append, List.sum_append]
  omega

/-- **Cost of the adder without carry-in**, for any prefix network:
`K (38n² + 67n + Σ_nodes weight)`. -/
theorem nc_simCost_le_span (C : IteCost (2 * n + 1)) :
    simCost C (ncGates n nodes) ≤
      C.K * (38 * n ^ 2 + 67 * n + (nodes.map PNode.weight).sum) :=
  (nc_simCost_le_run C).trans (Nat.mul_le_mul_left _ (by
    have := run_weight (leafAvail_good (n := n)) nodes; omega))

/-- **Any prefix network of `m` nodes, without carry-in**:
`K (38n² + 67n + m (72n² + 60n + 14))`, i.e. `O((n + m) n²)`.
Drechsler and Mahzoon (ISDCS 2023) bound the same circuit by `O(n⁴)` for `m ≤ n²`. -/
theorem nc_simCost_le_anyNetwork (C : IteCost (2 * n + 1)) :
    simCost C (ncGates n nodes) ≤
      C.K * (38 * n ^ 2 + 67 * n + nodes.length * (72 * n ^ 2 + 60 * n + 14)) :=
  (nc_simCost_le_run C).trans (Nat.mul_le_mul_left _ (by
    have := run_weight_le_uniform (leafAvail_good (n := n)) nodes; omega))

/-! ## The networks -/

theorem serialPrefix_nc_correct (n : ℕ) (hn : 0 < n) (x : Fin (2 * n + 1) → Bool) :
    num (fun i => ncSum n (serialPrefix n) i x) 0 n +
        2 ^ n * (ncCarry n (serialPrefix n) (n - 1) x).toNat =
      num (aw (get x)) 0 n + num (bw (get x)) 0 n :=
  nc_correct (serialPrefix_complete n) hn x

/-- **Serial prefix without carry-in**: `K (80n² + 171n)`, as in the ATS 2021 paper. -/
theorem serialPrefix_nc_simCost_le (n : ℕ) (C : IteCost (2 * n + 1)) :
    simCost C (ncGates n (serialPrefix n)) ≤ C.K * (80 * n ^ 2 + 171 * n) :=
  (nc_simCost_le_span C).trans (Nat.mul_le_mul_left _ (by
    have := serialPrefix_weight n; omega))

/-- **Brent–Kung without carry-in**, `n = 2ᵏ`:
`2·cost ≤ K (27 k n² + 142n² + 60 k n + 154n)`, i.e. `13.5 k n² + O(n²)`. -/
theorem brentKung_nc_simCost_le (k : ℕ) (C : IteCost (2 * 2 ^ k + 1)) :
    2 * simCost C (ncGates (2 ^ k) (brentKung k)) ≤
      C.K * (27 * k * (2 ^ k) ^ 2 + 142 * (2 ^ k) ^ 2 + 60 * k * 2 ^ k + 154 * 2 ^ k) := by
  have hc := nc_simCost_le_span (n := 2 ^ k) (nodes := brentKung k) C
  have hw := brentKung_weight k
  calc 2 * simCost C (ncGates (2 ^ k) (brentKung k))
      ≤ 2 * (C.K * (38 * (2 ^ k) ^ 2 + 67 * 2 ^ k +
          ((brentKung k).map PNode.weight).sum)) := Nat.mul_le_mul_left _ hc
    _ = C.K * (2 * (38 * (2 ^ k) ^ 2 + 67 * 2 ^ k) +
          2 * ((brentKung k).map PNode.weight).sum) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

/-- **Kogge–Stone without carry-in**, `k` levels:
`K (38n² + 67n + n (24·4ᵏ + 60·2ᵏ + 14k))`. -/
theorem koggeStone_nc_simCost_le (n k : ℕ) (C : IteCost (2 * n + 1)) :
    simCost C (ncGates n (koggeStone n k)) ≤
      C.K * (38 * n ^ 2 + 67 * n + n * (24 * 4 ^ k + 60 * 2 ^ k + 14 * k)) :=
  (nc_simCost_le_span C).trans (Nat.mul_le_mul_left _ (by
    have := koggeStone_weight n k; omega))

/-- **Kogge–Stone without carry-in**, `n = 2ᵏ`, network summed exactly:
`21 · cost ≤ K (207n³ + 1722n² + 294kn + 612)`, i.e. `(69/7) n³ + O(n²)`. -/
theorem koggeStone_nc_simCost_le_exact (k : ℕ) (C : IteCost (2 * 2 ^ k + 1)) :
    21 * simCost C (ncGates (2 ^ k) (koggeStone (2 ^ k) k)) ≤
      C.K * (207 * (2 ^ k) ^ 3 + 1722 * (2 ^ k) ^ 2 + 294 * k * 2 ^ k + 612) := by
  have hs := nc_simCost_le_span (n := 2 ^ k) (nodes := koggeStone (2 ^ k) k) C
  have hw := koggeStone_weight_exact k
  generalize ((koggeStone (2 ^ k) k).map PNode.weight).sum = W at *
  generalize simCost C (ncGates (2 ^ k) (koggeStone (2 ^ k) k)) = c at *
  generalize 2 ^ k = n at *
  calc 21 * c ≤ 21 * (C.K * (38 * n ^ 2 + 67 * n + W)) := by omega
    _ = C.K * (798 * n ^ 2 + 1407 * n + 21 * W) := by ring
    _ ≤ _ := by
      apply Nat.mul_le_mul_left
      nlinarith [hw]

/-- **Sklansky without carry-in**, `n = 2ᵏ`: `2·cost ≤ K (11n³ + 157n² + 134n + 32kn)`. -/
theorem sklansky_nc_simCost_le (k : ℕ) (C : IteCost (2 * 2 ^ k + 1)) :
    2 * simCost C (ncGates (2 ^ k) (sklansky k 0)) ≤
      C.K * (11 * (2 ^ k) ^ 3 + 157 * (2 ^ k) ^ 2 + 134 * 2 ^ k + 32 * k * 2 ^ k) := by
  have hc := nc_simCost_le_span (n := 2 ^ k) (nodes := sklansky k 0) C
  have hw := sklansky_weight k
  calc 2 * simCost C (ncGates (2 ^ k) (sklansky k 0))
      ≤ 2 * (C.K * (38 * (2 ^ k) ^ 2 + 67 * 2 ^ k +
          ((sklansky k 0).map PNode.weight).sum)) := Nat.mul_le_mul_left _ hc
    _ = C.K * (2 * (38 * (2 ^ k) ^ 2 + 67 * 2 ^ k) +
          2 * ((sklansky k 0).map PNode.weight).sum) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

/-- **Ladner–Fischer without carry-in**, `r` levels, `n = 2^{i+r}`:
`2·cost ≤ K (76n² + 134n + 204 r n² + 4ʳ (11·8ⁱ + 81·4ⁱ + 32i·2ⁱ))`, i.e.
`(5.5 / 2ʳ) n³ + O(n² log n)`. -/
theorem ladnerFischer_nc_simCost_le (r i : ℕ) (C : IteCost (2 * 2 ^ (i + r) + 1)) :
    2 * simCost C (ncGates (2 ^ (i + r)) (ladnerFischer r (i + r))) ≤
      C.K * (76 * (2 ^ (i + r)) ^ 2 + 134 * 2 ^ (i + r) + 204 * r * (2 ^ (i + r)) ^ 2 +
        (2 ^ r) ^ 2 * (11 * (2 ^ i) ^ 3 + 81 * (2 ^ i) ^ 2 + 32 * i * 2 ^ i)) := by
  have hc := nc_simCost_le_span (n := 2 ^ (i + r)) (nodes := ladnerFischer r (i + r)) C
  have hw := lf_weight r i 0 1 Nat.one_pos
  simp only [mul_one] at hw
  simp only [ladnerFischer] at hc ⊢
  calc 2 * simCost C (ncGates (2 ^ (i + r)) (lf r (i + r) 0 1))
      ≤ 2 * (C.K * (38 * (2 ^ (i + r)) ^ 2 + 67 * 2 ^ (i + r) +
          ((lf r (i + r) 0 1).map PNode.weight).sum)) := Nat.mul_le_mul_left _ hc
    _ = C.K * (2 * (38 * (2 ^ (i + r)) ^ 2 + 67 * 2 ^ (i + r)) +
          2 * ((lf r (i + r) 0 1).map PNode.weight).sum) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

/-! ## As `O(·)` statements -/

variable (C : IteCostFamily)

/-- **Serial prefix without carry-in: `O(n²)`.** -/
theorem serialPrefix_nc_isBigO :
    (fun n => (simCost (C.at (2 * n + 1)) (ncGates n (serialPrefix n)) : ℝ)) =O[atTop]
      fun n => (n : ℝ) ^ 2 := by
  have := isBigO_of_nat_le
    (f := fun n => simCost (C.at (2 * n + 1)) (ncGates n (serialPrefix n)))
    (g := fun n => n ^ 2) (251 * C.K) 1 fun n hn => by
      have h := serialPrefix_nc_simCost_le n (C.at _)
      simp only [IteCostFamily.at_K] at h
      have h1 : n ≤ n ^ 2 := by nlinarith
      have := Nat.mul_le_mul_left C.K (show 80 * n ^ 2 + 171 * n ≤ 251 * n ^ 2 by omega)
      have e : C.K * (251 * n ^ 2) = 251 * C.K * n ^ 2 := by ring
      omega
  simpa using this

/-- **Brent–Kung without carry-in: `O(n² log n)`** (`n = 2ᵏ`). -/
theorem brentKung_nc_isBigO :
    (fun k => (simCost (C.at (2 * 2 ^ k + 1)) (ncGates (2 ^ k) (brentKung k)) : ℝ)) =O[atTop]
      fun k => ((2 : ℝ) ^ k) ^ 2 * k := by
  have := isBigO_of_nat_le
    (f := fun k => simCost (C.at (2 * 2 ^ k + 1)) (ncGates (2 ^ k) (brentKung k)))
    (g := fun k => (2 ^ k) ^ 2 * k) (192 * C.K) 1 fun k hk => by
      have h := brentKung_nc_simCost_le k (C.at _)
      simp only [IteCostFamily.at_K] at h
      have hn : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      generalize 2 ^ k = n at h hn ⊢
      have h1 : n ≤ n ^ 2 * k := by nlinarith
      have h2 : n ^ 2 ≤ n ^ 2 * k := by nlinarith
      have h3 : k * n ≤ n ^ 2 * k := by nlinarith
      have hb : 27 * k * n ^ 2 + 142 * n ^ 2 + 60 * k * n + 154 * n ≤ 384 * (n ^ 2 * k) := by
        nlinarith
      have := Nat.mul_le_mul_left C.K hb
      have e : C.K * (384 * (n ^ 2 * k)) = 2 * (192 * C.K * (n ^ 2 * k)) := by ring
      omega
  simpa using this

end PfvAdders.Adder
