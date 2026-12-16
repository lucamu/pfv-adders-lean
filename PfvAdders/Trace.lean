import PfvAdders
import PfvAdders.Util.Traced

/-!
# The main proofs, step by step

Run

    lake env lean PfvAdders/Trace.lean

to print each proof below as a sequence of steps, each followed by the goals
it leaves (`⊢` is what is still to be shown, the lines above it are what we
know). `note` lines say what a step does.

Each `example` repeats a statement of `Results.lean` and proves it again from
the same lemmas as the library proof, written out one step per line: first
PolyAdd's Theorems 1–4, then the tighter bounds of the accompanying paper. The
library itself does not import this file, so `lake build` stays quiet.
Writing `traced` in front of the steps of any other proof prints it the same
way.
-/

open PfvAdders PfvAdders.BDD PfvAdders.Adder

/-! ## Theorem 1: BDD sizes of the sum and carry bits -/

/-- **PolyAdd Thm. 1, sum bits.** `|BDD(sᵢ)| = 3i + 5`. -/
example {n i : ℕ} (hi : i < n) : size (sum n i) = 3 * i + 5 := by
  traced
    note "sᵢ is the sum bit over the window of bits 0..i with carry-in cin (sumW)."
    note "size_sumW counts the BDD nodes of such a window level by level."
    have h := size_sumW n .var (l := 0) (t := i) (fun _ => rfl) (by omega)
    note "With cin a variable: cin needs one node and the carry takes both values."
    simp only [CarryIn.cinNodes, CarryIn.vals, Finset.card_univ, Fintype.card_bool] at h
    rw [sum, h]
    ring

/-- **PolyAdd Thm. 1, carry bits.** `|BDD(cᵢ)| = 3i + 4`. -/
example {n i : ℕ} (hi : i < n) : size (carry n i) = 3 * i + 4 := by
  traced
    have h := size_carryW n .var (l := 0) (L := i) (fun _ => rfl) (by omega)
    simp only [CarryIn.cinNodes, CarryIn.vals, Finset.card_univ, Fintype.card_bool] at h
    rw [carry, h]
    ring

/-! ## Theorem 2: the ripple-carry adder costs `O(n²)` -/

/-- Each gate of the full adder for bit `k` has weight (product of the node
counts of its three `ite` arguments) at most `25 (3n+5)`. -/
example {n k : ℕ} (hk : k < n) :
    ∀ g ∈ faGates (aF n k) (bF n k) (lift (carryInW k)), g.weight ≤ 25 * (3 * n + 5) := by
  traced
    note "The incoming carry c_{k-1} has at most 3k+1 nodes (Theorem 1)."
    have hc := size_carryInW_le (n := n) (k := k) hk.le
    note "The intermediate signal (c ∧ (a ∨ b)) has at most 3k+3 nodes."
    have ht := size_faT_le (n := n) hk
    note "The full adder has six gates; look at each one."
    simp only [faGates, List.mem_cons, List.not_mem_nil, or_false]
    rintro g (rfl | rfl | rfl | rfl | rfl | rfl)
    note "Compute each weight: aₖ, bₖ, aₖbₖ, aₖ∨bₖ, aₖ⊕bₖ have 1–3 nodes."
    all_goals simp only [Gate.weight_and, Gate.weight_or, Gate.weight_xor, nodes, size_aF hk,
      size_bF hk, size_or_ab hk, size_and_ab hk, size_xor_ab hk]
    note "At most one operand per gate grows with n, so each bound is linear."
    all_goals omega

/-- **PolyAdd Thm. 2.** Symbolic simulation of the RCA costs at most `6n · K · 25 (3n+5)`. -/
example (n : ℕ) (C : IteCost (2 * n + 1)) :
    simCost C (rcaGates n) ≤ 6 * n * (C.K * (25 * (3 * n + 5))) := by
  traced
    note "Every gate of the RCA is a full-adder gate, so weight ≤ 25(3n+5) (above)."
    have hw := @rcaGates_weightLe n
    note "Cost ≤ number of gates · K · largest weight (simCost_le_of_weight)."
    have hcost := simCost_le_of_weight C (rcaGates n) hw
    note "The RCA has n full adders of 6 gates each."
    rw [rcaGates_length] at hcost
    exact hcost

/-! ## Theorem 3: the conditional-sum adder -/

/-- **PolyAdd Thm. 3.** Symbolic simulation of the CoSA costs at most
`2ᵏ (k+7) · K · (3·2ᵏ + 5)³`. -/
example (k : ℕ) (C : IteCost (2 * 2 ^ k + 1)) :
    simCost C (cosaGates k) ≤ 2 ^ k * (k + 7) * (C.K * (3 * 2 ^ k + 5) ^ 3) := by
  traced
    note "Every signal of the CoSA has at most 3·2ᵏ + 3 nodes (Theorem 1, Lemma 1)."
    have hsize := cosaGates_sizeLe k
    note "Remark 2: cost ≤ number of gates · K · (largest signal + 2)³."
    have hcost := simCost_le C (cosaGates k) hsize
    note "The CoSA has 2ᵏ(k+7) - 1 gates."
    have hlen := cosaGates_length k
    refine hcost.trans (Nat.mul_le_mul_right _ ?_)
    omega

/-! ## Theorem 4: the carry-lookahead adder -/

/-- **PolyAdd Thm. 4, any prefix network.** -/
example {n : ℕ} (hn : 0 < n) (nodes : List PNode) (C : IteCost (2 * n + 1)) :
    simCost C (claGates n nodes) ≤
      (5 * n + 3 * nodes.length) * (C.K * (5 * (6 * n + 5) ^ 2)) := by
  traced
    note "Every gate has at most two operands that grow with n (claGates_kind),"
    note "and every operand has at most 6n+3 nodes (claGates_sizeLe)."
    have hw : ∀ g ∈ claGates n nodes, g.weight ≤ 5 * (6 * n + 5) ^ 2 := fun g hg =>
      Gate.weight_le_sq (claGates_sizeLe hn g hg) (claGates_kind g hg)
    note "Cost ≤ number of gates · K · largest weight."
    have hcost := simCost_le_of_weight C (claGates n nodes) hw
    note "Input stage, network (3 gates per node), and sum stage."
    have hlen := @claGates_length_le n nodes
    exact hcost.trans (Nat.mul_le_mul_right _ hlen)

/-- **PolyAdd Thm. 4, Sklansky network.** `n = 2ᵏ` bits, `O(n³ log n)`. -/
example (k : ℕ) (C : IteCost (2 * 2 ^ k + 1)) :
    simCost C (claGates (2 ^ k) (sklansky k 0)) ≤
      2 ^ k * (3 * k + 5) * (C.K * (5 * (6 * 2 ^ k + 5) ^ 2)) := by
  traced
    have hcla := cla_simCost_le (nodes := sklansky k 0) (Nat.pow_pos (by norm_num : 0 < 2)) C
    note "The Sklansky network has k·2ᵏ/2 nodes (one per prefix per level)."
    have hlen := sklansky_length k 0
    refine hcla.trans (Nat.mul_le_mul_right _ ?_)
    nlinarith [Nat.pow_pos (n := k) (show 0 < 2 by norm_num)]

/-! ## The tighter bounds of the accompanying paper -/

/-- **RCA from exact operand sizes.** `2 · cost ≤ K (123n² + 281n)`, i.e.
`61.5 n² + O(n)`. -/
example (n : ℕ) (C : IteCost (2 * n + 1)) :
    2 * simCost C (rcaGates n) ≤ C.K * (123 * n ^ 2 + 281 * n) := by
  traced
    note "Sum the exact weights of the full adders of bits 0 … r-1, by induction on r."
    have key : ∀ r ≤ n, 2 * (((List.range r).flatMap fun k =>
        faGates (aF n k) (bF n k) (rcaCarryIn n k)).map Gate.weight).sum ≤
          123 * r ^ 2 + 281 * r := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        intro hr
        rw [List.range_succ, List.flatMap_append, List.map_append, List.sum_append,
          List.flatMap_singleton]
        have h1 := ih (by omega)
        note "The full adder of bit r weighs 123r + O(1) (exact sizes of its operands)."
        have h2 := faGates_weight_sum (n := n) (k := r) (by omega)
        nlinarith
    note "Cost ≤ K times the sum of the gate weights."
    have h := simCost_le_weight C (rcaGates n)
    have := key n le_rfl
    calc 2 * simCost C (rcaGates n) ≤ 2 * (C.K * ((rcaGates n).map Gate.weight).sum) := by
          omega
      _ = C.K * (2 * ((rcaGates n).map Gate.weight).sum) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ this

/-- **CoSA without `log n`.** `cost ≤ 1524 · K · 16ᵏ = O(n⁴)`. -/
example (k : ℕ) (C : IteCost (2 * 2 ^ k + 1)) :
    simCost C (cosaGates k) ≤ C.K * (1524 * 16 ^ k) := by
  traced
    note "Cost ≤ K times the sum of the gate weights."
    refine (simCost_le_weight C _).trans (Nat.mul_le_mul_left _ ?_)
    note "The top block's sums and carries have constant carry-in: at most 3·2ᵏ+3 nodes."
    have hs : ∀ c i, i < 2 ^ k → size ((cosaTop k).sum c i) ≤ 3 * 2 ^ k + 3 := fun c i hi => by
      rw [cosaTop, cosaBlock_sum _ _ _ hi, size_sumW_const c (by omega)]; omega
    have hc : ∀ c, size ((cosaTop k).carry c) ≤ 3 * 2 ^ k + 3 := fun c => by
      rw [cosaTop, cosaBlock_carry]
      exact (size_carryW_const_le c (Nat.pow_pos (by norm_num)) (by omega)).trans (by omega)
    have hcin : size (cinF (2 ^ k)) ≤ 3 * 2 ^ k + 3 := by simp
    note "The 2ᵏ + 1 output multiplexers on cin each weigh at most (3·2ᵏ+5)³."
    have hout : ∀ g ∈ (List.range (2 ^ k)).map (fun i =>
          Gate.mux (cinF _) ((cosaTop k).sum false i) ((cosaTop k).sum true i)) ++
        [Gate.mux (cinF _) ((cosaTop k).carry false) ((cosaTop k).carry true)],
        g.weight ≤ (3 * 2 ^ k + 5) ^ 3 := by
      intro g hg
      simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hg
      rcases hg with ⟨i, hi, rfl⟩ | rfl
      · exact Gate.weight_le_cube ⟨hcin, hs false i hi, hs true i hi⟩
      · exact Gate.weight_le_cube ⟨hcin, hc false, hc true⟩
    note "The recursive blocks: level j weighs O(8ʲ) per merge, a geometric series."
    have h1 : ((cosaTop k).gates.map Gate.weight).sum ≤ 500 * 16 ^ k :=
      cosaBlock_weight_le (n := 2 ^ k) k 0 (by omega)
    have h2 := sum_weight_le hout
    simp only [List.length_append, List.length_map, List.length_range,
      List.length_singleton] at h2
    simp only [cosaGates, List.append_assoc, List.map_append, List.sum_append]
    simp only [List.map_append, List.sum_append] at h2
    note "16ᵏ = n⁴; the output stage adds at most 1024 · 16ᵏ."
    have h16 : 16 ^ k = (2 ^ k) ^ 4 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hx : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have key : (2 ^ k + 1) * (3 * 2 ^ k + 5) ^ 3 ≤ 1024 * 16 ^ k := by
      rw [h16]
      calc (2 ^ k + 1) * (3 * 2 ^ k + 5) ^ 3 ≤ (2 * 2 ^ k) * (8 * 2 ^ k) ^ 3 := by
            gcongr <;> omega
        _ = 1024 * (2 ^ k) ^ 4 := by ring
    omega

/-- **CLA, any prefix network, per-node weights.**
`cost ≤ K (6n³ + 68n² + 134n + Σ_nodes weight)`. -/
example {n : ℕ} (nodes : List PNode) (C : IteCost (2 * n + 1)) :
    simCost C (claGates n nodes) ≤
      C.K * (6 * n ^ 3 + 68 * n ^ 2 + 134 * n + (nodes.map PNode.weight).sum) := by
  traced
    note "Cost ≤ K times the sum of the gate weights; split the circuit into its stages."
    refine (simCost_le_weight C _).trans (Nat.mul_le_mul_left _ ?_)
    note "Input stage: gₖ = aₖbₖ and pₖ = aₖ ⊕ bₖ, at most 27 each."
    have hleaf : ((leafGates n).map Gate.weight).sum ≤ 54 * n := by
      have hl : (leafGates n).length = 2 * n := by
        simp [leafGates, List.length_flatMap, mul_comm]
      have := sum_weight_le (gs := leafGates n) (W := 27) (by
        intro g hg
        simp only [leafGates, List.mem_flatMap, List.mem_range, List.mem_cons,
          List.not_mem_nil, or_false] at hg
        obtain ⟨k, hk, rfl | rfl⟩ := hg <;> simp [BDD.nodes, size_aF hk, size_bF hk])
      omega
    note "Network: each node weighs PNode.weight, since its operands are (G, P) of"
    note "intervals (exact sizes) and P_u ∧ G_l has at most |P_u| + |G_l| nodes."
    have hnet := run_weight (leafAvail_good (n := n)) nodes
    note "Output stage: carries cᵢ = G_{i,0} + P_{i,0}·cin and sums sᵢ = cᵢ₋₁ ⊕ pᵢ."
    have hc := claCarryGates_weight (n := n) nodes
    have hs := claSumGates_weight (n := n) nodes
    have hout : ((List.range n).map fun i => 6 * (3 * i + 5) + 2 * (3 * i + 4) * (3 * i + 6)).sum +
        ((List.range n).map fun i => 25 * (3 * i + 3)).sum ≤ 6 * n ^ 3 + 68 * n ^ 2 + 80 * n := by
      rw [← List.sum_map_add]
      refine le_trans (le_of_eq ?_) (sum_out_le n)
      congr 1
      apply List.map_congr_left
      intro i _
      ring
    simp only [claGates, List.map_append, List.sum_append]
    omega

/-- **`LF₀` (Sklansky).** `2 · cost ≤ K (23n³ + O(n²))`, i.e. `11.5 n³`, no `log n`. -/
example (k : ℕ) (C : IteCost (2 * 2 ^ k + 1)) :
    2 * simCost C (claGates (2 ^ k) (sklansky k 0)) ≤
      C.K * (23 * (2 ^ k) ^ 3 + 217 * (2 ^ k) ^ 2 + 268 * 2 ^ k + 32 * k * 2 ^ k) := by
  traced
    note "The bound for any network, instantiated with the Sklansky network."
    have hc := cla_simCost_le_span (n := 2 ^ k) (sklansky k 0) C
    note "Its node weights sum to at most 5.5 n³ + O(n²) (sklansky_weight)."
    have hw := sklansky_weight k
    calc 2 * simCost C (claGates (2 ^ k) (sklansky k 0))
        ≤ 2 * (C.K * (6 * (2 ^ k) ^ 3 + 68 * (2 ^ k) ^ 2 + 134 * 2 ^ k +
            ((sklansky k 0).map PNode.weight).sum)) := Nat.mul_le_mul_left _ hc
      _ = C.K * (2 * (6 * (2 ^ k) ^ 3 + 68 * (2 ^ k) ^ 2 + 134 * 2 ^ k) +
            2 * ((sklansky k 0).map PNode.weight).sum) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

/-- **Without carry-in, any network of `m` nodes.** `O((n + m) n²)`. -/
example {n : ℕ} (nodes : List PNode) (C : IteCost (2 * n + 1)) :
    simCost C (ncGates n nodes) ≤
      C.K * (38 * n ^ 2 + 67 * n + nodes.length * (72 * n ^ 2 + 60 * n + 14)) := by
  traced
    note "Input and output stages cost K (38n² + 67n); the network adds its node weights."
    have hrun := nc_simCost_le_run (nodes := nodes) C
    note "Each node weighs at most 72n² + 60n + 14 (operands of at most linear size)."
    have hw := run_weight_le_uniform (leafAvail_good (n := n)) nodes
    exact hrun.trans (Nat.mul_le_mul_left _ (by omega))
