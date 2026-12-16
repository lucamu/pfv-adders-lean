module

public import PfvAdders.Adder.Prefix

@[expose] public section

/-!
# Tighter CLA cost from exact operand sizes

`cla_simCost_le` bounds every operand by the worst case `6n + 3`. But the
sizes are known exactly (PolyAdd Lemma 1): `|g_{i,j}| = 3(i-j)+2`, `|p_{i,j}| = 3(i-j+1)`,
`|cᵢ| = 3i+4`. A node that combines an upper block of `x` bits with a lower
block of `y` bits therefore has weight at most

  `18x² + 54xy + 30x + 30y + 14`   (`PNode.weight`),

and the output stage (carries and sums) at most `18i² + 153i + 153` for bit
`i`, `6n³ + O(n²)` in total (`cla_simCost_le_span`). Summed over each
network:

| network | `Σ` node weights | total |
|---|---|---|
| serial | `42n² + 104n` | `6n³ + O(n²)` |
| Brent–Kung | `13.5 k n² + 33n² + O(k n)` | `6n³ + O(n² log n)` |
| Sklansky | `(11n³ + 81n² + 32kn)/2` | `11.5n³ + O(n²)` |
| Ladner–Fischer, `n = 2^{i+r}` | `102 r n² + 4ʳ (11·8ⁱ + …)/2` | `(6 + 5.5/2ʳ) n³ + …` |
| Kogge–Stone, `n = 2ᵏ` | `(69/7) n³ + 44n² + 14kn − 83n + 204/7` (exact) | `(111/7) n³ + O(n²)` |

So every prefix adder costs `O(n³)`, without the `log n` of the uniform
bound, and the leading constants are close to the measured weights (`experiments/`).
`n³` is the floor of the product model for this CLA: the carry gates
`cᵢ = G + P · cin` alone are `6n³`. The sum gate puts the carry first
(`claSum`); with the carry second it would add another `15n³`.
-/

namespace PfvAdders.Adder

open BDD

/-! ## Weight of one node -/

/-- Weight of the three `∘` gates of a node with `x = hi + 1 - mid` upper and
`y = mid - lo` lower bits. -/
def PNode.weight (nd : PNode) : ℕ :=
  18 * (nd.hi + 1 - nd.mid) ^ 2 + 54 * (nd.hi + 1 - nd.mid) * (nd.mid - nd.lo) +
    30 * (nd.hi + 1 - nd.mid) + 30 * (nd.mid - nd.lo) + 14

lemma PNode.weight_le {nd : PNode} {X Y : ℕ} (hx : nd.hi + 1 - nd.mid ≤ X)
    (hy : nd.mid - nd.lo ≤ Y) : nd.weight ≤ 18 * X ^ 2 + 54 * X * Y + 30 * X + 30 * Y + 14 := by
  unfold PNode.weight
  gcongr

variable {n : ℕ}

/-- `|P_u · G_l| ≤ |P_u| + |G_l|` (the uniform form is `size_prop_and_gen_le`). -/
lemma size_prop_and_gen_le_add {lo mid hi : ℕ} (h1 : lo < mid) :
    size (Gate.and (prop n hi mid) (gen n (mid - 1) lo)).eval ≤
      size (gen n (mid - 1) lo) + size (prop n hi mid) := by
  rw [Gate.eval_and]
  have hband : (fun v => prop n hi mid v && gen n (mid - 1) lo v) =
      band (gen n (mid - 1) lo) (prop n hi mid) := band_comm _ _
  rw [hband]
  have hg : ReadsIn (carryW (.const false) lo (mid - 1 + 1 - lo)) 0 (2 * mid + 1) :=
    (readsIn_carryChain (.const false) lo _).mono (Nat.zero_le _) (by omega)
  exact size_band_lift_le hg (readsIn_propW mid (hi + 1 - mid))

lemma step_weight {A : Avail (2 * n + 1)} (hA : Good n A) (nd : PNode) :
    ((step A nd).2.map Gate.weight).sum ≤ nd.weight := by
  obtain ⟨hi, mid, lo⟩ := nd
  unfold step
  split_ifs with hv
  · split
    · rename_i gu pu gl pl hu hl
      obtain ⟨hu1, hu2, hu3⟩ := hA _ _ _ hu
      obtain ⟨hl1, hl2, hl3⟩ := hA _ _ _ hl
      simp only [Prod.mk.injEq] at hu3 hl3
      obtain ⟨rfl, rfl⟩ := hu3
      obtain ⟨rfl, rfl⟩ := hl3
      simp only [PNode.Valid] at hv hu1 hu2 hl1 hl2
      have hgu := size_gen hu1 hu2
      have hpu := size_prop hu1 hu2
      have hgl := size_gen hl1 hl2
      have hpl := size_prop hl1 hl2
      have ht := size_prop_and_gen_le_add (n := n) (hi := hi) hv.1
      simp only [combineGates, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Gate.weight_and, Gate.weight_or, nodes, PNode.weight]
      obtain ⟨a, ha⟩ : ∃ a, hi = mid + a := ⟨hi - mid, by omega⟩
      obtain ⟨c, hc⟩ : ∃ c, mid = lo + c + 1 := ⟨mid - 1 - lo, by omega⟩
      have ex : hi + 1 - mid = a + 1 := by omega
      have ey : mid - lo = c + 1 := by omega
      have e1 : hi - mid = a := by omega
      have e2 : mid - 1 - lo = c := by omega
      rw [ex, ey]
      rw [e1] at hgu hpu
      rw [e2] at hgl hpl
      rw [hgu, hpu, hgl, hpl]
      rw [hgl, hpu] at ht
      set T := size (Gate.and (prop n hi mid) (gen n (mid - 1) lo)).eval
      have hT : T + 2 ≤ 3 * a + 3 * c + 7 := by omega
      nlinarith [Nat.mul_le_mul_left ((3 * a + 2 + 2) * 2) hT]
    · simp
  · simp

lemma run_weight {A : Avail (2 * n + 1)} (hA : Good n A) (nds : List PNode) :
    ((run A nds).2.map Gate.weight).sum ≤ (nds.map PNode.weight).sum := by
  induction nds generalizing A with
  | nil => simp [run]
  | cons nd nds ih =>
    simp only [run, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (step_weight hA nd) (ih (step_good hA nd))

/-- A node adds gates only if it is valid and its upper block ends below `n`. -/
lemma step_ne_nil {A : Avail (2 * n + 1)} (hA : Good n A) {nd : PNode}
    (h : (step A nd).2 ≠ []) : nd.Valid ∧ nd.hi < n := by
  unfold step at h
  split_ifs at h with hv
  · split at h
    · rename_i gu pu gl pl hu hl
      exact ⟨hv, (hA _ _ _ hu).2.1⟩
    · simp at h
  · simp at h

/-- Uniform bound per node: a node's gates weigh at most `72n² + 60n + 14`,
whatever the network. -/
lemma step_weight_le_uniform {A : Avail (2 * n + 1)} (hA : Good n A) (nd : PNode) :
    ((step A nd).2.map Gate.weight).sum ≤ 72 * n ^ 2 + 60 * n + 14 := by
  by_cases h : (step A nd).2 = []
  · simp [h]
  · obtain ⟨hv, hhi⟩ := step_ne_nil hA h
    simp only [PNode.Valid] at hv
    refine (step_weight hA nd).trans ((PNode.weight_le (X := n) (Y := n) (by omega)
      (by omega)).trans (le_of_eq (by ring)))

/-- Any network of `m` nodes: its gates weigh at most `m (72n² + 60n + 14)`. -/
lemma run_weight_le_uniform {A : Avail (2 * n + 1)} (hA : Good n A) (nds : List PNode) :
    ((run A nds).2.map Gate.weight).sum ≤ nds.length * (72 * n ^ 2 + 60 * n + 14) := by
  induction nds generalizing A with
  | nil => simp [run]
  | cons nd nds ih =>
    simp only [run, List.map_append, List.sum_append, List.length_cons]
    have h1 := step_weight_le_uniform hA nd
    have h2 := ih (step_good hA nd)
    nlinarith

/-! ## The rest of the adder -/

/-- A sum over a `flatMap` on `range n`, bounded term by term. -/
lemma sum_flatMap_range_le {α : Type*} (w : α → ℕ) (L : ℕ → List α) (f : ℕ → ℕ) :
    ∀ n, (∀ i < n, ((L i).map w).sum ≤ f i) →
      (((List.range n).flatMap L).map w).sum ≤ ((List.range n).map f).sum := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro h
    simp only [List.range_succ, List.flatMap_append, List.map_append, List.sum_append,
      List.flatMap_singleton, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    exact Nat.add_le_add (ih fun i hi => h i (by omega)) (by simpa using h n (by omega))

/-- `Σ_{i<n} (18i² + 153i + 153) ≤ 6n³ + 68n² + 80n`. -/
lemma sum_out_le (n : ℕ) :
    ((List.range n).map fun i => 18 * i ^ 2 + 153 * i + 153).sum ≤
      6 * n ^ 3 + 68 * n ^ 2 + 80 * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    nlinarith

variable (nodes : List PNode)

lemma claCarry_size_le' {i : ℕ} (hi : i < n) : size (claCarry n nodes i) ≤ 3 * i + 4 := by
  by_cases h : claAvail n nodes i 0 = none
  · rw [claCarry, h]; simp
  · rw [claCarry_eq_of_some h, size_carry hi]

lemma claCarryIn_size_le (i : ℕ) (hi : i < n) : size (claCarryIn n nodes i) ≤ 3 * i + 1 := by
  cases i with
  | zero => simp [claCarryIn]
  | succ i => exact (claCarry_size_le' nodes (by omega)).trans (by omega)

lemma claCarryGates_weight :
    ((claCarryGates n nodes).map Gate.weight).sum ≤
      ((List.range n).map fun i => 6 * (3 * i + 5) + 2 * (3 * i + 4) * (3 * i + 6)).sum := by
  refine sum_flatMap_range_le _ _ _ n fun i hi => ?_
  split
  · rename_i G P hf
    obtain ⟨-, -, hGP⟩ := claAvail_good _ _ _ hf
    simp only [Prod.mk.injEq] at hGP
    obtain ⟨rfl, rfl⟩ := hGP
    have hP := size_prop (n := n) (Nat.zero_le i) hi
    have hG := size_gen (n := n) (Nat.zero_le i) hi
    have hPc : size (Gate.and (prop n i 0) (cinF n)).eval ≤ size (prop n i 0) + 1 := by
      rw [Gate.eval_and, show (fun v => prop n i 0 v && cinF n v) = band (cinF n) (prop n i 0)
        from band_comm _ _]
      have hc1 : size (cinF n) = 1 := size_cinF
      have := size_band_lift_le (m := 2 * n + 1) (φ := fun w => w 0) (L := 1)
        (fun u v h => h 0 le_rfl (by omega)) (readsIn_propW 0 (i + 1 - 0))
      simp only [prop, cinF] at hc1 ⊢
      omega
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Gate.weight_and,
      Gate.weight_or, BDD.nodes, size_cinF]
    rw [hP, hG] at *
    have hPc' : size (Gate.and (prop n i 0) (cinF n)).eval + 2 ≤ 3 * i + 6 := by omega
    simp only [Nat.sub_zero] at hPc' ⊢
    nlinarith [Nat.mul_le_mul_left ((3 * i + 2 + 2) * 2) hPc']
  · simp

lemma claSumGates_weight :
    ((claSumGates n nodes).map Gate.weight).sum ≤
      ((List.range n).map fun i => 25 * (3 * i + 3)).sum := by
  simp only [claSumGates, List.map_map]
  apply List.sum_le_sum
  intro i hi
  rw [List.mem_range] at hi
  simp only [Function.comp, Gate.weight_xor, BDD.nodes, size_xor_ab hi]
  have := claCarryIn_size_le nodes i hi
  have h : size (claCarryIn n nodes i) + 2 ≤ 3 * i + 3 := by omega
  nlinarith [h]

/-- **Span-aware cost of the CLA**, for any prefix network:
`K (6n³ + 68n² + 134n + Σ_nodes weight)`. -/
theorem cla_simCost_le_span (C : IteCost (2 * n + 1)) :
    simCost C (claGates n nodes) ≤
      C.K * (6 * n ^ 3 + 68 * n ^ 2 + 134 * n + (nodes.map PNode.weight).sum) := by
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
  have hnet := run_weight (leafAvail_good (n := n)) nodes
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

/-! ## Network sums -/

/-- `Σ_{t<r} f t ≤ r · B` for a pointwise bound. -/
lemma sum_map_le_mul {α : Type*} (L : List α) (w : α → ℕ) (B : ℕ) (h : ∀ x ∈ L, w x ≤ B) :
    (L.map w).sum ≤ L.length * B := by
  simpa using List.sum_le_length_nsmul (L.map w) B (by simpa using h)

/-- Serial prefix: node `i` has `x = 1`, `y = i + 1`. -/
theorem serialPrefix_weight (n : ℕ) :
    ((serialPrefix n).map PNode.weight).sum ≤ 42 * n ^ 2 + 104 * n := by
  have key : ∀ r, ((List.range r).map fun i => PNode.weight ⟨i + 1, i + 1, 0⟩).sum =
      42 * r ^ 2 + 104 * r := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, PNode.weight,
        show r + 1 + 1 - (r + 1) = 1 by omega, Nat.sub_zero]
      ring
  simp only [serialPrefix, List.map_map]
  have := key (n - 1)
  simp only [Function.comp_def] at this ⊢
  rw [this]
  have : n - 1 ≤ n := Nat.sub_le _ _
  nlinarith

/-- Kogge–Stone: level `l` has fewer than `n` nodes, each with `x = 2ˡ` and
`y ≤ 2ˡ`. -/
theorem koggeStone_weight (n k : ℕ) :
    ((koggeStone n k).map PNode.weight).sum ≤ n * (24 * 4 ^ k + 60 * 2 ^ k + 14 * k) := by
  induction k with
  | zero => simp [koggeStone]
  | succ k ih =>
    simp only [koggeStone, List.map_append, List.sum_append]
    have hlev : ((ksLevel n k).map PNode.weight).sum ≤ n * (72 * 4 ^ k + 60 * 2 ^ k + 14) := by
      refine (sum_map_le_mul _ _ (72 * 4 ^ k + 60 * 2 ^ k + 14) ?_).trans ?_
      · intro nd hnd
        simp only [ksLevel, List.mem_map, List.mem_range] at hnd
        obtain ⟨t, -, rfl⟩ := hnd
        refine (PNode.weight_le (X := 2 ^ k) (Y := 2 ^ k)
          (by simp only; generalize 2 ^ k = a; omega)
          (by simp only; generalize 2 ^ k = a; omega)).trans (le_of_eq ?_)
        rw [show (4 : ℕ) ^ k = (2 ^ k) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
        ring
      · rw [ksLevel_length]
        exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    have h4 : (4 : ℕ) ^ (k + 1) = 4 * 4 ^ k := by rw [pow_succ]; ring
    have h2 : (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
    rw [h4, h2]
    nlinarith

/-- One Sklansky level on blocks of `s` bits: `x = (t+1) s`, `y = 2ʲ s`. -/
lemma sklS_level_weight (j b s : ℕ) (hs : 0 < s) :
    (((List.range (2 ^ j)).map
      fun t => (⟨b + (2 ^ j + t + 1) * s - 1, b + 2 ^ j * s, b⟩ : PNode)).map PNode.weight).sum ≤
      s ^ 2 * (33 * (2 ^ j) ^ 3 + 81 * (2 ^ j) ^ 2 + 32 * 2 ^ j) := by
  generalize 2 ^ j = a
  -- Exact sum of the unit-stride weights.
  have key : ∀ r, 6 * ((List.range r).map fun t =>
      18 * (t + 1) ^ 2 + 54 * (t + 1) * a + 30 * (t + 1) + 30 * a + 14).sum =
      18 * r * (r + 1) * (2 * r + 1) + 162 * a * r * (r + 1) + 90 * r * (r + 1) +
        180 * a * r + 84 * r := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [List.range_succ, List.map_append, List.sum_append, mul_add, ih]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      ring
  have hk := key a
  rw [List.map_map]
  refine (List.sum_le_sum (l := List.range a) (g := fun t => s ^ 2 *
      (18 * (t + 1) ^ 2 + 54 * (t + 1) * a + 30 * (t + 1) + 30 * a + 14)) ?_).trans ?_
  · intro t _
    simp only [Function.comp]
    have e : (a + t + 1) * s = a * s + (t + 1) * s := by ring
    have hpos : 0 < (t + 1) * s := Nat.mul_pos (by omega) hs
    refine (PNode.weight_le (X := (t + 1) * s) (Y := a * s) (by simp only; omega)
      (by simp only; omega)).trans ?_
    have hs1 : 1 ≤ s := hs
    have hss : s ≤ s ^ 2 := by nlinarith
    have h1 : 1 ≤ s ^ 2 := by nlinarith
    nlinarith [Nat.mul_le_mul_left (30 * (t + 1) + 30 * a) hss]
  · rw [List.sum_map_mul_left]
    apply Nat.mul_le_mul_left
    nlinarith

/-- Strided Sklansky: `2 Σ ≤ s² (11a³ + 81a² + 32ja)` with `a = 2ʲ`. -/
theorem sklS_weight (j b s : ℕ) (hs : 0 < s) :
    2 * ((sklS j b s).map PNode.weight).sum ≤
      s ^ 2 * (11 * (2 ^ j) ^ 3 + 81 * (2 ^ j) ^ 2 + 32 * j * 2 ^ j) := by
  induction j generalizing b with
  | zero => simp [sklS]
  | succ j ih =>
    simp only [sklS, List.map_append, List.sum_append]
    have h1 := ih b
    have h2 := ih (b + 2 ^ j * s)
    have h3 := sklS_level_weight j b s hs
    rw [show (2 : ℕ) ^ (j + 1) = 2 * 2 ^ j by rw [pow_succ]; ring]
    nlinarith

/-- One Brent–Kung level: `up + down ≤ 102 (2ʲ⁺¹ s)²`. -/
lemma bkLevel_weight (j b s : ℕ) (hs : 0 < s) :
    ((bkUp j b s).map PNode.weight).sum + ((bkDown j b s).map PNode.weight).sum ≤
      102 * (2 ^ (j + 1) * s) ^ 2 := by
  set c := 2 ^ j with hc
  have hc1 : 1 ≤ c := Nat.one_le_two_pow
  have hs1 : 1 ≤ s := hs
  have hN : 2 ^ (j + 1) * s = 2 * c * s := by rw [pow_succ]; ring
  have hup : ((bkUp j b s).map PNode.weight).sum ≤ c * (72 * s ^ 2 + 60 * s + 14) := by
    refine (sum_map_le_mul _ _ (72 * s ^ 2 + 60 * s + 14) ?_).trans (by simp [bkUp, c])
    intro nd hnd
    simp only [bkUp, List.mem_map, List.mem_range] at hnd
    obtain ⟨u, -, rfl⟩ := hnd
    have e1 : (2 * u + 2) * s = 2 * u * s + 2 * s := by ring
    have e2 : (2 * u + 1) * s = 2 * u * s + s := by ring
    refine (PNode.weight_le (X := s) (Y := s) (by simp only; omega) (by simp only; omega)).trans
      (le_of_eq (by ring))
  have hdown : ((bkDown j b s).map PNode.weight).sum ≤
      c * (18 * s ^ 2 + 54 * s * (2 * c * s) + 30 * s + 30 * (2 * c * s) + 14) := by
    refine (sum_map_le_mul _ _ _ ?_).trans (Nat.mul_le_mul_right _ (by simp [bkDown, c]))
    intro nd hnd
    simp only [bkDown, List.mem_map, List.mem_range] at hnd
    obtain ⟨v, hv, rfl⟩ := hnd
    have e1 : (2 * v + 3) * s = (2 * v + 2) * s + s := by ring
    have hy : (2 * v + 2) * s ≤ 2 * c * s := Nat.mul_le_mul_right _ (by omega)
    exact PNode.weight_le (by simp only; omega) (by simp only; omega)
  rw [hN]
  have hcc : c ≤ c ^ 2 := by nlinarith
  have hss : s ≤ s ^ 2 := by nlinarith
  have hs2 : 1 ≤ s ^ 2 := by nlinarith
  have a1 : c * s ^ 2 ≤ c ^ 2 * s ^ 2 := Nat.mul_le_mul_right _ hcc
  have a2 : c * s ≤ c ^ 2 * s ^ 2 := Nat.mul_le_mul hcc hss
  have a3 : c ≤ c ^ 2 * s ^ 2 := by nlinarith
  have a4 : c ^ 2 * s ≤ c ^ 2 * s ^ 2 := Nat.mul_le_mul_left _ hss
  nlinarith

/-- `Σ_{v<m} (A + B (2v+2)) = m A + B m (m+1)`. -/
lemma sum_range_affine (A B m : ℕ) :
    ((List.range m).map fun v => A + B * (2 * v + 2)).sum = m * A + B * (m * (m + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    ring

/-- One Brent–Kung level with the down-sweep summed exactly (its `v`-th node
has a lower block of `(2v+2) s` bits, not `2ʲ⁺¹ s`):
`2 (up + down) ≤ 108c²s² + 60c²s + 72cs² + 120cs + 56c`, `c = 2ʲ`. -/
lemma bkLevel_weight_tight (j b s : ℕ) (hs : 0 < s) :
    2 * (((bkUp j b s).map PNode.weight).sum + ((bkDown j b s).map PNode.weight).sum) ≤
      108 * (2 ^ j) ^ 2 * s ^ 2 + 60 * (2 ^ j) ^ 2 * s + 72 * 2 ^ j * s ^ 2 +
        120 * 2 ^ j * s + 56 * 2 ^ j := by
  have hup : ((bkUp j b s).map PNode.weight).sum ≤ 2 ^ j * (72 * s ^ 2 + 60 * s + 14) := by
    refine (sum_map_le_mul _ _ (72 * s ^ 2 + 60 * s + 14) ?_).trans (by simp [bkUp])
    intro nd hnd
    simp only [bkUp, List.mem_map, List.mem_range] at hnd
    obtain ⟨u, -, rfl⟩ := hnd
    have e1 : (2 * u + 2) * s = 2 * u * s + 2 * s := by ring
    have e2 : (2 * u + 1) * s = 2 * u * s + s := by ring
    refine (PNode.weight_le (X := s) (Y := s) (by simp only; omega) (by simp only; omega)).trans
      (le_of_eq (by ring))
  have hdown : ((bkDown j b s).map PNode.weight).sum ≤
      ((List.range (2 ^ j - 1)).map fun v =>
        (18 * s ^ 2 + 30 * s + 14) + (54 * s ^ 2 + 30 * s) * (2 * v + 2)).sum := by
    simp only [bkDown, List.map_map]
    apply List.sum_le_sum
    intro v _
    have e1 : (2 * v + 3) * s = (2 * v + 2) * s + s := by ring
    refine (PNode.weight_le (X := s) (Y := (2 * v + 2) * s) (by simp only; omega)
      (by simp only; omega)).trans (le_of_eq (by ring))
  rw [sum_range_affine] at hdown
  obtain ⟨m, hm⟩ : ∃ m, 2 ^ j = m + 1 :=
    ⟨2 ^ j - 1, by have := Nat.one_le_two_pow (n := j); omega⟩
  rw [hm] at hup ⊢
  rw [hm, show m + 1 - 1 = m by omega] at hdown
  nlinarith

/-- Brent–Kung on `2ʲ` blocks of `s` bits, `N = 2ʲ s`:
`2 Σ + 36 N s ≤ 27 j N² + 30 N 2ʲ + 36 N² + 60 j N + 56·2ʲ`. For `s = 1`,
`n = 2ᵏ`: `Σ ≤ 13.5 k n² + 33 n² + O(k n)`. -/
theorem bk_weight (j b s : ℕ) (hs : 0 < s) :
    2 * ((bk j b s).map PNode.weight).sum + 36 * (2 ^ j * s) * s ≤
      27 * j * (2 ^ j * s) ^ 2 + 30 * (2 ^ j * s) * 2 ^ j + 36 * (2 ^ j * s) ^ 2 +
        60 * j * (2 ^ j * s) + 56 * 2 ^ j := by
  induction j generalizing s with
  | zero => simp only [bk]; simp; nlinarith
  | succ j ih =>
    simp only [bk, List.map_append, List.sum_append]
    have h1 := ih (2 * s) (by omega)
    have h2 := bkLevel_weight_tight j b s hs
    rw [show 2 ^ j * (2 * s) = 2 ^ (j + 1) * s by rw [pow_succ]; ring] at h1
    rw [show (2 : ℕ) ^ (j + 1) = 2 * 2 ^ j by ring] at h1 ⊢
    nlinarith

/-- Ladner–Fischer with `r` Brent–Kung levels around a Sklansky core on
`2ⁱ` blocks: `2 Σ ≤ 204 r (2^{i+r} s)² + (2ʳ s)² (11a³ + 81a² + 32ia)`,
`a = 2ⁱ`. -/
theorem lf_weight (r i b s : ℕ) (hs : 0 < s) :
    2 * ((lf r (i + r) b s).map PNode.weight).sum ≤
      204 * r * (2 ^ (i + r) * s) ^ 2 +
        (2 ^ r * s) ^ 2 * (11 * (2 ^ i) ^ 3 + 81 * (2 ^ i) ^ 2 + 32 * i * 2 ^ i) := by
  induction r generalizing s with
  | zero => simpa [lf] using sklS_weight i b s hs
  | succ r ih =>
    change 2 * ((bkUp (i + r) b s ++ lf r (i + r) b (2 * s) ++ bkDown (i + r) b s).map
      PNode.weight).sum ≤ _
    simp only [List.map_append, List.sum_append]
    have h1 := ih (2 * s) (by omega)
    have h2 := bkLevel_weight (i + r) b s hs
    rw [show 2 ^ (i + r) * (2 * s) = 2 ^ (i + (r + 1)) * s by rw [← add_assoc, pow_succ]; ring,
      show 2 ^ r * (2 * s) = 2 ^ (r + 1) * s by rw [pow_succ]; ring] at h1
    rw [show i + r + 1 = i + (r + 1) by ring] at h2
    nlinarith

/-! ## Closed forms per adder -/

/-- **Serial prefix**: `K (6n³ + 110n² + 238n)`. -/
theorem serialPrefix_simCost_le_span (n : ℕ) (C : IteCost (2 * n + 1)) :
    simCost C (claGates n (serialPrefix n)) ≤ C.K * (6 * n ^ 3 + 110 * n ^ 2 + 238 * n) :=
  (cla_simCost_le_span _ C).trans (Nat.mul_le_mul_left _ (by
    have := serialPrefix_weight n; omega))

/-- **Kogge–Stone** with `k` levels: `K (6n³ + 68n² + 134n + n (24·4ᵏ + 60·2ᵏ + 14k))`;
for `n = 2ᵏ` this is `30n³ + O(n²)` (`(111/7) n³` when summed exactly). -/
theorem koggeStone_simCost_le_span (n k : ℕ) (C : IteCost (2 * n + 1)) :
    simCost C (claGates n (koggeStone n k)) ≤
      C.K * (6 * n ^ 3 + 68 * n ^ 2 + 134 * n + n * (24 * 4 ^ k + 60 * 2 ^ k + 14 * k)) :=
  (cla_simCost_le_span _ C).trans (Nat.mul_le_mul_left _ (by
    have := koggeStone_weight n k; omega))

/-! ### Kogge–Stone summed exactly -/

/-- `2 Σ_{t<m} (A + B (t+1)) = 2mA + B m (m+1)`. -/
lemma sum_range_lin (A B m : ℕ) :
    2 * ((List.range m).map fun t => A + B * (t + 1)).sum = 2 * m * A + B * (m * (m + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, mul_add, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    ring

/-- One Kogge–Stone level summed exactly (`d = 2ˡ`, `2d ≤ n`): node `t` has
`x = d` and `y = min (t+1) d`. -/
lemma ksLevel_weight_exact (n l : ℕ) (h : 2 * 2 ^ l ≤ n) :
    ((ksLevel n l).map PNode.weight).sum + 99 * (2 ^ l) ^ 3 + 48 * (2 ^ l) ^ 2 =
      72 * n * (2 ^ l) ^ 2 + 60 * n * 2 ^ l + 14 * n + 2 ^ l := by
  obtain ⟨r, hr⟩ : ∃ r, n = 2 * 2 ^ l + r := ⟨n - 2 * 2 ^ l, by omega⟩
  have hm : n - 2 ^ l = 2 ^ l + r := by omega
  simp only [ksLevel, hm, List.range_add, List.map_append, List.map_map, List.sum_append]
  generalize hd : 2 ^ l = d at *
  have h1 : ((List.range d).map (PNode.weight ∘ fun t => (⟨d + t, t + 1, t + 1 - d⟩ : PNode))) =
      (List.range d).map fun t => (18 * d ^ 2 + 30 * d + 14) + (54 * d + 30) * (t + 1) := by
    apply List.map_congr_left
    intro t ht
    rw [List.mem_range] at ht
    simp only [Function.comp, PNode.weight]
    rw [show d + t + 1 - (t + 1) = d by omega, show t + 1 - (t + 1 - d) = t + 1 by omega]
    ring
  have h2 : ((List.range r).map (PNode.weight ∘ (fun t => (⟨d + t, t + 1, t + 1 - d⟩ : PNode)) ∘
      (d + ·))) = (List.range r).map fun _ => 72 * d ^ 2 + 60 * d + 14 := by
    apply List.map_congr_left
    intro u _
    simp only [Function.comp, PNode.weight]
    rw [show d + (d + u) + 1 - (d + u + 1) = d by omega,
      show d + u + 1 - (d + u + 1 - d) = d by omega]
    ring
  rw [h1, h2]
  have hs := sum_range_lin (18 * d ^ 2 + 30 * d + 14) (54 * d + 30) d
  simp only [List.map_const', List.sum_replicate, smul_eq_mul, List.length_range]
  subst hr
  nlinarith [hs]

/-- The first `k` Kogge–Stone levels, summed exactly (`2ᵏ ≤ n`). -/
lemma koggeStone_weight_eq (n k : ℕ) (h : 2 ^ k ≤ n) :
    21 * ((koggeStone n k).map PNode.weight).sum + 297 * (2 ^ k) ^ 3 + 336 * (2 ^ k) ^ 2 +
      1764 * n =
      504 * n * (2 ^ k) ^ 2 + 1260 * n * 2 ^ k + 294 * n * k + 21 * 2 ^ k + 612 := by
  induction k with
  | zero => simp [koggeStone]; ring
  | succ k ih =>
    have h2 : (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
    rw [h2] at h ⊢
    have ih := ih (by omega)
    have hl := ksLevel_weight_exact n k h
    simp only [koggeStone, List.map_append, List.sum_append]
    generalize 2 ^ k = d at *
    generalize ((koggeStone n k).map PNode.weight).sum = A at *
    generalize ((ksLevel n k).map PNode.weight).sum = B at *
    nlinarith [ih, hl]

/-- **Kogge–Stone network weight, exact** for `n = 2ᵏ`:
`21 Σ = 207n³ + 924n² + 294kn − 1743n + 612`, i.e. `(69/7) n³ + O(n²)`. -/
theorem koggeStone_weight_exact (k : ℕ) :
    21 * ((koggeStone (2 ^ k) k).map PNode.weight).sum + 1743 * 2 ^ k =
      207 * (2 ^ k) ^ 3 + 924 * (2 ^ k) ^ 2 + 294 * k * 2 ^ k + 612 := by
  have := koggeStone_weight_eq (2 ^ k) k le_rfl
  generalize 2 ^ k = n at *
  nlinarith [this]

/-- **Kogge–Stone**, `n = 2ᵏ`, network summed exactly:
`21 · cost ≤ K (333n³ + 2352n² + 294kn + 1071n + 612)`, i.e. `(111/7) n³ + O(n²)`. -/
theorem koggeStone_simCost_le_exact (k : ℕ) (C : IteCost (2 * 2 ^ k + 1)) :
    21 * simCost C (claGates (2 ^ k) (koggeStone (2 ^ k) k)) ≤
      C.K * (333 * (2 ^ k) ^ 3 + 2352 * (2 ^ k) ^ 2 + 294 * k * 2 ^ k + 1071 * 2 ^ k + 612) := by
  have hs := cla_simCost_le_span (koggeStone (2 ^ k) k) C
  have hw := koggeStone_weight_exact k
  generalize ((koggeStone (2 ^ k) k).map PNode.weight).sum = W at *
  generalize simCost C (claGates (2 ^ k) (koggeStone (2 ^ k) k)) = c at *
  generalize 2 ^ k = n at *
  calc 21 * c ≤ 21 * (C.K * (6 * n ^ 3 + 68 * n ^ 2 + 134 * n + W)) := by omega
    _ = C.K * (126 * n ^ 3 + 1428 * n ^ 2 + 2814 * n + 21 * W) := by ring
    _ ≤ _ := by
      apply Nat.mul_le_mul_left
      nlinarith [hw]

/-- Sklansky, `n = 2ᵏ`: `2 Σ ≤ 11n³ + 81n² + 32kn` (`sklansky` is `sklS` with stride `1`). -/
theorem sklansky_weight (k : ℕ) :
    2 * ((sklansky k 0).map PNode.weight).sum ≤
      11 * (2 ^ k) ^ 3 + 81 * (2 ^ k) ^ 2 + 32 * k * 2 ^ k := by
  have e : ∀ j b, sklansky j b = sklS j b 1 := by
    intro j
    induction j with
    | zero => intro b; rfl
    | succ j ih =>
      intro b
      simp only [sklansky, sklS, ih, mul_one]
      congr 1
      apply List.map_congr_left
      intro t _
      congr 1
      generalize 2 ^ j = a
      omega
  simpa [e] using sklS_weight k 0 1 Nat.one_pos

/-- **Sklansky**, `n = 2ᵏ`: `2·cost ≤ K (23n³ + 217n² + 268n + 32kn)`, so
`11.5n³ + O(n²)`. -/
theorem sklansky_simCost_le_span (k : ℕ) (C : IteCost (2 * 2 ^ k + 1)) :
    2 * simCost C (claGates (2 ^ k) (sklansky k 0)) ≤
      C.K * (23 * (2 ^ k) ^ 3 + 217 * (2 ^ k) ^ 2 + 268 * 2 ^ k + 32 * k * 2 ^ k) := by
  have hc := cla_simCost_le_span (n := 2 ^ k) (sklansky k 0) C
  have hw := sklansky_weight k
  calc 2 * simCost C (claGates (2 ^ k) (sklansky k 0))
      ≤ 2 * (C.K * (6 * (2 ^ k) ^ 3 + 68 * (2 ^ k) ^ 2 + 134 * 2 ^ k +
          ((sklansky k 0).map PNode.weight).sum)) := Nat.mul_le_mul_left _ hc
    _ = C.K * (2 * (6 * (2 ^ k) ^ 3 + 68 * (2 ^ k) ^ 2 + 134 * 2 ^ k) +
          2 * ((sklansky k 0).map PNode.weight).sum) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

/-- Brent–Kung, `n = 2ᵏ`: `2 Σ ≤ 27 k n² + 66 n² + 60 k n + 20 n`. -/
theorem brentKung_weight (k : ℕ) :
    2 * ((brentKung k).map PNode.weight).sum ≤
      27 * k * (2 ^ k) ^ 2 + 66 * (2 ^ k) ^ 2 + 60 * k * 2 ^ k + 20 * 2 ^ k := by
  have := bk_weight k 0 1 Nat.one_pos
  simp only [mul_one] at this
  simp only [brentKung]
  nlinarith

/-- **Brent–Kung**, `n = 2ᵏ`:
`2·cost ≤ K (12n³ + 202n² + 288n + 27 k n² + 60 k n)`. -/
theorem brentKung_simCost_le_span (k : ℕ) (C : IteCost (2 * 2 ^ k + 1)) :
    2 * simCost C (claGates (2 ^ k) (brentKung k)) ≤
      C.K * (12 * (2 ^ k) ^ 3 + 202 * (2 ^ k) ^ 2 + 288 * 2 ^ k + 27 * k * (2 ^ k) ^ 2 +
        60 * k * 2 ^ k) := by
  have hc := cla_simCost_le_span (n := 2 ^ k) (brentKung k) C
  have hw := brentKung_weight k
  calc 2 * simCost C (claGates (2 ^ k) (brentKung k))
      ≤ 2 * (C.K * (6 * (2 ^ k) ^ 3 + 68 * (2 ^ k) ^ 2 + 134 * 2 ^ k +
          ((brentKung k).map PNode.weight).sum)) := Nat.mul_le_mul_left _ hc
    _ = C.K * (2 * (6 * (2 ^ k) ^ 3 + 68 * (2 ^ k) ^ 2 + 134 * 2 ^ k) +
          2 * ((brentKung k).map PNode.weight).sum) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

/-- **Ladner–Fischer** with `r` levels, `n = 2^{i+r}`:
`2·cost ≤ K (12n³ + 136n² + 268n + 204 r n² + 4ʳ (11·8ⁱ + 81·4ⁱ + 32i·2ⁱ))`. -/
theorem ladnerFischer_simCost_le_span (r i : ℕ) (C : IteCost (2 * 2 ^ (i + r) + 1)) :
    2 * simCost C (claGates (2 ^ (i + r)) (ladnerFischer r (i + r))) ≤
      C.K * (12 * (2 ^ (i + r)) ^ 3 + 136 * (2 ^ (i + r)) ^ 2 + 268 * 2 ^ (i + r) +
        204 * r * (2 ^ (i + r)) ^ 2 +
        (2 ^ r) ^ 2 * (11 * (2 ^ i) ^ 3 + 81 * (2 ^ i) ^ 2 + 32 * i * 2 ^ i)) := by
  have hc := cla_simCost_le_span (n := 2 ^ (i + r)) (ladnerFischer r (i + r)) C
  have hw := lf_weight r i 0 1 Nat.one_pos
  simp only [mul_one] at hw
  simp only [ladnerFischer] at hc ⊢
  calc 2 * simCost C (claGates (2 ^ (i + r)) (lf r (i + r) 0 1))
      ≤ 2 * (C.K * (6 * (2 ^ (i + r)) ^ 3 + 68 * (2 ^ (i + r)) ^ 2 + 134 * 2 ^ (i + r) +
          ((lf r (i + r) 0 1).map PNode.weight).sum)) := Nat.mul_le_mul_left _ hc
    _ = C.K * (2 * (6 * (2 ^ (i + r)) ^ 3 + 68 * (2 ^ (i + r)) ^ 2 + 134 * 2 ^ (i + r)) +
          2 * ((lf r (i + r) 0 1).map PNode.weight).sum) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

end PfvAdders.Adder
