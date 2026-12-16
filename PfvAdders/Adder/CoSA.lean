module

public import PfvAdders.Adder.Circuit

@[expose] public section

/-!
# The conditional-sum adder (CoSA)

Theorem 3 of PolyAdd. Width `n = 2ᵏ`.

A *block* of `2ʲ` bits starting at bit `l` computes, for both possible
carry-ins `c ∈ {0, 1}`, the sum bits of the block and its carry out.

* A 1-bit block (`j = 0`) uses 4 gates: `a ⊕ b`, `¬(a ⊕ b)`, `a·b`, `a + b`.
* A `2ʲ⁺¹`-bit block consists of two `2ʲ`-bit halves, `L` (low) and `H`
  (high). For each `c`, the low half's outputs are kept. The high half's
  outputs are selected by multiplexers controlled by `L`'s carry out for
  carry-in `c`. That is `2 (2ʲ + 1)` multiplexers.
* At the top, `2ᵏ + 1` multiplexers controlled by `cin` select the final sums
  and the carry out.

The paper's proof only says that all signals have polynomial BDDs. Here we
check the recursion signal by signal. Every signal of a block is the sum or
carry of a bit range with a *constant* carry-in (`cosaBlock_sum`,
`cosaBlock_carry`). Their exact sizes come from `Adder/SizeBounds.lean`.

* `cosa_correct`: the circuit computes `a + b + cin`.
* `cosaGates_length`: `2ᵏ (k + 7) - 1` gates.
* `cosa_simCost_le` (**PolyAdd Thm. 3**): symbolic simulation costs at most
  `2ᵏ (k+7) · K (3·2ᵏ+5)³`.
-/

namespace PfvAdders.Adder

open BDD

/-- The signals of a conditional-sum block, for carry-in `c = false/true`. -/
structure CondBlock (m : ℕ) where
  /-- `sum c t`: the sum bit at offset `t` for carry-in `c`. -/
  sum : Bool → ℕ → BoolFun m
  /-- `carry c`: the carry out for carry-in `c`. -/
  carry : Bool → BoolFun m
  /-- The gates of the block. -/
  gates : List (Gate m)

/-- The multiplexers that select the high half's outputs for carry-in `c`. -/
def muxGates {m : ℕ} (L H : CondBlock m) (w : ℕ) (c : Bool) : List (Gate m) :=
  (List.range w).map (fun t => Gate.mux (L.carry c) (H.sum false t) (H.sum true t)) ++
    [Gate.mux (L.carry c) (H.carry false) (H.carry true)]

/-- The conditional-sum block of `2ʲ` bits starting at bit `l`. -/
def cosaBlock (n : ℕ) : ℕ → ℕ → CondBlock (2 * n + 1)
  | 0, l =>
    { sum := fun c _ =>
        if c then (Gate.not (Gate.xor (aF n l) (bF n l)).eval).eval
        else (Gate.xor (aF n l) (bF n l)).eval
      carry := fun c =>
        if c then (Gate.or (aF n l) (bF n l)).eval else (Gate.and (aF n l) (bF n l)).eval
      gates := [Gate.xor (aF n l) (bF n l), Gate.not (Gate.xor (aF n l) (bF n l)).eval,
        Gate.and (aF n l) (bF n l), Gate.or (aF n l) (bF n l)] }
  | j + 1, l =>
    let L := cosaBlock n j l
    let H := cosaBlock n j (l + 2 ^ j)
    { sum := fun c t =>
        if t < 2 ^ j then L.sum c t
        else (Gate.mux (L.carry c) (H.sum false (t - 2 ^ j)) (H.sum true (t - 2 ^ j))).eval
      carry := fun c => (Gate.mux (L.carry c) (H.carry false) (H.carry true)).eval
      gates := L.gates ++ H.gates ++ muxGates L H (2 ^ j) false ++ muxGates L H (2 ^ j) true }

/-- The `2ᵏ`-bit conditional-sum adder: one block for bits `0 … 2ᵏ-1`. -/
def cosaTop (k : ℕ) : CondBlock (2 * 2 ^ k + 1) := cosaBlock (2 ^ k) k 0

/-- Output sum bit `i`: selected by `cin`. -/
def cosaSum (k i : ℕ) : BoolFun (2 * 2 ^ k + 1) :=
  (Gate.mux (cinF _) ((cosaTop k).sum false i) ((cosaTop k).sum true i)).eval

/-- Output carry: selected by `cin`. -/
def cosaCarry (k : ℕ) : BoolFun (2 * 2 ^ k + 1) :=
  (Gate.mux (cinF _) ((cosaTop k).carry false) ((cosaTop k).carry true)).eval

/-- All gates of the adder. -/
def cosaGates (k : ℕ) : List (Gate (2 * 2 ^ k + 1)) :=
  (cosaTop k).gates ++
    (List.range (2 ^ k)).map (fun i =>
      Gate.mux (cinF _) ((cosaTop k).sum false i) ((cosaTop k).sum true i)) ++
    [Gate.mux (cinF _) ((cosaTop k).carry false) ((cosaTop k).carry true)]

/-! ## Correctness -/

/-- Splitting the carry chain inside a sum bit. -/
lemma sumBit_add (w : Word) (c : Bool) (l a t : ℕ) :
    sumBit w c l (a + t) = sumBit w (carryFrom w c l a) (l + a) t := by
  simp only [sumBit, carryFrom_add, Nat.add_assoc]

variable {n : ℕ}

/-- The carry signals of a block are range carries with constant carry-in. -/
theorem cosaBlock_carry (j l : ℕ) (c : Bool) :
    (cosaBlock n j l).carry c = lift (carryW (.const c) l (2 ^ j)) := by
  induction j generalizing l c with
  | zero =>
    funext x
    simp only [cosaBlock, lift, carryW, carryFrom, CarryIn.val, maj, aF, bF, Gate.eval_and,
      Gate.eval_or, pow_zero]
    cases c <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      cases aw (get x) l <;> cases bw (get x) l <;> rfl
  | succ j ih =>
    simp only [cosaBlock, Gate.eval_mux, ih]
    funext x
    simp only [lift, carryW, CarryIn.val]
    rw [pow_succ, mul_two, carryFrom_add]
    rcases Bool.eq_false_or_eq_true (carryFrom (get x) c l (2 ^ j)) with h | h <;> simp [h]

/-- Every sum signal of a block is a range sum with constant carry-in. -/
theorem cosaBlock_sum (j l : ℕ) (c : Bool) {t : ℕ} (ht : t < 2 ^ j) :
    (cosaBlock n j l).sum c t = lift (sumW (.const c) l t) := by
  induction j generalizing l t c with
  | zero =>
    obtain rfl : t = 0 := by simpa using ht
    funext x
    simp only [cosaBlock, lift, sumW, sumBit, CarryIn.val, xor3, aF, bF, Gate.eval_xor,
      Gate.eval_not, carryFrom_zero, Nat.add_zero]
    cases c <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      cases aw (get x) l <;> cases bw (get x) l <;> rfl
  | succ j ih =>
    simp only [cosaBlock]
    split_ifs with h
    · exact ih l c h
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
      have ht' : t < 2 ^ j := by rw [pow_succ] at ht; omega
      rw [Nat.add_sub_cancel_left, ih _ _ ht', ih _ _ ht', Gate.eval_mux, cosaBlock_carry]
      funext x
      simp only [lift, sumW, carryW, CarryIn.val]
      rw [sumBit_add]
      rcases Bool.eq_false_or_eq_true (carryFrom (get x) c l (2 ^ j)) with h | h <;> simp [h]

/-- The output sum bits are the specification sum bits `sᵢ`. -/
theorem cosaSum_eq (k : ℕ) {i : ℕ} (hi : i < 2 ^ k) : cosaSum k i = sum (2 ^ k) i := by
  rw [cosaSum, cosaTop, cosaBlock_sum _ _ _ hi, cosaBlock_sum _ _ _ hi, Gate.eval_mux]
  funext x
  simp only [cinF, lift, sum, sumW, CarryIn.val]
  rcases Bool.eq_false_or_eq_true (get x 0) with h | h <;> simp [h]

/-- The output carry is `c_{n-1}`. -/
theorem cosaCarry_eq (k : ℕ) : cosaCarry k = lift (carryInW (2 ^ k)) := by
  rw [cosaCarry, cosaTop, cosaBlock_carry, cosaBlock_carry, Gate.eval_mux]
  funext x
  simp only [cinF, lift, carryW, carryInW, CarryIn.val]
  rcases Bool.eq_false_or_eq_true (get x 0) with h | h <;> simp [h]

/-- The conditional-sum adder computes `a + b + cin`. -/
theorem cosa_correct (k : ℕ) (x : Fin (2 * 2 ^ k + 1) → Bool) :
    num (fun i => cosaSum k i x) 0 (2 ^ k) + 2 ^ 2 ^ k * (cosaCarry k x).toNat =
      num (aw (get x)) 0 (2 ^ k) + num (bw (get x)) 0 (2 ^ k) + (get x 0).toNat := by
  rw [← adder_correct (get x) (2 ^ k), cosaCarry_eq]
  congr 1
  simp only [num]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [cosaSum_eq k (by omega)]
  rfl

/-! ## Gate count -/

theorem cosaBlock_gates_length (j l : ℕ) :
    (cosaBlock n j l).gates.length + 2 = 2 ^ j * (j + 6) := by
  induction j generalizing l with
  | zero => rfl
  | succ j ih =>
    have h1 := ih l
    have h2 := ih (l + 2 ^ j)
    simp only [cosaBlock, muxGates, List.length_append, List.length_map, List.length_range,
      List.length_singleton]
    rw [pow_succ]
    nlinarith

/-- The `2ᵏ`-bit conditional-sum adder has `2ᵏ (k + 7) - 1` gates. -/
theorem cosaGates_length (k : ℕ) : (cosaGates k).length + 1 = 2 ^ k * (k + 7) := by
  have := cosaBlock_gates_length (n := 2 ^ k) k 0
  simp only [cosaGates, cosaTop, List.length_append, List.length_map, List.length_range,
    List.length_singleton]
  nlinarith

/-! ## Operand sizes and cost -/

lemma size_sumW_const (c : Bool) {l t : ℕ} (h : l + t < n) :
    size (lift (m := 2 * n + 1) (sumW (.const c) l t)) = 3 * t + 3 := by
  rw [size_sumW n _ (by simp [CarryIn.Valid]) h]
  simp [CarryIn.cinNodes, CarryIn.vals]; ring

lemma size_carryW_const_le (c : Bool) {l L : ℕ} (hL : 0 < L) (h : l + L ≤ n) :
    size (lift (m := 2 * n + 1) (carryW (.const c) l L)) ≤ 3 * L := by
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_lt hL
  rw [zero_add, size_carryW n _ (by simp [CarryIn.Valid]) (by omega)]
  simp [CarryIn.cinNodes, CarryIn.vals]; omega

/-- Every operand of a block's gates has at most `3n + 3` internal nodes. -/
theorem cosaBlock_sizeLe (j l : ℕ) (h : l + 2 ^ j ≤ n) :
    ∀ g ∈ (cosaBlock n j l).gates, g.SizeLe (3 * n + 3) := by
  have h0 : size (const (2 * n + 1) false) ≤ 3 * n + 3 := by simp
  induction j generalizing l with
  | zero =>
    have hl : l < n := by simpa using h
    have ha : size (aF n l) ≤ 3 * n + 3 := by rw [size_aF hl]; omega
    have hb : size (bF n l) ≤ 3 * n + 3 := by rw [size_bF hl]; omega
    have hx : size (Gate.xor (aF n l) (bF n l)).eval ≤ 3 * n + 3 := by rw [size_xor_ab hl]; omega
    simp only [cosaBlock, List.mem_cons, List.not_mem_nil, or_false]
    rintro g (rfl | rfl | rfl | rfl)
    · exact ⟨ha, hb, h0⟩
    · exact ⟨hx, h0, h0⟩
    · exact ⟨ha, hb, h0⟩
    · exact ⟨ha, hb, h0⟩
  | succ j ih =>
    have hj : l + 2 ^ j + 2 ^ j ≤ n := by rw [pow_succ] at h; omega
    have hpos : 0 < 2 ^ j := Nat.pow_pos (by norm_num)
    have hLc : ∀ c, size ((cosaBlock n j l).carry c) ≤ 3 * n + 3 := fun c => by
      rw [cosaBlock_carry]
      exact (size_carryW_const_le c hpos (by omega)).trans (by omega)
    have hHc : ∀ c, size ((cosaBlock n j (l + 2 ^ j)).carry c) ≤ 3 * n + 3 := fun c => by
      rw [cosaBlock_carry]
      exact (size_carryW_const_le c hpos (by omega)).trans (by omega)
    have hHs : ∀ c t, t < 2 ^ j → size ((cosaBlock n j (l + 2 ^ j)).sum c t) ≤ 3 * n + 3 :=
      fun c t ht => by
        rw [cosaBlock_sum _ _ _ ht, size_sumW_const c (by omega)]; omega
    have hmux : ∀ c, ∀ g ∈ muxGates (cosaBlock n j l) (cosaBlock n j (l + 2 ^ j)) (2 ^ j) c,
        g.SizeLe (3 * n + 3) := by
      intro c g hg
      simp only [muxGates, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hg
      rcases hg with ⟨t, ht, rfl⟩ | rfl
      · exact ⟨hLc c, hHs false t ht, hHs true t ht⟩
      · exact ⟨hLc c, hHc false, hHc true⟩
    intro g hg
    simp only [cosaBlock, List.mem_append] at hg
    rcases hg with ((hg | hg) | hg) | hg
    · exact ih l (by omega) g hg
    · exact ih (l + 2 ^ j) (by omega) g hg
    · exact hmux false g hg
    · exact hmux true g hg

theorem cosaGates_sizeLe (k : ℕ) :
    ∀ g ∈ cosaGates k, g.SizeLe (3 * 2 ^ k + 3) := by
  have hs : ∀ c i, i < 2 ^ k → size ((cosaTop k).sum c i) ≤ 3 * 2 ^ k + 3 := fun c i hi => by
    rw [cosaTop, cosaBlock_sum _ _ _ hi, size_sumW_const c (by omega)]; omega
  have hc : ∀ c, size ((cosaTop k).carry c) ≤ 3 * 2 ^ k + 3 := fun c => by
    rw [cosaTop, cosaBlock_carry]
    exact (size_carryW_const_le c (Nat.pow_pos (by norm_num)) (by omega)).trans
      (by omega)
  have hcin : size (cinF (2 ^ k)) ≤ 3 * 2 ^ k + 3 := by simp
  intro g hg
  simp only [cosaGates, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hg
  rcases hg with (hg | ⟨i, hi, rfl⟩) | rfl
  · exact cosaBlock_sizeLe k 0 (by omega) g hg
  · exact ⟨hcin, hs false i hi, hs true i hi⟩
  · exact ⟨hcin, hc false, hc true⟩

/-- **PolyAdd Thm. 3.** Symbolic simulation of the `2ᵏ`-bit conditional-sum adder costs at
most `2ᵏ (k+7) · K (3·2ᵏ+5)³`, i.e. `O(n⁴ log n)` for `n = 2ᵏ`. Degree 4 is
what the product bound gives: the multiplexers have three operands of
linear size. -/
theorem cosa_simCost_le (k : ℕ) (C : IteCost (2 * 2 ^ k + 1)) :
    simCost C (cosaGates k) ≤ 2 ^ k * (k + 7) * (C.K * (3 * 2 ^ k + 5) ^ 3) := by
  have := simCost_le C (cosaGates k) (cosaGates_sizeLe k)
  refine this.trans (Nat.mul_le_mul_right _ ?_)
  have := cosaGates_length k
  omega

/-! ## Without the `log n` factor

The uniform bound charges every gate with the largest operand size. Per
level, the multiplexers merging two blocks of `2ʲ` bits have operands of at
most `3·2ʲ` nodes, so their weights total `O(16ʲ)`. Summed over the
recursion this is a geometric series: a block of `2ʲ` bits has total weight
at most `500·16ʲ`, and the adder costs `O(16ᵏ) = O(n⁴)`. -/

/-- The total weight of a `2ʲ`-bit block is at most `500·16ʲ`. -/
theorem cosaBlock_weight_le (j l : ℕ) (h : l + 2 ^ j ≤ n) :
    ((cosaBlock n j l).gates.map Gate.weight).sum ≤ 500 * 16 ^ j := by
  induction j generalizing l with
  | zero =>
    have hl : l < n := by simpa using h
    have ha : size (aF n l) ≤ 3 := by rw [size_aF hl]; omega
    have hb : size (bF n l) ≤ 3 := by rw [size_bF hl]; omega
    have hx : size (Gate.xor (aF n l) (bF n l)).eval ≤ 3 := (size_xor_ab hl).le
    have h0 : size (const (2 * n + 1) false) ≤ 3 := by simp
    have hs : ∀ g ∈ (cosaBlock n 0 l).gates, g.SizeLe 3 := by
      simp only [cosaBlock, List.mem_cons, List.not_mem_nil, or_false]
      rintro g (rfl | rfl | rfl | rfl)
      · exact ⟨ha, hb, h0⟩
      · exact ⟨hx, h0, h0⟩
      · exact ⟨ha, hb, h0⟩
      · exact ⟨ha, hb, h0⟩
    have hw : ∀ g ∈ (cosaBlock n 0 l).gates, g.weight ≤ (3 + 2) ^ 3 := fun g hg =>
      Gate.weight_le_cube (hs g hg)
    have hlen : (cosaBlock n 0 l).gates.length = 4 := rfl
    have := sum_weight_le hw
    rw [hlen] at this
    simpa using this
  | succ j ih =>
    have hj : l + 2 ^ j + 2 ^ j ≤ n := by rw [pow_succ] at h; omega
    have hpos : 0 < 2 ^ j := Nat.pow_pos (by norm_num)
    have hLc : ∀ c, size ((cosaBlock n j l).carry c) ≤ 3 * 2 ^ j := fun c => by
      rw [cosaBlock_carry]
      exact size_carryW_const_le c hpos (by omega)
    have hHc : ∀ c, size ((cosaBlock n j (l + 2 ^ j)).carry c) ≤ 3 * 2 ^ j := fun c => by
      rw [cosaBlock_carry]
      exact size_carryW_const_le c hpos (by omega)
    have hHs : ∀ c t, t < 2 ^ j → size ((cosaBlock n j (l + 2 ^ j)).sum c t) ≤ 3 * 2 ^ j :=
      fun c t ht => by
        rw [cosaBlock_sum _ _ _ ht, size_sumW_const c (by omega)]; omega
    have hmux : ∀ c, ((muxGates (cosaBlock n j l) (cosaBlock n j (l + 2 ^ j)) (2 ^ j) c).map
        Gate.weight).sum ≤ (2 ^ j + 1) * (3 * 2 ^ j + 2) ^ 3 := by
      intro c
      have : ∀ g ∈ muxGates (cosaBlock n j l) (cosaBlock n j (l + 2 ^ j)) (2 ^ j) c,
          g.weight ≤ (3 * 2 ^ j + 2) ^ 3 := by
        intro g hg
        simp only [muxGates, List.mem_append, List.mem_map, List.mem_range,
          List.mem_singleton] at hg
        rcases hg with ⟨t, ht, rfl⟩ | rfl
        · exact Gate.weight_le_cube ⟨hLc c, hHs false t ht, hHs true t ht⟩
        · exact Gate.weight_le_cube ⟨hLc c, hHc false, hHc true⟩
      refine (sum_weight_le this).trans (le_of_eq ?_)
      simp [muxGates]
    have hL := ih l (by omega)
    have hH := ih (l + 2 ^ j) (by omega)
    simp only [cosaBlock, List.map_append, List.sum_append]
    have hf := hmux false
    have ht := hmux true
    -- `2 (x+1)(3x+2)³ ≤ 500 x⁴` for `x = 2ʲ ≥ 1`, and `16ʲ = x⁴`.
    have h16 : 16 ^ j = (2 ^ j) ^ 4 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hx : 1 ≤ 2 ^ j := hpos
    have key : (2 ^ j + 1) * (3 * 2 ^ j + 2) ^ 3 ≤ 250 * 16 ^ j := by
      rw [h16]
      calc (2 ^ j + 1) * (3 * 2 ^ j + 2) ^ 3 ≤ (2 * 2 ^ j) * (5 * 2 ^ j) ^ 3 := by
            gcongr <;> omega
        _ = 250 * (2 ^ j) ^ 4 := by ring
    rw [pow_succ]
    omega

/-- **Without `log n`.** Symbolic simulation of the `2ᵏ`-bit conditional-sum adder costs
at most `1524 · K · 16ᵏ`, that is `O(n⁴)` with `n = 2ᵏ`: the `log n` factor of
`cosa_simCost_le` is gone. This matches the best published bound. -/
theorem cosa_simCost_le_pow (k : ℕ) (C : IteCost (2 * 2 ^ k + 1)) :
    simCost C (cosaGates k) ≤ C.K * (1524 * 16 ^ k) := by
  refine (simCost_le_weight C _).trans (Nat.mul_le_mul_left _ ?_)
  have hs : ∀ c i, i < 2 ^ k → size ((cosaTop k).sum c i) ≤ 3 * 2 ^ k + 3 := fun c i hi => by
    rw [cosaTop, cosaBlock_sum _ _ _ hi, size_sumW_const c (by omega)]; omega
  have hc : ∀ c, size ((cosaTop k).carry c) ≤ 3 * 2 ^ k + 3 := fun c => by
    rw [cosaTop, cosaBlock_carry]
    exact (size_carryW_const_le c (Nat.pow_pos (by norm_num)) (by omega)).trans (by omega)
  have hcin : size (cinF (2 ^ k)) ≤ 3 * 2 ^ k + 3 := by simp
  have hout : ∀ g ∈ (List.range (2 ^ k)).map (fun i =>
        Gate.mux (cinF _) ((cosaTop k).sum false i) ((cosaTop k).sum true i)) ++
      [Gate.mux (cinF _) ((cosaTop k).carry false) ((cosaTop k).carry true)],
      g.weight ≤ (3 * 2 ^ k + 5) ^ 3 := by
    intro g hg
    simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hg
    rcases hg with ⟨i, hi, rfl⟩ | rfl
    · exact Gate.weight_le_cube ⟨hcin, hs false i hi, hs true i hi⟩
    · exact Gate.weight_le_cube ⟨hcin, hc false, hc true⟩
  have h1 : ((cosaTop k).gates.map Gate.weight).sum ≤ 500 * 16 ^ k :=
    cosaBlock_weight_le (n := 2 ^ k) k 0 (by omega)
  have h2 := sum_weight_le hout
  simp only [List.length_append, List.length_map, List.length_range,
    List.length_singleton] at h2
  simp only [cosaGates, List.append_assoc, List.map_append, List.sum_append]
  simp only [List.map_append, List.sum_append] at h2
  have h16 : 16 ^ k = (2 ^ k) ^ 4 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hx : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have key : (2 ^ k + 1) * (3 * 2 ^ k + 5) ^ 3 ≤ 1024 * 16 ^ k := by
    rw [h16]
    calc (2 ^ k + 1) * (3 * 2 ^ k + 5) ^ 3 ≤ (2 * 2 ^ k) * (8 * 2 ^ k) ^ 3 := by
          gcongr <;> omega
      _ = 1024 * (2 ^ k) ^ 4 := by ring
  omega

/-! ## Exact operand sizes

The multiplexers merging two `x`-bit halves (`x = 2ʲ`) have operands of
exactly `3t + 3` (sums) and at most `3x` (carries) internal nodes, so for
both carry-ins together they weigh at most `M(x) = 18x⁴ + 129x³ + 219x² + 118x + 16`
(`muxGates_weight_exact`). The recursion `B(2x) = 2 B(x) + M(x)` then gives
`7 B ≤ 9x⁴ + 151x³ + 767x² + 469 j x` for a `2ʲ`-bit block, and the adder
costs `(9/7) n⁴ + O(n³)` (`cosa_simCost_le_exact`), against `1524 n⁴` in
`cosa_simCost_le_pow`. -/

lemma sum_range_sq (x : ℕ) :
    2 * ((List.range x).map fun t => (3 * t + 5) ^ 2).sum = 6 * x ^ 3 + 21 * x ^ 2 + 23 * x := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    nlinarith [ih]

/-- The multiplexers merging two `2ʲ`-bit halves, for one carry-in. -/
lemma muxGates_weight_exact (j l : ℕ) (h : l + 2 ^ (j + 1) ≤ n) (c : Bool) :
    2 * ((muxGates (cosaBlock n j l) (cosaBlock n j (l + 2 ^ j)) (2 ^ j) c).map
        Gate.weight).sum ≤
      18 * (2 ^ j) ^ 4 + 129 * (2 ^ j) ^ 3 + 219 * (2 ^ j) ^ 2 + 118 * 2 ^ j + 16 := by
  have hj : l + 2 ^ j + 2 ^ j ≤ n := by rw [pow_succ] at h; omega
  have hpos : 0 < 2 ^ j := Nat.pow_pos (by norm_num)
  have hLc : nodes ((cosaBlock n j l).carry c) ≤ 3 * 2 ^ j + 2 := by
    unfold nodes
    rw [cosaBlock_carry]
    have := size_carryW_const_le (n := n) c hpos (l := l) (by omega)
    omega
  have hHc : ∀ c', nodes ((cosaBlock n j (l + 2 ^ j)).carry c') ≤ 3 * 2 ^ j + 2 := fun c' => by
    unfold nodes
    rw [cosaBlock_carry]
    have := size_carryW_const_le (n := n) c' hpos (l := l + 2 ^ j) (by omega)
    omega
  have hHs : ∀ c' t, t < 2 ^ j → nodes ((cosaBlock n j (l + 2 ^ j)).sum c' t) = 3 * t + 5 :=
    fun c' t ht => by
      unfold nodes
      rw [cosaBlock_sum _ _ _ ht, size_sumW_const c' (by omega)]
  have hs : ((List.range (2 ^ j)).map fun t => (Gate.mux ((cosaBlock n j l).carry c)
        ((cosaBlock n j (l + 2 ^ j)).sum false t)
        ((cosaBlock n j (l + 2 ^ j)).sum true t)).weight).sum ≤
      ((List.range (2 ^ j)).map fun t => (3 * 2 ^ j + 2) * (3 * t + 5) ^ 2).sum := by
    apply List.sum_le_sum
    intro t ht
    rw [List.mem_range] at ht
    rw [Gate.weight_mux, hHs _ _ ht, hHs _ _ ht]
    calc nodes ((cosaBlock n j l).carry c) * (3 * t + 5) * (3 * t + 5)
        = nodes ((cosaBlock n j l).carry c) * (3 * t + 5) ^ 2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hLc
  rw [List.sum_map_mul_left] at hs
  have hc : (Gate.mux ((cosaBlock n j l).carry c) ((cosaBlock n j (l + 2 ^ j)).carry false)
      ((cosaBlock n j (l + 2 ^ j)).carry true)).weight ≤ (3 * 2 ^ j + 2) ^ 3 := by
    rw [Gate.weight_mux]
    calc _ ≤ (3 * 2 ^ j + 2) * (3 * 2 ^ j + 2) * (3 * 2 ^ j + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul hLc (hHc true)) (hHc false)
      _ = _ := by ring
  have hsq := sum_range_sq (2 ^ j)
  simp only [muxGates, List.map_append, List.map_map, List.sum_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, add_zero, Function.comp_def]
  generalize ((List.range (2 ^ j)).map fun t => (3 * t + 5) ^ 2).sum = S at hs hsq
  generalize 2 ^ j = x at *
  nlinarith

/-- A `2ʲ`-bit block weighs at most `(9x⁴ + 151x³ + 767x² + 469 j x) / 7`, `x = 2ʲ`. -/
theorem cosaBlock_weight_exact (j l : ℕ) (h : l + 2 ^ j ≤ n) :
    7 * ((cosaBlock n j l).gates.map Gate.weight).sum ≤
      9 * (2 ^ j) ^ 4 + 151 * (2 ^ j) ^ 3 + 767 * (2 ^ j) ^ 2 + 469 * j * 2 ^ j := by
  induction j generalizing l with
  | zero =>
    have hl : l < n := by simpa using h
    simp only [cosaBlock, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Gate.weight_and, Gate.weight_or, Gate.weight_xor, Gate.weight_not, nodes, size_aF hl,
      size_bF hl, size_xor_ab hl]
    norm_num
  | succ j ih =>
    have hL := ih l (by rw [pow_succ] at h; omega)
    have hH := ih (l + 2 ^ j) (by rw [pow_succ] at h; omega)
    have hf := muxGates_weight_exact j l h false
    have ht := muxGates_weight_exact j l h true
    have hx : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    simp only [cosaBlock, List.map_append, List.sum_append]
    rw [show (2 : ℕ) ^ (j + 1) = 2 * 2 ^ j by ring]
    nlinarith

/-- **PolyAdd Thm. 3, exact sizes.** `14 · cost ≤ K (18n⁴ + 428n³ + 2353n² + 938kn + 987n + 168)`
for `n = 2ᵏ`, i.e. `(9/7) n⁴ + O(n³)`. -/
theorem cosa_simCost_le_exact (k : ℕ) (C : IteCost (2 * 2 ^ k + 1)) :
    14 * simCost C (cosaGates k) ≤
      C.K * (18 * (2 ^ k) ^ 4 + 428 * (2 ^ k) ^ 3 + 2353 * (2 ^ k) ^ 2 + 938 * k * 2 ^ k +
        987 * 2 ^ k + 168) := by
  have hw := simCost_le_weight C (cosaGates k)
  have hb := cosaBlock_weight_exact (n := 2 ^ k) k 0 (by omega)
  have hs : ((List.range (2 ^ k)).map fun i => (Gate.mux (cinF (2 ^ k)) ((cosaTop k).sum false i)
        ((cosaTop k).sum true i)).weight).sum ≤
      ((List.range (2 ^ k)).map fun i => 3 * (3 * i + 5) ^ 2).sum := by
    apply List.sum_le_sum
    intro i hi
    rw [List.mem_range] at hi
    rw [Gate.weight_mux, cosaTop, cosaBlock_sum _ _ _ hi, cosaBlock_sum _ _ _ hi]
    simp only [nodes, size_cinF, size_sumW_const _ (show 0 + i < 2 ^ k by omega)]
    ring_nf
    rfl
  rw [List.sum_map_mul_left] at hs
  have hc : (Gate.mux (cinF (2 ^ k)) ((cosaTop k).carry false) ((cosaTop k).carry true)).weight ≤
      3 * (3 * 2 ^ k + 2) ^ 2 := by
    have hn : ∀ c, nodes ((cosaTop k).carry c) ≤ 3 * 2 ^ k + 2 := fun c => by
      unfold nodes
      rw [cosaTop, cosaBlock_carry]
      have := size_carryW_const_le (n := 2 ^ k) c (L := 2 ^ k) (Nat.pow_pos (by norm_num))
        (l := 0) (by omega)
      omega
    have h3 : nodes (cinF (2 ^ k)) = 3 := by simp [nodes]
    rw [Gate.weight_mux, h3, sq]
    calc 3 * nodes ((cosaTop k).carry true) * nodes ((cosaTop k).carry false)
        ≤ 3 * (3 * 2 ^ k + 2) * (3 * 2 ^ k + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (hn true)) (hn false)
      _ = 3 * ((3 * 2 ^ k + 2) * (3 * 2 ^ k + 2)) := by ring
  have hsq := sum_range_sq (2 ^ k)
  have e : 14 * simCost C (cosaGates k) ≤ C.K * (14 * ((cosaGates k).map Gate.weight).sum) := by
    calc 14 * simCost C (cosaGates k) ≤ 14 * (C.K * ((cosaGates k).map Gate.weight).sum) := by
          omega
      _ = C.K * (14 * ((cosaGates k).map Gate.weight).sum) := by ring
  refine e.trans (Nat.mul_le_mul_left _ ?_)
  simp only [cosaGates, List.map_append, List.map_map, List.sum_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, add_zero, Function.comp_def]
  generalize ((List.range (2 ^ k)).map fun i => (Gate.mux (cinF (2 ^ k)) ((cosaTop k).sum false i)
    ((cosaTop k).sum true i)).weight).sum = M at hs ⊢
  generalize (Gate.mux (cinF (2 ^ k)) ((cosaTop k).carry false)
    ((cosaTop k).carry true)).weight = W at hc ⊢
  generalize ((List.range (2 ^ k)).map fun t => (3 * t + 5) ^ 2).sum = S at hs hsq
  simp only [cosaTop] at ⊢
  generalize ((cosaBlock (2 ^ k) k 0).gates.map Gate.weight).sum = B at hb ⊢
  nlinarith

end PfvAdders.Adder
