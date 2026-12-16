module

public import PfvAdders.Adder.RCA
public import PfvAdders.Adder.CoSA

@[expose] public section

/-!
# Ripple-carry and conditional-sum adders without carry-in

The PolyAdd adders (`RCA.lean`, `CoSA.lean`) compute `a + b + cin`. Here are
their counterparts for `a + b`, the setting of Mahzoon and Drechsler, ATS 2021
(`CLANoCin.lean`). The cin variable stays in the variable order (position `0`) but is never read.

* Exact sizes: `|sᵢ| = 3i + 3` and `|cᵢ| = 3i + 2` (`size_ncRcaSum`,
  `size_ncRcaCarry`), against `3i + 5` and `3i + 4` with carry-in; `p` and `g`
  do not read cin, so their sizes are unchanged.
* RCA: the same chain of full adders, carry into bit `0` the constant `0`;
  `2·cost ≤ K (123n² + 281n)`, i.e. `61.5n² + O(n)`, as with carry-in
  (`rcaNc_simCost_le_exact`).
* CoSA: only the case `c = 0` is needed for the lowest block of each level, so
  the adder is a chain of such blocks, each with a full upper block and its
  multiplexers for `c = 0`, and no multiplexers on cin at the top;
  `70·cost ≤ K (48n⁴ + 862n³ + 5112n² + 4690kn)`, i.e. `(24/35) n⁴ + O(n³)`,
  against `(9/7) n⁴` with carry-in (`cosaNc_simCost_le_exact`).
-/

namespace PfvAdders.Adder

open BDD

/-! ## The ripple-carry adder without carry-in -/

section RCA

variable (n : ℕ)

/-- The carry into bit `k`: `0`, then the full adders' carries. -/
def ncRcaCarryIn : ℕ → BoolFun (2 * n + 1)
  | 0 => const _ false
  | k + 1 => faCarry (aF n k) (bF n k) (ncRcaCarryIn k)

/-- The sum output of bit `k`. -/
def ncRcaSum (k : ℕ) : BoolFun (2 * n + 1) := faSum (aF n k) (bF n k) (ncRcaCarryIn n k)

/-- The gates: one full adder per bit, as in `rcaGates`. -/
def ncRcaGates : List (Gate (2 * n + 1)) :=
  (List.range n).flatMap fun k => faGates (aF n k) (bF n k) (ncRcaCarryIn n k)

variable {n}

theorem ncRcaCarryIn_eq (k : ℕ) : ncRcaCarryIn n k = lift (carryW (.const false) 0 k) := by
  induction k with
  | zero => funext x; rfl
  | succ k ih =>
    funext x
    rw [ncRcaCarryIn, faCarry_apply, ih]
    simp [lift, aF, bF, carryW, CarryIn.val, carryFrom_succ']

theorem ncRcaSum_eq (k : ℕ) : ncRcaSum n k = lift (sumW (.const false) 0 k) := by
  funext x
  rw [ncRcaSum, faSum_apply, ncRcaCarryIn_eq]
  simp [sumW, sumBit, lift, aF, bF, carryW, CarryIn.val]

/-- The ripple-carry adder without carry-in computes `a + b`. -/
theorem ncRca_correct (x : Fin (2 * n + 1) → Bool) :
    num (fun i => ncRcaSum n i x) 0 n + 2 ^ n * (ncRcaCarryIn n n x).toNat =
      num (aw (get x)) 0 n + num (bw (get x)) 0 n := by
  have := carryFrom_sumBit_add (get x) false 0 n
  simp only [Bool.toNat_false, add_zero] at this
  rw [← this]
  simp only [ncRcaSum_eq, ncRcaCarryIn_eq]
  rfl

/-- **Sum bits without carry-in.** `|sᵢ| = 3i + 3`. -/
theorem size_ncRcaSum {i : ℕ} (hi : i < n) : size (ncRcaSum n i) = 3 * i + 3 := by
  rw [ncRcaSum_eq]; exact size_sumW_const false (by omega)

/-- **Carries without carry-in.** `|cᵢ| = 3i + 2`, the size of `g_{i,0}`. -/
theorem size_ncRcaCarry {i : ℕ} (hi : i < n) : size (ncRcaCarryIn n (i + 1)) = 3 * i + 2 := by
  have := size_carryW n (.const false) (l := 0) (L := i) (fun h => by cases h) (by omega)
  simp only [CarryIn.cinNodes, CarryIn.vals, Finset.card_singleton] at this
  rw [ncRcaCarryIn_eq, this]; ring

/-- A full adder at bit `k` fed with a carry of at most `3k + 1` nodes that
reads only the bits below `k` weighs at most `123k + 202`. -/
lemma faGates_weight_sum_of {k : ℕ} (hk : k < n) {φ : Word → Bool}
    (hφ : ReadsIn φ 0 (2 * k + 1)) (hs : size (lift (m := 2 * n + 1) φ) ≤ 3 * k + 1) :
    ((faGates (aF n k) (bF n k) (lift φ)).map Gate.weight).sum ≤ 123 * k + 202 := by
  have ht : size (Gate.and (lift (m := 2 * n + 1) φ) (Gate.or (aF n k) (bF n k)).eval).eval
      ≤ 3 * k + 3 := by
    rw [Gate.eval_and, or_ab_eq]
    refine (size_band_lift_le hφ
      ((readsIn_carryChain (.const true) k 1).mono le_rfl le_rfl)).trans ?_
    have := size_carryW n (.const true) (l := k) (L := 0) (by simp [CarryIn.Valid]) (by omega)
    simp only [CarryIn.cinNodes, CarryIn.vals, Finset.card_singleton] at this
    rw [show (fun w => carryFrom w (CarryIn.val (.const true) w) k 1) = carryW (.const true) k 1
      from rfl, this]
    omega
  simp only [faGates, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Gate.weight_and,
    Gate.weight_or, Gate.weight_xor, nodes, size_aF hk, size_bF hk, size_or_ab hk,
    size_and_ab hk, size_xor_ab hk]
  omega

lemma ncRca_faGates_weight_sum {k : ℕ} (hk : k < n) :
    ((faGates (aF n k) (bF n k) (ncRcaCarryIn n k)).map Gate.weight).sum ≤ 123 * k + 202 := by
  rw [ncRcaCarryIn_eq]
  refine faGates_weight_sum_of hk
    ((readsIn_carryChain (.const false) 0 k).mono (Nat.zero_le _) (by omega)) ?_
  cases k with
  | zero =>
    rw [show lift (m := 2 * n + 1) (carryW (.const false) 0 0) = const _ false from rfl]
    simp
  | succ k =>
    have := size_carryW_const_le (n := n) false (l := 0) (L := k + 1) (by omega) (by omega)
    exact this.trans (by omega)

/-- **RCA without carry-in.** `2·cost ≤ K (123n² + 281n)`, i.e. `61.5n² + O(n)`. -/
theorem rcaNc_simCost_le_exact (C : IteCost (2 * n + 1)) :
    2 * simCost C (ncRcaGates n) ≤ C.K * (123 * n ^ 2 + 281 * n) := by
  have key : ∀ r ≤ n, 2 * (((List.range r).flatMap fun k =>
      faGates (aF n k) (bF n k) (ncRcaCarryIn n k)).map Gate.weight).sum ≤
        123 * r ^ 2 + 281 * r := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      intro hr
      rw [List.range_succ, List.flatMap_append, List.map_append, List.sum_append,
        List.flatMap_singleton]
      have h1 := ih (by omega)
      have h2 := ncRca_faGates_weight_sum (n := n) (k := r) (by omega)
      nlinarith
  have h := simCost_le_weight C (ncRcaGates n)
  have := key n le_rfl
  calc 2 * simCost C (ncRcaGates n) ≤ 2 * (C.K * ((ncRcaGates n).map Gate.weight).sum) := by
        omega
    _ = C.K * (2 * ((ncRcaGates n).map Gate.weight).sum) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ this

end RCA

/-! ## The conditional-sum adder without carry-in -/

section CoSA

variable (n : ℕ)

/-- The gates of the `2ʲ`-bit conditional-sum adder without carry-in: the
lowest block computes only the case `c = 0`; the upper block is complete and
its outputs are selected by the multiplexers for `c = 0`. -/
def ncCosaGates : ℕ → List (Gate (2 * n + 1))
  | 0 => [Gate.xor (aF n 0) (bF n 0), Gate.and (aF n 0) (bF n 0)]
  | j + 1 => ncCosaGates j ++ (cosaBlock n j (2 ^ j)).gates ++
      muxGates (cosaBlock n j 0) (cosaBlock n j (2 ^ j)) (2 ^ j) false

/-- Output sum bit `i`: the block's sum for carry-in `0`. -/
def ncCosaSum (k i : ℕ) : BoolFun (2 * 2 ^ k + 1) := (cosaTop k).sum false i

/-- Output carry: the block's carry for carry-in `0`. -/
def ncCosaCarry (k : ℕ) : BoolFun (2 * 2 ^ k + 1) := (cosaTop k).carry false

/-- The conditional-sum adder without carry-in computes `a + b`. -/
theorem ncCosa_correct (k : ℕ) (x : Fin (2 * 2 ^ k + 1) → Bool) :
    num (fun i => ncCosaSum k i x) 0 (2 ^ k) + 2 ^ 2 ^ k * (ncCosaCarry k x).toNat =
      num (aw (get x)) 0 (2 ^ k) + num (bw (get x)) 0 (2 ^ k) := by
  have := carryFrom_sumBit_add (get x) false 0 (2 ^ k)
  simp only [Bool.toNat_false, add_zero] at this
  rw [← this, ncCosaCarry, cosaTop, cosaBlock_carry]
  congr 1
  simp only [num]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [ncCosaSum, cosaTop, cosaBlock_sum _ _ _ (by omega)]
  rfl

variable {n}

/-- `70 Σ weight ≤ 48x⁴ + 862x³ + 5112x² + 4690 j x` for `x = 2ʲ`. -/
theorem ncCosaGates_weight (j : ℕ) (h : 2 ^ j ≤ n) :
    70 * ((ncCosaGates n j).map Gate.weight).sum ≤
      48 * (2 ^ j) ^ 4 + 862 * (2 ^ j) ^ 3 + 5112 * (2 ^ j) ^ 2 + 4690 * j * 2 ^ j := by
  induction j with
  | zero =>
    have h0 : 0 < n := by simp at h; omega
    simp only [ncCosaGates, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Gate.weight_and, Gate.weight_xor, nodes, size_aF h0, size_bF h0]
    simp
  | succ j ih =>
    have hj : 2 ^ j + 2 ^ j ≤ n := by rw [pow_succ] at h; omega
    have hL := ih (by omega)
    have hB := cosaBlock_weight_exact (n := n) j (2 ^ j) hj
    have hM := muxGates_weight_exact (n := n) j 0 (by simpa using h) false
    simp only [zero_add] at hM
    have hx : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    simp only [ncCosaGates, List.map_append, List.sum_append]
    rw [show (2 : ℕ) ^ (j + 1) = 2 * 2 ^ j by ring]
    generalize ((ncCosaGates n j).map Gate.weight).sum = A at hL ⊢
    generalize ((cosaBlock n j (2 ^ j)).gates.map Gate.weight).sum = B at hB ⊢
    generalize ((muxGates (cosaBlock n j 0) (cosaBlock n j (2 ^ j)) (2 ^ j) false).map
      Gate.weight).sum = M at hM ⊢
    generalize 2 ^ j = x at *
    nlinarith

/-- **CoSA without carry-in**, `n = 2ᵏ`:
`70·cost ≤ K (48n⁴ + 862n³ + 5112n² + 4690kn)`, i.e. `(24/35) n⁴ + O(n³)`. -/
theorem cosaNc_simCost_le_exact (k : ℕ) (C : IteCost (2 * 2 ^ k + 1)) :
    70 * simCost C (ncCosaGates (2 ^ k) k) ≤
      C.K * (48 * (2 ^ k) ^ 4 + 862 * (2 ^ k) ^ 3 + 5112 * (2 ^ k) ^ 2 + 4690 * k * 2 ^ k) := by
  have hw := simCost_le_weight C (ncCosaGates (2 ^ k) k)
  have hb := ncCosaGates_weight (n := 2 ^ k) k le_rfl
  calc 70 * simCost C (ncCosaGates (2 ^ k) k)
      ≤ 70 * (C.K * ((ncCosaGates (2 ^ k) k).map Gate.weight).sum) := by omega
    _ = C.K * (70 * ((ncCosaGates (2 ^ k) k).map Gate.weight).sum) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hb

end CoSA

end PfvAdders.Adder
