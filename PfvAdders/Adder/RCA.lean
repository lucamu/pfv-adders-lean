module

public import PfvAdders.Adder.Circuit

@[expose] public section

/-!
# The ripple-carry adder (RCA)

Theorem 2 of PolyAdd. A chain of `n` full adders: bit
`k` gets `aₖ`, `bₖ` and the carry `c_{k-1}` of bit `k-1` (`c₋₁ = cin`).

* `rca_correct`: the circuit computes `a + b + cin`.
* `rcaCarryIn_eq`, `rcaSum_eq`: every carry signal is the specification carry,
  and every sum output is `sᵢ`.
* `rcaGates_length`: `6n` gates.
* `rca_simCost_le` (**PolyAdd Thm. 2**): symbolic simulation costs at most
  `6n · K · 25 (3n+5)`, degree 2, counting the operand sizes gate by gate.
-/

namespace PfvAdders.Adder

open BDD

variable (n : ℕ)

/-- The carry signal into bit `k` as computed by the circuit. -/
def rcaCarryIn : ℕ → BoolFun (2 * n + 1)
  | 0 => cinF n
  | k + 1 => faCarry (aF n k) (bF n k) (rcaCarryIn k)

/-- The sum output of bit `k`. -/
def rcaSum (k : ℕ) : BoolFun (2 * n + 1) := faSum (aF n k) (bF n k) (rcaCarryIn n k)

/-- The gates of the ripple-carry adder: one full adder per bit. -/
def rcaGates : List (Gate (2 * n + 1)) :=
  (List.range n).flatMap fun k => faGates (aF n k) (bF n k) (rcaCarryIn n k)

variable {n}

/-- The carry signals are the specification carries. -/
theorem rcaCarryIn_eq (k : ℕ) : rcaCarryIn n k = lift (carryInW k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext x
    rw [rcaCarryIn, faCarry_apply, ih]
    simp [lift, aF, bF, carryInW, carryFrom_succ']

/-- The sum outputs are the specification sum bits `sₖ`. -/
theorem rcaSum_eq (k : ℕ) : rcaSum n k = sum n k := by
  funext x
  rw [rcaSum, faSum_apply, rcaCarryIn_eq]
  simp [sum, sumW, sumBit, lift, aF, bF, carryInW, CarryIn.val]

/-- The carry out of the last bit is `c_{n-1}`. -/
theorem rcaCarryIn_succ_eq (k : ℕ) : rcaCarryIn n (k + 1) = carry n k := by
  rw [rcaCarryIn_eq]; rfl

/-- The ripple-carry adder computes `a + b + cin`. -/
theorem rca_correct (x : Fin (2 * n + 1) → Bool) :
    num (fun i => rcaSum n i x) 0 n + 2 ^ n * (rcaCarryIn n n x).toNat =
      num (aw (get x)) 0 n + num (bw (get x)) 0 n + (get x 0).toNat := by
  rw [← adder_correct (get x) n]
  simp only [rcaSum_eq, rcaCarryIn_eq]
  rfl

/-- `6n` gates. -/
@[simp] theorem rcaGates_length : (rcaGates n).length = 6 * n := by
  simp [rcaGates, List.length_flatMap, List.sum_replicate, List.map_const', mul_comm]

/-- Every operand of every gate has at most `3n + 3` internal nodes. -/
theorem rcaGates_sizeLe : ∀ g ∈ rcaGates n, g.SizeLe (3 * n + 3) := by
  intro g hg
  simp only [rcaGates, List.mem_flatMap, List.mem_range] at hg
  obtain ⟨k, hk, hg⟩ := hg
  rw [rcaCarryIn_eq] at hg
  exact faGates_sizeLe hk g hg

/-- Every gate has weight at most `25 (3n + 5)`. -/
theorem rcaGates_weightLe : ∀ g ∈ rcaGates n, g.weight ≤ 25 * (3 * n + 5) := by
  intro g hg
  simp only [rcaGates, List.mem_flatMap, List.mem_range] at hg
  obtain ⟨k, hk, hg⟩ := hg
  rw [rcaCarryIn_eq] at hg
  exact faGates_weightLe hk g hg

/-- **PolyAdd Thm. 2.** Symbolic simulation of the ripple-carry adder costs at most
`6n · K · 25 (3n+5)`, a polynomial of degree 2 in `n`. -/
theorem rca_simCost_le (C : IteCost (2 * n + 1)) :
    simCost C (rcaGates n) ≤ 6 * n * (C.K * (25 * (3 * n + 5))) := by
  have := simCost_le_of_weight C (rcaGates n) rcaGates_weightLe
  rwa [rcaGates_length] at this

/-- The uniform bound of Remark 2 (`simCost_le`) gives only degree 4: it
bounds all three `ite` arguments of every gate by the largest signal. -/
theorem rca_simCost_le_uniform (C : IteCost (2 * n + 1)) :
    simCost C (rcaGates n) ≤ 6 * n * (C.K * (3 * n + 5) ^ 3) := by
  have := simCost_le C (rcaGates n) rcaGates_sizeLe
  rwa [rcaGates_length] at this

/-! ## Exact operand sizes

With the exact sizes `|c_{k-1}| ≤ 3k + 1` and `|c_{k-1} · (aₖ + bₖ)| ≤ 3k + 3`,
the six gates of bit `k` weigh at most `123k + 202` together, so the adder
costs `61.5n² + O(n)` instead of `450n² + O(n)`. -/

/-- The full adder at bit `k` weighs at most `123k + 202`. -/
lemma faGates_weight_sum {k : ℕ} (hk : k < n) :
    ((faGates (aF n k) (bF n k) (rcaCarryIn n k)).map Gate.weight).sum ≤ 123 * k + 202 := by
  rw [rcaCarryIn_eq]
  have hc := size_carryInW_le (n := n) (k := k) hk.le
  have ht := size_faT_le (n := n) hk
  simp only [faGates, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Gate.weight_and,
    Gate.weight_or, Gate.weight_xor, nodes, size_aF hk, size_bF hk, size_or_ab hk,
    size_and_ab hk, size_xor_ab hk]
  omega

/-- **PolyAdd Thm. 2, exact sizes.** `2 · cost ≤ K (123n² + 281n)`, i.e. `61.5n² + O(n)`. -/
theorem rca_simCost_le_exact (C : IteCost (2 * n + 1)) :
    2 * simCost C (rcaGates n) ≤ C.K * (123 * n ^ 2 + 281 * n) := by
  have key : ∀ r ≤ n, 2 * (((List.range r).flatMap fun k =>
      faGates (aF n k) (bF n k) (rcaCarryIn n k)).map Gate.weight).sum ≤ 123 * r ^ 2 + 281 * r := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      intro hr
      rw [List.range_succ, List.flatMap_append, List.map_append, List.sum_append,
        List.flatMap_singleton]
      have h1 := ih (by omega)
      have h2 := faGates_weight_sum (n := n) (k := r) (by omega)
      nlinarith
  have h := simCost_le_weight C (rcaGates n)
  have := key n le_rfl
  calc 2 * simCost C (rcaGates n) ≤ 2 * (C.K * ((rcaGates n).map Gate.weight).sum) := by omega
    _ = C.K * (2 * ((rcaGates n).map Gate.weight).sum) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ this

end PfvAdders.Adder
