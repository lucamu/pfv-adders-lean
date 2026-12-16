module

public import PfvAdders.Adder.SizeBounds
public import PfvAdders.BDD.CostModel

@[expose] public section

/-!
# Circuit building blocks shared by the three adders

* The input signals `cin`, `aₖ`, `bₖ` as functions on `2n+1` variables.
* The full adder of PolyAdd (Section II-A) as gates:
  `fa₁ = a·b + c·(a + b)` and `fa₀ = c ⊕ (a ⊕ b)`. The XOR gate takes the
  carry as its *first* operand: `x ⊕ y` is `ite(x, ¬y, y)`, which counts `y`
  twice, so the large operand goes first (`Gate.weight_xor`).
* Small signals identified with the specification functions of
  `Adder/Spec.lean`, so that their sizes follow from `Adder/SizeBounds.lean`:
  `aₖ·bₖ = g_{k,k}`, `aₖ + bₖ` is the carry of bit `k` for carry-in `1`, and
  `aₖ ⊕ bₖ = p_{k,k}`.
-/

namespace PfvAdders.Adder

open BDD

variable (n : ℕ)

/-! ## Inputs -/

/-- The carry-in `cin` (PolyAdd's `c₋₁`). -/
def cinF : BoolFun (2 * n + 1) := lift fun w => w 0

/-- The operand bit `aₖ`. -/
def aF (k : ℕ) : BoolFun (2 * n + 1) := lift fun w => aw w k

/-- The operand bit `bₖ`. -/
def bF (k : ℕ) : BoolFun (2 * n + 1) := lift fun w => bw w k

variable {n}

@[simp] lemma size_cinF : size (cinF n) = 1 := size_lift_letter (by omega)

lemma size_aF {k : ℕ} (hk : k < n) : size (aF n k) = 1 := size_lift_letter (by omega)

lemma size_bF {k : ℕ} (hk : k < n) : size (bF n k) = 1 := size_lift_letter (by omega)

/-! ## Bit-level signals as specification functions -/

/-- `aₖ · bₖ` is the generate signal of bit `k`. -/
lemma and_ab_eq (k : ℕ) :
    (Gate.and (aF n k) (bF n k)).eval = lift (carryW (.const false) k 1) := by
  funext x
  simp only [aF, bF, lift, carryW, carryFrom, CarryIn.val, maj, Gate.eval_and]
  cases aw (get x) k <;> cases bw (get x) k <;> rfl

/-- `aₖ + bₖ` is the carry out of bit `k` for carry-in `1`. -/
lemma or_ab_eq (k : ℕ) :
    (Gate.or (aF n k) (bF n k)).eval = lift (carryW (.const true) k 1) := by
  funext x
  simp only [aF, bF, lift, carryW, carryFrom, CarryIn.val, maj, Gate.eval_or]
  cases aw (get x) k <;> cases bw (get x) k <;> rfl

/-- `aₖ ⊕ bₖ` is the propagate signal of bit `k`. -/
lemma xor_ab_eq (k : ℕ) : (Gate.xor (aF n k) (bF n k)).eval = lift (propW k 1) := by
  funext x
  simp only [aF, bF, lift, propW, propFrom, Gate.eval_xor]
  cases aw (get x) k <;> cases bw (get x) k <;> rfl

lemma size_and_ab {k : ℕ} (hk : k < n) : size (Gate.and (aF n k) (bF n k)).eval = 2 := by
  rw [and_ab_eq, size_carryW n _ (l := k) (L := 0) (by simp [CarryIn.Valid]) (by omega)]; rfl

lemma size_or_ab {k : ℕ} (hk : k < n) : size (Gate.or (aF n k) (bF n k)).eval = 2 := by
  rw [or_ab_eq, size_carryW n _ (l := k) (L := 0) (by simp [CarryIn.Valid]) (by omega)]; rfl

lemma size_xor_ab {k : ℕ} (hk : k < n) : size (Gate.xor (aF n k) (bF n k)).eval = 3 := by
  rw [xor_ab_eq, size_propW n (l := k) (L := 0) (by omega)]

/-- The carry into bit `k` (`c_{k-1}`, with `c₋₁ = cin`). -/
def carryInW (k : ℕ) (w : Word) : Bool := carryFrom w (w 0) 0 k

lemma readsIn_carryInW (k : ℕ) : ReadsIn (carryInW k) 0 (2 * k + 1) := by
  exact (readsIn_carryChain .var 0 k).mono (Nat.zero_le _) (by omega)

/-- `|c_{k-1}| ≤ 3k + 1` (it is `1` for `cin` and `3(k-1)+4` otherwise). -/
lemma size_carryInW_le {k : ℕ} (hk : k ≤ n) :
    size (lift (m := 2 * n + 1) (carryInW k)) ≤ 3 * k + 1 := by
  cases k with
  | zero => exact (size_cinF (n := n)).le
  | succ k =>
    have := size_carry (n := n) (i := k) (by omega)
    simp only [carry] at this
    exact (show lift (m := 2 * n + 1) (carryInW (k + 1)) = lift (carryW .var 0 (k + 1)) from rfl) ▸
      this.le.trans (by omega)

/-! ## The full adder -/

section FullAdder

variable {m : ℕ} (a b c : BoolFun m)

/-- The six gates of PolyAdd's full adder `fa₁ = a·b + c·(a+b)`,
`fa₀ = c ⊕ (a ⊕ b)`. -/
def faGates : List (Gate m) :=
  [Gate.and a b, Gate.or a b, Gate.and c (Gate.or a b).eval,
    Gate.or (Gate.and a b).eval (Gate.and c (Gate.or a b).eval).eval,
    Gate.xor a b, Gate.xor c (Gate.xor a b).eval]

/-- The full adder's carry output `fa₁`. -/
def faCarry : BoolFun m := (Gate.or (Gate.and a b).eval (Gate.and c (Gate.or a b).eval).eval).eval

/-- The full adder's sum output `fa₀`. -/
def faSum : BoolFun m := (Gate.xor c (Gate.xor a b).eval).eval

lemma faCarry_apply (v : Fin m → Bool) : faCarry a b c v = maj (a v) (b v) (c v) := by
  simp [faCarry, maj]

lemma faSum_apply (v : Fin m → Bool) : faSum a b c v = xor3 (a v) (b v) (c v) := by
  simp [faSum, xor3, Bool.xor_comm]

@[simp] lemma faGates_length : (faGates a b c).length = 6 := rfl

end FullAdder

/-- `c_{k-1} · (aₖ + bₖ)` has at most `3k + 3` internal nodes: the two factors
read disjoint, ordered blocks of variables. -/
lemma size_faT_le {k : ℕ} (hk : k < n) :
    size (Gate.and (lift (m := 2 * n + 1) (carryInW k)) (Gate.or (aF n k) (bF n k)).eval).eval
      ≤ 3 * k + 3 := by
  have hc := size_carryInW_le (n := n) (k := k) hk.le
  rw [Gate.eval_and, or_ab_eq]
  refine (size_band_lift_le (readsIn_carryInW k)
    ((readsIn_carryChain (.const true) k 1).mono le_rfl le_rfl)).trans ?_
  have := size_carryW n (.const true) (l := k) (L := 0) (by simp [CarryIn.Valid]) (by omega)
  simp only [CarryIn.cinNodes, CarryIn.vals, Finset.card_singleton] at this
  rw [show (fun w => carryFrom w (CarryIn.val (.const true) w) k 1) = carryW (.const true) k 1
    from rfl, this]
  omega

/-- The full adder at bit `k`, fed with `c_{k-1}`: every operand has at most
`3n + 3` internal nodes. -/
lemma faGates_sizeLe {k : ℕ} (hk : k < n) :
    ∀ g ∈ faGates (aF n k) (bF n k) (lift (carryInW k)), g.SizeLe (3 * n + 3) := by
  have hc := size_carryInW_le (n := n) (k := k) hk.le
  have hand := (size_faT_le (n := n) hk).trans (show 3 * k + 3 ≤ 3 * n + 3 by omega)
  have h0 : size (const (2 * n + 1) false) ≤ 3 * n + 3 := by simp
  have ha : size (aF n k) ≤ 3 * n + 3 := by rw [size_aF hk]; omega
  have hb : size (bF n k) ≤ 3 * n + 3 := by rw [size_bF hk]; omega
  have hor : size (Gate.or (aF n k) (bF n k)).eval ≤ 3 * n + 3 := by rw [size_or_ab hk]; omega
  have hab : size (Gate.and (aF n k) (bF n k)).eval ≤ 3 * n + 3 := by rw [size_and_ab hk]; omega
  have hxor : size (Gate.xor (aF n k) (bF n k)).eval ≤ 3 * n + 3 := by rw [size_xor_ab hk]; omega
  have hc' : size (lift (m := 2 * n + 1) (carryInW k)) ≤ 3 * n + 3 := by omega
  simp only [faGates, List.mem_cons, List.not_mem_nil, or_false]
  rintro g (rfl | rfl | rfl | rfl | rfl | rfl)
  · exact ⟨ha, hb, h0⟩
  · exact ⟨ha, hb, h0⟩
  · exact ⟨hc', hor, h0⟩
  · exact ⟨hab, hand, h0⟩
  · exact ⟨ha, hb, h0⟩
  · exact ⟨hc', hxor, h0⟩

/-- The full adder at bit `k`, fed with `c_{k-1}`: every gate has weight at
most `25 (3n + 5)`, linear in `n`. Each gate has at most one operand that grows
with `n` (`c_{k-1}` or `c_{k-1} · (aₖ + bₖ)`); the others have at most 3
internal nodes. -/
lemma faGates_weightLe {k : ℕ} (hk : k < n) :
    ∀ g ∈ faGates (aF n k) (bF n k) (lift (carryInW k)), g.weight ≤ 25 * (3 * n + 5) := by
  have hc := size_carryInW_le (n := n) (k := k) hk.le
  have ht := size_faT_le (n := n) hk
  simp only [faGates, List.mem_cons, List.not_mem_nil, or_false]
  rintro g (rfl | rfl | rfl | rfl | rfl | rfl) <;>
    simp only [Gate.weight_and, Gate.weight_or, Gate.weight_xor, nodes, size_aF hk, size_bF hk,
      size_or_ab hk, size_and_ab hk, size_xor_ab hk] <;> omega

end PfvAdders.Adder
