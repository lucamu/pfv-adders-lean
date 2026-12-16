module

public import PfvAdders.BDD.Word

@[expose] public section

/-!
# Adder specifications

The variable layout follows the order of PolyAdd:
position `0` is the carry-in `cin` (PolyAdd's `c₋₁`), position `2k+1` is
`aₖ`, and position `2k+2` is `bₖ`. An `n`-bit adder has `m = 2n+1`
variables.

All functions are first written on words (see `BDD/Word.lean`) and read bits
left to right, in variable order:

* `carryFrom w c k len`: the carry out of bits `k … k+len-1` with carry-in
  `c` into bit `k`.
* `propFrom w k len`: every bit in `k … k+len-1` propagates (`aⱼ ≠ bⱼ`).
* `sumBit w c k t`: the sum bit at position `k+t`, with carry-in `c` into
  bit `k`.

The paper's functions are the following:

* `cᵢ = carryFrom w cin 0 (i+1)` and `sᵢ = sumBit w cin 0 i`.
* `g_{j,i} = carryFrom w 0 i (j-i+1)` and `p_{j,i} = propFrom w i (j-i+1)`.

The carry-in can also be a constant (`CarryIn.const`). The conditional-sum
adder needs this for every bit range.
-/

namespace PfvAdders.Adder

open BDD

/-! ## Full adder -/

/-- Majority: the carry output `fa₁` of a full adder. -/
def maj (a b c : Bool) : Bool := (a && b) || (c && (a || b))

/-- Three-input XOR: the sum output `fa₀` of a full adder. -/
def xor3 (a b c : Bool) : Bool := xor (xor a b) c

lemma maj_eq_ite (a b c : Bool) : maj a b c = if a = c then a else b := by
  cases a <;> cases b <;> cases c <;> rfl

@[simp] lemma maj_true_false (c : Bool) : maj true false c = c := by cases c <;> rfl
@[simp] lemma maj_self_left (a c : Bool) : maj a a c = a := by cases a <;> cases c <;> rfl
@[simp] lemma maj_not_right (a c : Bool) : maj a (!c) c = a := by
  cases a <;> cases c <;> rfl

/-- The full adder computes `a + b + c` as the two-bit number `fa₁ fa₀`. -/
lemma full_adder (a b c : Bool) :
    2 * (maj a b c).toNat + (xor3 a b c).toNat = a.toNat + b.toNat + c.toNat := by
  cases a <;> cases b <;> cases c <;> rfl

/-! ## Variable layout -/

/-- The bit `aₖ` of a word. -/
abbrev aw (w : Word) (k : ℕ) : Bool := w (2 * k + 1)

/-- The bit `bₖ` of a word. -/
abbrev bw (w : Word) (k : ℕ) : Bool := w (2 * k + 2)

/-! ## Carry, propagate and sum on words -/

/-- Carry out of bits `k … k+len-1` for carry-in `c`, read from bit `k` up. -/
def carryFrom (w : Word) : Bool → ℕ → ℕ → Bool
  | c, _, 0 => c
  | c, k, len + 1 => carryFrom w (maj (aw w k) (bw w k) c) (k + 1) len

/-- All bits `k … k+len-1` propagate. -/
def propFrom (w : Word) : ℕ → ℕ → Bool
  | _, 0 => true
  | k, len + 1 => (aw w k != bw w k) && propFrom w (k + 1) len

/-- Sum bit at position `k+t` for carry-in `c` into bit `k`. -/
def sumBit (w : Word) (c : Bool) (k t : ℕ) : Bool :=
  xor3 (aw w (k + t)) (bw w (k + t)) (carryFrom w c k t)

@[simp] lemma carryFrom_zero (w : Word) (c : Bool) (k : ℕ) : carryFrom w c k 0 = c := rfl

lemma carryFrom_succ (w : Word) (c : Bool) (k len : ℕ) :
    carryFrom w c k (len + 1) = carryFrom w (maj (aw w k) (bw w k) c) (k + 1) len := rfl

@[simp] lemma propFrom_zero (w : Word) (k : ℕ) : propFrom w k 0 = true := rfl

lemma propFrom_succ (w : Word) (k len : ℕ) :
    propFrom w k (len + 1) = ((aw w k != bw w k) && propFrom w (k + 1) len) := rfl

/-- Splitting a bit range: the carry out of the low part is the carry-in of
the high part. -/
lemma carryFrom_add (w : Word) (c : Bool) (k a b : ℕ) :
    carryFrom w c k (a + b) = carryFrom w (carryFrom w c k a) (k + a) b := by
  induction a generalizing c k with
  | zero => simp
  | succ a ih =>
    rw [Nat.add_right_comm, carryFrom_succ, ih, carryFrom_succ]
    congr 1; omega

lemma propFrom_add (w : Word) (k a b : ℕ) :
    propFrom w k (a + b) = (propFrom w k a && propFrom w (k + a) b) := by
  induction a generalizing k with
  | zero => simp
  | succ a ih =>
    rw [Nat.add_right_comm, propFrom_succ, ih, propFrom_succ, Bool.and_assoc]
    congr 3; omega

/-- The carry recurrence (2) of PolyAdd: `cᵢ = maj(aᵢ, bᵢ, cᵢ₋₁)`. -/
lemma carryFrom_succ' (w : Word) (c : Bool) (k len : ℕ) :
    carryFrom w c k (len + 1) =
      maj (aw w (k + len)) (bw w (k + len)) (carryFrom w c k len) := by
  rw [carryFrom_add]; rfl

/-- A bit range either generates a carry, or propagates its carry-in. -/
lemma carryFrom_eq_gen_or_prop (w : Word) (c : Bool) (k len : ℕ) :
    carryFrom w c k len = (carryFrom w false k len || (propFrom w k len && c)) := by
  induction len generalizing c k with
  | zero => cases c <;> rfl
  | succ len ih =>
    rw [carryFrom_succ, carryFrom_succ, ih, ih (maj _ _ false), propFrom_succ]
    cases aw w k <;> cases bw w k <;> cases c <;>
      cases carryFrom w false (k + 1) len <;> cases propFrom w (k + 1) len <;> rfl

/-- The combine law (PolyAdd's `∘` operator) for generate. -/
lemma carryFrom_false_add (w : Word) (k a b : ℕ) :
    carryFrom w false k (a + b) =
      (carryFrom w false (k + a) b || (propFrom w (k + a) b && carryFrom w false k a)) := by
  rw [carryFrom_add, carryFrom_eq_gen_or_prop]

/-! ## Locality -/

lemma carryFrom_congr {u v : Word} (c : Bool) (k len : ℕ)
    (h : ∀ j, 2 * k + 1 ≤ j → j < 2 * (k + len) + 1 → u j = v j) :
    carryFrom u c k len = carryFrom v c k len := by
  induction len generalizing c k with
  | zero => rfl
  | succ len ih =>
    rw [carryFrom_succ, carryFrom_succ]
    simp only [aw, bw, h (2 * k + 1) (by omega) (by omega), h (2 * k + 2) (by omega) (by omega)]
    exact ih _ _ fun j h1 h2 => h j (by omega) (by omega)

lemma propFrom_congr {u v : Word} (k len : ℕ)
    (h : ∀ j, 2 * k + 1 ≤ j → j < 2 * (k + len) + 1 → u j = v j) :
    propFrom u k len = propFrom v k len := by
  induction len generalizing k with
  | zero => rfl
  | succ len ih =>
    rw [propFrom_succ, propFrom_succ]
    simp only [aw, bw, h (2 * k + 1) (by omega) (by omega), h (2 * k + 2) (by omega) (by omega)]
    rw [ih _ fun j h1 h2 => h j (by omega) (by omega)]

lemma readsIn_carryFrom (c : Bool) (k len : ℕ) :
    ReadsIn (fun w => carryFrom w c k len) (2 * k + 1) (2 * (k + len) + 1) :=
  fun _ _ h => carryFrom_congr c k len h

lemma readsIn_propFrom (k len : ℕ) :
    ReadsIn (fun w => propFrom w k len) (2 * k + 1) (2 * (k + len) + 1) :=
  fun _ _ h => propFrom_congr k len h

/-! ## Special words -/

/-- The word in which every bit propagates (`aₖ = 1`, `bₖ = 0`). -/
def propWord : Word := fun j => decide (j % 2 = 1)

@[simp] lemma propWord_a (k : ℕ) : aw propWord k = true := by
  simp [propWord, Nat.add_mod]

@[simp] lemma propWord_b (k : ℕ) : bw propWord k = false := by
  simp [propWord, Nat.mul_mod_right]

@[simp] lemma carryFrom_propWord (c : Bool) (k len : ℕ) : carryFrom propWord c k len = c := by
  induction len generalizing k with
  | zero => rfl
  | succ len ih => rw [carryFrom_succ]; simp [ih]

@[simp] lemma propFrom_propWord (k len : ℕ) : propFrom propWord k len = true := by
  induction len generalizing k with
  | zero => rfl
  | succ len ih => rw [propFrom_succ]; simp [ih]

/-- In the constant word every bit generates or kills, so the carry is that
constant once at least one bit has been read. -/
lemma carryFrom_const_word (b c : Bool) (k len : ℕ) :
    carryFrom (fun _ => b) c k (len + 1) = b := by
  rw [carryFrom_succ']; simp

/-! ## Carry-in sources -/

/-- Where the carry into the lowest bit comes from: the variable `cin` at
position `0`, or a constant. -/
inductive CarryIn
  | var
  | const (b : Bool)
  deriving DecidableEq

/-- The value of the carry-in on a word. -/
def CarryIn.val : CarryIn → Word → Bool
  | .var, w => w 0
  | .const b, _ => b

/-! ## The adder functions on words -/

/-- Carry out of bits `l … l+L-1` (carry-in from `src` into bit `l`). -/
def carryW (src : CarryIn) (l L : ℕ) (w : Word) : Bool := carryFrom w (src.val w) l L

/-- Sum bit at position `l+t` (carry-in from `src` into bit `l`). -/
def sumW (src : CarryIn) (l t : ℕ) (w : Word) : Bool := sumBit w (src.val w) l t

/-- Bits `l … l+L-1` all propagate. -/
def propW (l L : ℕ) (w : Word) : Bool := propFrom w l L

lemma readsIn_propW (l L : ℕ) : ReadsIn (propW l L) (2 * l + 1) (2 * (l + L) + 1) :=
  readsIn_propFrom l L

/-! ## The paper's functions on `2n+1` variables -/

/-- Carry `cᵢ` out of bit `i` of the full adder (`c₋₁ = cin`). -/
def carry (n i : ℕ) : BoolFun (2 * n + 1) := lift (carryW .var 0 (i + 1))

/-- Sum bit `sᵢ`. -/
def sum (n i : ℕ) : BoolFun (2 * n + 1) := lift (sumW .var 0 i)

/-- Generate signal `g_{j,i}` for the bit range `i … j`, in PolyAdd's index
order (`j ≥ i`). -/
def gen (n j i : ℕ) : BoolFun (2 * n + 1) := lift (carryW (.const false) i (j + 1 - i))

/-- Propagate signal `p_{j,i}` for the bit range `i … j` (`j ≥ i`). -/
def prop (n j i : ℕ) : BoolFun (2 * n + 1) := lift (propW i (j + 1 - i))

/-! ## Correctness against arithmetic -/

/-- The number with bits `f k, f (k+1), …, f (k+len-1)`, least significant first. -/
def num (f : ℕ → Bool) (k len : ℕ) : ℕ := ∑ t ∈ Finset.range len, 2 ^ t * (f (k + t)).toNat

/-- Rippling the full adder through bits `k … k+len-1` adds the two operands
and the carry-in. -/
theorem carryFrom_sumBit_add (w : Word) (c : Bool) (k len : ℕ) :
    num (sumBit w c k) 0 len + 2 ^ len * (carryFrom w c k len).toNat =
      num (aw w) k len + num (bw w) k len + c.toNat := by
  induction len with
  | zero => simp [num]
  | succ len ih =>
    simp only [num, Finset.sum_range_succ] at ih ⊢
    have hfa := full_adder (aw w (k + len)) (bw w (k + len)) (carryFrom w c k len)
    rw [carryFrom_succ', pow_succ]
    simp only [sumBit, zero_add] at ih ⊢
    have h2 := congrArg (fun x => 2 ^ len * x) hfa
    linarith [h2, ih]

/-- The adder is correct: `∑ 2ⁱ sᵢ + 2ⁿ c_{n-1} = a + b + cin`. -/
theorem adder_correct (w : Word) (n : ℕ) :
    num (fun i => sumW .var 0 i w) 0 n + 2 ^ n * (carryFrom w (w 0) 0 n).toNat =
      num (aw w) 0 n + num (bw w) 0 n + (w 0).toNat :=
  carryFrom_sumBit_add w (w 0) 0 n

/-- The paper's equation `cᵢ = g_{i,0} + p_{i,0} · c₋₁`. -/
theorem carry_eq_gen_or_prop_and_cin (w : Word) (i : ℕ) :
    carryW .var 0 (i + 1) w =
      (carryW (.const false) 0 (i + 1) w || (propW 0 (i + 1) w && w 0)) :=
  carryFrom_eq_gen_or_prop w (w 0) 0 (i + 1)

/-- The paper's sum equation (1): `sᵢ = aᵢ ⊕ bᵢ ⊕ cᵢ₋₁`. -/
theorem sum_eq_xor3 (w : Word) (i : ℕ) :
    sumW .var 0 i w = xor3 (aw w i) (bw w i) (carryFrom w (w 0) 0 i) := by
  simp [sumW, sumBit, CarryIn.val]

end PfvAdders.Adder
