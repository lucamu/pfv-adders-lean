module

public import PfvAdders.BDD.Word

@[expose] public section

/-!
# Cost model for symbolic simulation

Symbolic simulation builds the BDD of every
gate output from the BDDs of its inputs with the `ite` operator. The paper
uses the textbook bound: `ite(F, G, H)` costs `O(|F|·|G|·|H|)`. We do not
prove this bound. It is a field of the structure `IteCost`, and every cost
theorem takes such a structure as a parameter.

**Counting convention.** In the bound, `|F|` counts all nodes, *including*
the two terminals (`nodes F = size F + 2`). With internal nodes only, the
bound would be `0` whenever an argument is constant. Counting terminals is
also what PolyAdd's `O(|F||G||H|)` refers to.

Gates are defined through `ite`:

| gate | `ite` call |
|---|---|
| `x ∧ y` | `ite(x, y, 0)` |
| `x ∨ y` | `ite(x, 1, y)` |
| `x ⊕ y` | `ite(x, ¬y, y)` |
| `¬x` | `ite(x, 0, 1)` |
| `mux(s, x, y)` (`y` if `s`) | `ite(s, y, x)` |

A circuit is a list of gates whose operands are inputs or outputs of earlier
gates. Its simulation cost `simCost` is the sum of the gate
costs.
-/

namespace PfvAdders.BDD

variable {m : ℕ}

/-- If-then-else on Boolean functions. -/
def bite (F G H : BoolFun m) : BoolFun m := fun x => if F x then G x else H x

/-- Number of ROBDD nodes including the two terminals. -/
def nodes (f : BoolFun m) : ℕ := size f + 2

/-- Assumed cost of the `ite` operator: up to a constant `K`,
at most the product of the three BDD sizes. -/
structure IteCost (m : ℕ) where
  cost : BoolFun m → BoolFun m → BoolFun m → ℕ
  K : ℕ
  cost_le : ∀ F G H, cost F G H ≤ K * (nodes F * nodes G * nodes H)

/-- Kinds of gates. -/
inductive GateKind
  | and | or | xor | not | mux
  deriving DecidableEq, Repr

/-- A gate with up to three operands; unused operands are `const m false`. -/
structure Gate (m : ℕ) where
  kind : GateKind
  x : BoolFun m
  y : BoolFun m
  z : BoolFun m

namespace Gate

/-- `x ∧ y`. -/
def and (x y : BoolFun m) : Gate m := ⟨.and, x, y, const m false⟩
/-- `x ∨ y`. -/
def or (x y : BoolFun m) : Gate m := ⟨.or, x, y, const m false⟩
/-- `x ⊕ y`. -/
def xor (x y : BoolFun m) : Gate m := ⟨.xor, x, y, const m false⟩
/-- `¬x`. -/
def not (x : BoolFun m) : Gate m := ⟨.not, x, const m false, const m false⟩
/-- `mux(s, x, y)`: `y` if `s`, else `x`. -/
def mux (s x y : BoolFun m) : Gate m := ⟨.mux, s, x, y⟩

/-- The arguments of the `ite` call that computes the gate. -/
def args : Gate m → BoolFun m × BoolFun m × BoolFun m
  | ⟨.and, x, y, _⟩ => (x, y, const m false)
  | ⟨.or, x, y, _⟩ => (x, const m true, y)
  | ⟨.xor, x, y, _⟩ => (x, bnot y, y)
  | ⟨.not, x, _, _⟩ => (x, const m false, const m true)
  | ⟨.mux, s, x, y⟩ => (s, y, x)

/-- The function computed by the gate. -/
def eval (g : Gate m) : BoolFun m := bite g.args.1 g.args.2.1 g.args.2.2

/-- The cost of computing the gate's BDD. -/
def cost (C : IteCost m) (g : Gate m) : ℕ := C.cost g.args.1 g.args.2.1 g.args.2.2

@[simp] lemma eval_and (x y : BoolFun m) : (and x y).eval = fun v => x v && y v := by
  funext v; simp [eval, args, and, bite, const]; by_cases h : x v = true <;> simp [h]

@[simp] lemma eval_or (x y : BoolFun m) : (or x y).eval = fun v => x v || y v := by
  funext v; simp [eval, args, or, bite, const]; by_cases h : x v = true <;> simp [h]

@[simp] lemma eval_xor (x y : BoolFun m) : (xor x y).eval = fun v => Bool.xor (x v) (y v) := by
  funext v; simp [eval, args, xor, bite, bnot]; by_cases h : x v = true <;> simp [h]

@[simp] lemma eval_not (x : BoolFun m) : (not x).eval = fun v => !x v := by
  funext v; simp [eval, args, not, bite, const]; by_cases h : x v = true <;> simp [h]

@[simp] lemma eval_mux (s x y : BoolFun m) :
    (mux s x y).eval = fun v => if s v then y v else x v := by
  funext v; simp only [eval, args, mux, bite]; by_cases h : s v = true <;> simp [h]

/-- A gate whose operands all have at most `B` internal nodes costs at most
`K (B+2)³`. -/
theorem cost_le (C : IteCost m) (g : Gate m) {B : ℕ}
    (hx : size g.x ≤ B) (hy : size g.y ≤ B) (hz : size g.z ≤ B) :
    g.cost C ≤ C.K * (B + 2) ^ 3 := by
  have key : ∀ F G H : BoolFun m, size F ≤ B → size G ≤ B → size H ≤ B →
      C.cost F G H ≤ C.K * (B + 2) ^ 3 := by
    intro F G H hF hG hH
    refine (C.cost_le F G H).trans (Nat.mul_le_mul_left _ ?_)
    rw [pow_three, ← mul_assoc]
    unfold nodes
    gcongr
  obtain ⟨k, x, y, z⟩ := g
  cases k <;> simp only [cost, args] <;> apply key <;> simp_all

/-- The product bound of the gate's `ite` call: the `nodes` of its three
arguments. `g.cost C ≤ K · g.weight`. -/
def weight (g : Gate m) : ℕ := nodes g.args.1 * nodes g.args.2.1 * nodes g.args.2.2

theorem cost_le_weight (C : IteCost m) (g : Gate m) : g.cost C ≤ C.K * g.weight :=
  C.cost_le _ _ _

@[simp] lemma nodes_const (b : Bool) : nodes (const m b) = 2 := by simp [nodes]

@[simp] lemma nodes_bnot (f : BoolFun m) : nodes (bnot f) = nodes f := by simp [nodes]

@[simp] lemma weight_and (x y : BoolFun m) : (and x y).weight = nodes x * nodes y * 2 := by
  simp [weight, args, and]

@[simp] lemma weight_or (x y : BoolFun m) : (or x y).weight = nodes x * 2 * nodes y := by
  simp [weight, args, or]

/-- `x ⊕ y` is `ite(x, ¬y, y)`, so `y` counts twice: put the larger operand
first. -/
@[simp] lemma weight_xor (x y : BoolFun m) : (xor x y).weight = nodes x * nodes y * nodes y := by
  simp [weight, args, xor]

@[simp] lemma weight_not (x : BoolFun m) : (not x).weight = nodes x * 2 * 2 := by
  simp [weight, args, not]

@[simp] lemma weight_mux (s x y : BoolFun m) :
    (mux s x y).weight = nodes s * nodes y * nodes x := by
  simp [weight, args, mux]

end Gate

/-- Cost of symbolic simulation: one `ite` call per gate. -/
def simCost (C : IteCost m) (gs : List (Gate m)) : ℕ := (gs.map (·.cost C)).sum

@[simp] lemma simCost_nil (C : IteCost m) : simCost C [] = 0 := rfl

@[simp] lemma simCost_append (C : IteCost m) (gs hs : List (Gate m)) :
    simCost C (gs ++ hs) = simCost C gs + simCost C hs := by
  simp [simCost]

/-- All operands of a gate have at most `B` internal nodes. -/
def Gate.SizeLe (B : ℕ) (g : Gate m) : Prop := size g.x ≤ B ∧ size g.y ≤ B ∧ size g.z ≤ B

/-- **Remark 2 of PolyAdd, for a gate list.** If every operand BDD has at most `B` internal
nodes, symbolic simulation costs at most `#gates · K (B+2)³`. -/
theorem simCost_le (C : IteCost m) (gs : List (Gate m)) {B : ℕ}
    (h : ∀ g ∈ gs, g.SizeLe B) : simCost C gs ≤ gs.length * (C.K * (B + 2) ^ 3) := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    simp only [simCost, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    have hg := h g (by simp)
    have := Gate.cost_le C g hg.1 hg.2.1 hg.2.2
    have := ih fun g hg => h g (by simp [hg])
    nlinarith

/-- An AND or OR gate, or an XOR gate with an operand of at most 3 internal
nodes, has weight at most `5 (B+2)²` if its operands have at most `B`
internal nodes: only two of the `ite` arguments can be large. -/
theorem Gate.weight_le_sq {g : Gate m} {B : ℕ} (h : g.SizeLe B)
    (hk : g.kind = .and ∨ g.kind = .or ∨ (g.kind = .xor ∧ (size g.x ≤ 3 ∨ size g.y ≤ 3))) :
    g.weight ≤ 5 * (B + 2) ^ 2 := by
  obtain ⟨k, x, y, z⟩ := g
  obtain ⟨hx, hy, -⟩ := h
  simp only at hx hy hk
  have hX : nodes x ≤ B + 2 := by unfold nodes; omega
  have hY : nodes y ≤ B + 2 := by unfold nodes; omega
  rcases hk with rfl | rfl | ⟨rfl, hx3 | hy3⟩
  · simp only [Gate.weight, Gate.args, Gate.nodes_const]
    nlinarith [Nat.mul_le_mul hX hY]
  · simp only [Gate.weight, Gate.args, Gate.nodes_const]
    nlinarith [Nat.mul_le_mul hX hY]
  · have hX5 : nodes x ≤ 5 := by unfold nodes; omega
    simp only [Gate.weight, Gate.args, Gate.nodes_bnot]
    nlinarith [Nat.mul_le_mul hY hY, Nat.mul_le_mul hX5 (Nat.mul_le_mul hY hY)]
  · have hY5 : nodes y ≤ 5 := by unfold nodes; omega
    have hYY : nodes y * nodes y ≤ 5 * (B + 2) :=
      (Nat.mul_le_mul_left _ hY5).trans (by rw [mul_comm]; exact Nat.mul_le_mul_left _ hY)
    simp only [Gate.weight, Gate.args, Gate.nodes_bnot]
    calc nodes x * nodes y * nodes y = nodes x * (nodes y * nodes y) := by ring
      _ ≤ (B + 2) * (5 * (B + 2)) := Nat.mul_le_mul hX hYY
      _ = 5 * (B + 2) ^ 2 := by ring

/-- A gate whose operands all have at most `B` internal nodes has weight at
most `(B+2)³`. -/
theorem Gate.weight_le_cube {g : Gate m} {B : ℕ} (h : g.SizeLe B) : g.weight ≤ (B + 2) ^ 3 := by
  have key : ∀ F G H : BoolFun m, size F ≤ B → size G ≤ B → size H ≤ B →
      nodes F * nodes G * nodes H ≤ (B + 2) ^ 3 := by
    intro F G H hF hG hH
    rw [pow_three, ← mul_assoc]
    unfold nodes
    gcongr
  obtain ⟨k, x, y, z⟩ := g
  obtain ⟨hx, hy, hz⟩ := h
  cases k <;> simp only [Gate.weight, Gate.args] <;> apply key <;> simp_all

/-- The sum of the weights is at most `#gates · W` if every weight is at most `W`. -/
lemma sum_weight_le {gs : List (Gate m)} {W : ℕ} (h : ∀ g ∈ gs, g.weight ≤ W) :
    (gs.map Gate.weight).sum ≤ gs.length * W := by
  simpa using List.sum_le_length_nsmul (gs.map Gate.weight) W (by simpa using h)

/-- **Remark 2 of PolyAdd, per gate.** Symbolic simulation costs at most `K` times the sum of
the gate weights. Every bound on `simCost` follows from this one. -/
theorem simCost_le_weight (C : IteCost m) (gs : List (Gate m)) :
    simCost C gs ≤ C.K * (gs.map Gate.weight).sum := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    simp only [simCost, List.map_cons, List.sum_cons, mul_add] at ih ⊢
    exact Nat.add_le_add (g.cost_le_weight C) ih

/-- If every gate has weight at most `W`, symbolic simulation costs at most
`#gates · K W`. -/
theorem simCost_le_of_weight (C : IteCost m) (gs : List (Gate m)) {W : ℕ}
    (h : ∀ g ∈ gs, g.weight ≤ W) : simCost C gs ≤ gs.length * (C.K * W) := by
  refine (simCost_le_weight C gs).trans ?_
  have : (gs.map Gate.weight).sum ≤ gs.length * W := by
    simpa using List.sum_le_length_nsmul (gs.map Gate.weight) W (by simpa using h)
  calc C.K * (gs.map Gate.weight).sum ≤ C.K * (gs.length * W) := Nat.mul_le_mul_left _ this
    _ = gs.length * (C.K * W) := by ring

/-! ## Facts used to bound operand sizes -/

lemma Gate.sizeLe_mono {B B' : ℕ} {g : Gate m} (h : g.SizeLe B) (hB : B ≤ B') : g.SizeLe B' :=
  ⟨h.1.trans hB, h.2.1.trans hB, h.2.2.trans hB⟩

@[simp] lemma size_const_false : size (const m false) = 0 := size_const false

/-- The input variable at position `j` (a word function reading one letter). -/
lemma lift_letter {j : ℕ} (hj : j < m) : lift (m := m) (fun w => w j) = var ⟨j, hj⟩ := by
  funext x; simp [lift, get, var, hj]

lemma size_lift_letter {j : ℕ} (hj : j < m) : size (lift (m := m) (fun w => w j)) = 1 := by
  rw [lift_letter hj, size_var]

lemma readsBelow_lift {φ : Word → Bool} {L : ℕ} (h : ReadsIn φ 0 L) :
    ReadsBelow (lift (m := m) φ) L := fun x y hxy =>
  h _ _ fun j _ hj => by
    simp only [get]
    split_ifs with hm
    · exact hxy ⟨j, hm⟩ hj
    · rfl

lemma readsFrom_lift {φ : Word → Bool} {L hi : ℕ} (h : ReadsIn φ L hi) :
    ReadsFrom (lift (m := m) φ) L := fun x y hxy =>
  h _ _ fun j hj _ => by
    simp only [get]
    split_ifs with hm
    · exact hxy ⟨j, hm⟩ hj
    · rfl

lemma band_comm (f g : BoolFun m) : band f g = band g f := by
  funext x; simp [band, Bool.and_comm]

/-- `size (f ∧ g) ≤ size f + size g` when `f` reads only positions below `L` and
`g` only positions from `L` on (word version of `size_band_le`). -/
lemma size_band_lift_le {φ ψ : Word → Bool} {L hi : ℕ} (hφ : ReadsIn φ 0 L) (hψ : ReadsIn ψ L hi) :
    size (band (lift (m := m) φ) (lift ψ)) ≤ size (lift (m := m) φ) + size (lift (m := m) ψ) :=
  size_band_le (readsBelow_lift hφ) (readsFrom_lift hψ)

end PfvAdders.BDD
