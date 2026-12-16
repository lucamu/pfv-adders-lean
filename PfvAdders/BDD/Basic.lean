module

public import Mathlib

@[expose] public section

/-!
# Semantic ROBDD size

We never build BDDs as pointer structures.
A Boolean function on `m` variables is an ordinary Lean function, and the
variable order is the index order `0 < 1 < ⋯ < m-1`.

The reduced ordered BDD of `f` has one node labelled `xᵢ` for every distinct
subfunction `f|ρ`, where `ρ` fixes `x₀ … x_{i-1}`, provided `f|ρ` really
depends on `xᵢ` (Sieling–Wegener). So the number of internal nodes is
determined by the function alone, and we take that as the definition:

* `cofactor f k ρ` is `f` with the variables below `k` fixed to their values
  in `ρ`. It is still a function on all `m` variables; the fixed ones are
  ignored. Two cofactors are equal exactly when they are equal as functions.
* `width f i` is the number of nodes labelled `xᵢ`.
* `size f` is the number of internal nodes. The two terminals are *not*
  counted.
-/

namespace PfvAdders.BDD

/-- Boolean functions of `m` variables. The variable order is the index order. -/
abbrev BoolFun (m : ℕ) := (Fin m → Bool) → Bool

variable {m : ℕ}

/-- The assignment that agrees with `ρ` below `k` and with `x` from `k` on. -/
def fixBelow (k : ℕ) (ρ x : Fin m → Bool) : Fin m → Bool :=
  fun j => if (j : ℕ) < k then ρ j else x j

/-- The prefix cofactor: fix the variables below `k` to their values in `ρ`.
Only the values of `ρ` below `k` matter. -/
def cofactor (f : BoolFun m) (k : ℕ) (ρ : Fin m → Bool) : BoolFun m :=
  fun x => f (fixBelow k ρ x)

/-- `f` essentially depends on the variable `i`. -/
def DependsOn (f : BoolFun m) (i : Fin m) : Prop :=
  ∃ x, f (Function.update x i true) ≠ f (Function.update x i false)

instance (f : BoolFun m) (i : Fin m) : Decidable (DependsOn f i) := by
  unfold DependsOn; infer_instance

/-- All prefix cofactors at level `k`. -/
def cofactors (f : BoolFun m) (k : ℕ) : Finset (BoolFun m) :=
  Finset.univ.image (cofactor f k)

/-- Number of ROBDD nodes labelled `xᵢ`: the distinct prefix cofactors at
level `i` that depend on `xᵢ`. -/
def width (f : BoolFun m) (i : Fin m) : ℕ :=
  ((cofactors f i).filter (DependsOn · i)).card

/-- Number of internal ROBDD nodes (terminals not counted). -/
def size (f : BoolFun m) : ℕ :=
  ∑ i, width f i

/-! ## Basic lemmas -/

@[simp] lemma fixBelow_apply (k : ℕ) (ρ x : Fin m → Bool) (j : Fin m) :
    fixBelow k ρ x j = if (j : ℕ) < k then ρ j else x j := rfl

lemma fixBelow_fixBelow {k k' : ℕ} (h : k ≤ k') (ρ ρ' x : Fin m → Bool) :
    fixBelow k ρ (fixBelow k' ρ' x) = fixBelow k' (fixBelow k ρ ρ') x := by
  funext j
  simp only [fixBelow_apply]
  split_ifs <;> first | rfl | omega

/-- Cofactoring twice: first below `k`, then below `k' ≥ k`, is one cofactor
below `k'`. -/
lemma cofactor_cofactor (f : BoolFun m) {k k' : ℕ} (h : k ≤ k') (ρ ρ' : Fin m → Bool) :
    cofactor (cofactor f k ρ) k' ρ' = cofactor f k' (fixBelow k ρ ρ') := by
  funext x
  simp only [cofactor, fixBelow_fixBelow h]

lemma fixBelow_update {k : ℕ} {i : Fin m} (hi : k ≤ i) (ρ x : Fin m → Bool) (b : Bool) :
    fixBelow k ρ (Function.update x i b) = Function.update (fixBelow k ρ x) i b := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [fixBelow_apply, show ¬ ((j : ℕ) < k) by omega]
  · simp [fixBelow_apply, Function.update_of_ne hj]

/-- A cofactor at level `i` can only depend on `xᵢ` if `f` does. -/
lemma dependsOn_of_dependsOn_cofactor {f : BoolFun m} {i : Fin m} {ρ : Fin m → Bool}
    (h : DependsOn (cofactor f i ρ) i) : DependsOn f i := by
  obtain ⟨x, hx⟩ := h
  refine ⟨fixBelow i ρ x, ?_⟩
  simpa [cofactor, fixBelow_update le_rfl] using hx

lemma mem_cofactors {f g : BoolFun m} {k : ℕ} :
    g ∈ cofactors f k ↔ ∃ ρ, cofactor f k ρ = g := by
  simp [cofactors]

/-- No node is labelled by a variable the function does not depend on. -/
lemma width_eq_zero_of_not_dependsOn {f : BoolFun m} {i : Fin m} (h : ¬ DependsOn f i) :
    width f i = 0 := by
  rw [width, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro g hg hdep
  obtain ⟨ρ, rfl⟩ := mem_cofactors.1 hg
  exact h (dependsOn_of_dependsOn_cofactor hdep)

/-- If `f` ignores every variable below `i`, its only cofactor at level `i` is
`f` itself. -/
lemma cofactors_eq_singleton {f : BoolFun m} {i : ℕ}
    (h : ∀ ρ x, f (fixBelow i ρ x) = f x) : cofactors f i = {f} := by
  ext g
  simp only [mem_cofactors, Finset.mem_singleton]
  constructor
  · rintro ⟨ρ, rfl⟩; funext x; exact h ρ x
  · rintro rfl; exact ⟨fun _ => false, funext fun x => h _ x⟩

lemma width_eq_ite_of_ignores_below {f : BoolFun m} {i : Fin m}
    (h : ∀ ρ x, f (fixBelow i ρ x) = f x) :
    width f i = if DependsOn f i then 1 else 0 := by
  rw [width, cofactors_eq_singleton h, Finset.filter_singleton]
  split_ifs <;> rfl

/-! ## Small examples -/

/-- The constant function. -/
def const (m : ℕ) (b : Bool) : BoolFun m := fun _ => b

/-- The projection onto variable `i`. -/
def var (i : Fin m) : BoolFun m := fun x => x i

lemma not_dependsOn_const (b : Bool) (i : Fin m) : ¬ DependsOn (const m b) i := by
  simp [DependsOn, const]

@[simp] lemma size_const (b : Bool) : size (const m b) = 0 := by
  simp [size, width_eq_zero_of_not_dependsOn (not_dependsOn_const b _)]

lemma dependsOn_var_iff (i j : Fin m) : DependsOn (var i) j ↔ i = j := by
  constructor
  · rintro ⟨x, hx⟩
    by_contra hne
    simp [var, Function.update_of_ne hne] at hx
  · rintro rfl
    exact ⟨fun _ => false, by simp [var]⟩

@[simp] lemma size_var (i : Fin m) : size (var i) = 1 := by
  rw [size, Finset.sum_eq_single i]
  · rw [width_eq_ite_of_ignores_below]
    · simp [dependsOn_var_iff]
    · intro ρ x; simp [var]
  · intro j _ hj
    exact width_eq_zero_of_not_dependsOn (by rw [dependsOn_var_iff]; exact Ne.symm hj)
  · simp

/-- Negation. -/
def bnot (f : BoolFun m) : BoolFun m := fun x => !f x

lemma cofactor_bnot (f : BoolFun m) (k : ℕ) (ρ : Fin m → Bool) :
    cofactor (bnot f) k ρ = bnot (cofactor f k ρ) := rfl

@[simp] lemma dependsOn_bnot {f : BoolFun m} {i : Fin m} :
    DependsOn (bnot f) i ↔ DependsOn f i := by
  simp [DependsOn, bnot]

lemma bnot_injective : Function.Injective (bnot : BoolFun m → BoolFun m) := by
  intro f g h
  funext x
  simpa [bnot] using congrFun h x

lemma cofactors_bnot (f : BoolFun m) (k : ℕ) :
    cofactors (bnot f) k = (cofactors f k).image bnot := by
  simp only [cofactors, Finset.image_image]; rfl

/-- Negation does not change the BDD size (swap the terminals). -/
@[simp] lemma size_bnot (f : BoolFun m) : size (bnot f) = size f := by
  unfold size width
  congr 1; funext i
  rw [cofactors_bnot, Finset.filter_image,
    Finset.card_image_of_injective _ bnot_injective]
  congr 1
  ext g; simp

/-! ## Summing over levels as natural numbers -/

/-- `width` with a natural-number level; `0` outside `[0, m)`. -/
def widthAt (f : BoolFun m) (ℓ : ℕ) : ℕ :=
  if h : ℓ < m then width f ⟨ℓ, h⟩ else 0

lemma widthAt_of_lt (f : BoolFun m) {ℓ : ℕ} (h : ℓ < m) : widthAt f ℓ = width f ⟨ℓ, h⟩ := by
  simp [widthAt, h]

lemma size_eq_sum_range (f : BoolFun m) : size f = ∑ ℓ ∈ Finset.range m, widthAt f ℓ := by
  rw [size, ← Fin.sum_univ_eq_sum_range]
  simp [widthAt]

end PfvAdders.BDD
