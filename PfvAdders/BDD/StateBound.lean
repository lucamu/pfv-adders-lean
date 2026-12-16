module

public import PfvAdders.BDD.Basic

@[expose] public section

/-!
# The state-counting lemma

This is the main tool for BDD size proofs.

Suppose that, at level `i`, every prefix cofactor `f|ρ` is `F (σ ρ)` for a
*state* `σ ρ` taken from a finite set `T`. Then the nodes labelled `xᵢ` are
among the functions `F s` that depend on `xᵢ`:

* `width_le_of_states`: `width f i ≤ #{s ∈ T | F s depends on xᵢ}`.
* `width_eq_of_states`: equality holds if every state in `T` whose function
  depends on `xᵢ` is reached by some `ρ`, and `F` is injective on those
  states.

A corollary: if every variable of `f` comes before every variable of `g`,
then `size (f ∧ g) ≤ size f + size g` (`size_band_le`).
-/

namespace PfvAdders.BDD

variable {m : ℕ}

section States

variable {S : Type*}

/-- The nodes labelled `xᵢ` are the functions `F s`, `s ∈ T`, reached by some
`ρ` and depending on `xᵢ`. -/
lemma filter_cofactors_eq_image (f : BoolFun m) (i : Fin m) (T : Finset S)
    (σ : (Fin m → Bool) → S) (F : S → BoolFun m)
    (hσ : ∀ ρ, σ ρ ∈ T) (hf : ∀ ρ, cofactor f i ρ = F (σ ρ))
    (hsurj : ∀ s ∈ T, DependsOn (F s) i → ∃ ρ, σ ρ = s) :
    (cofactors f i).filter (DependsOn · i) =
      (T.filter fun s => DependsOn (F s) i).image F := by
  ext g
  simp only [Finset.mem_filter, mem_cofactors, Finset.mem_image]
  constructor
  · rintro ⟨⟨ρ, rfl⟩, hdep⟩
    exact ⟨σ ρ, ⟨hσ ρ, by rwa [← hf]⟩, (hf ρ).symm⟩
  · rintro ⟨s, ⟨hs, hdep⟩, rfl⟩
    obtain ⟨ρ, rfl⟩ := hsurj s hs hdep
    exact ⟨⟨ρ, hf ρ⟩, hdep⟩

/-- Upper bound: at most one node per state whose function depends on `xᵢ`. -/
theorem width_le_of_states (f : BoolFun m) (i : Fin m) (T : Finset S)
    (σ : (Fin m → Bool) → S) (F : S → BoolFun m)
    (hσ : ∀ ρ, σ ρ ∈ T) (hf : ∀ ρ, cofactor f i ρ = F (σ ρ)) :
    width f i ≤ (T.filter fun s => DependsOn (F s) i).card := by
  calc width f i
      ≤ ((T.filter fun s => DependsOn (F s) i).image F).card := by
        apply Finset.card_le_card
        intro g
        simp only [Finset.mem_filter, mem_cofactors, Finset.mem_image]
        rintro ⟨⟨ρ, rfl⟩, hdep⟩
        exact ⟨σ ρ, ⟨hσ ρ, by rwa [← hf]⟩, (hf ρ).symm⟩
    _ ≤ _ := Finset.card_image_le

/-- Exact count: one node per reachable state whose function depends on `xᵢ`,
provided distinct such states give distinct functions. -/
theorem width_eq_of_states (f : BoolFun m) (i : Fin m) (T : Finset S)
    (σ : (Fin m → Bool) → S) (F : S → BoolFun m)
    (hσ : ∀ ρ, σ ρ ∈ T) (hf : ∀ ρ, cofactor f i ρ = F (σ ρ))
    (hsurj : ∀ s ∈ T, DependsOn (F s) i → ∃ ρ, σ ρ = s)
    (hinj : ∀ s ∈ T, ∀ s' ∈ T, DependsOn (F s) i → DependsOn (F s') i →
      F s = F s' → s = s') :
    width f i = (T.filter fun s => DependsOn (F s) i).card := by
  rw [width, filter_cofactors_eq_image f i T σ F hσ hf hsurj]
  apply Finset.card_image_of_injOn
  intro s hs s' hs' h
  simp only [Finset.coe_filter] at hs hs'
  exact hinj s hs.1 s' hs'.1 hs.2 hs'.2 h

end States

/-! ## Conjunction of functions on ordered disjoint blocks -/

/-- `f` reads only the variables below `L`. -/
def ReadsBelow (f : BoolFun m) (L : ℕ) : Prop :=
  ∀ x y : Fin m → Bool, (∀ j : Fin m, (j : ℕ) < L → x j = y j) → f x = f y

/-- `f` reads only the variables from `L` on. -/
def ReadsFrom (f : BoolFun m) (L : ℕ) : Prop :=
  ∀ x y : Fin m → Bool, (∀ j : Fin m, L ≤ (j : ℕ) → x j = y j) → f x = f y

/-- Conjunction. -/
def band (f g : BoolFun m) : BoolFun m := fun x => f x && g x

lemma not_dependsOn_of_readsBelow {f : BoolFun m} {L : ℕ} (hf : ReadsBelow f L)
    {i : Fin m} (hi : L ≤ i) : ¬ DependsOn f i := by
  rintro ⟨x, hx⟩
  apply hx (hf _ _ fun j hj => ?_)
  have : j ≠ i := by intro h; subst h; omega
  simp [Function.update_of_ne this]

lemma not_dependsOn_of_readsFrom {f : BoolFun m} {L : ℕ} (hf : ReadsFrom f L)
    {i : Fin m} (hi : (i : ℕ) < L) : ¬ DependsOn f i := by
  rintro ⟨x, hx⟩
  apply hx (hf _ _ fun j hj => ?_)
  have : j ≠ i := by intro h; subst h; omega
  simp [Function.update_of_ne this]

/-- If every variable of `f` precedes every variable of `g`, the BDD of
`f ∧ g` is no larger than the two BDDs together (hang `g` below the
`1`-terminal of `f`). -/
theorem size_band_le {f g : BoolFun m} {L : ℕ} (hf : ReadsBelow f L) (hg : ReadsFrom g L) :
    size (band f g) ≤ size f + size g := by
  rw [size, size, size, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : (i : ℕ) < L
  · -- Above the boundary: the cofactors are `f|ρ ∧ g`.
    have h := width_le_of_states (band f g) i (cofactors f i) (cofactor f i)
      (fun h => band h g) (fun ρ => Finset.mem_image_of_mem _ (Finset.mem_univ ρ))
      (fun ρ => by
        funext x
        simp only [cofactor, band]
        congr 1
        exact hg _ _ fun j hj => by simp [fixBelow_apply, show ¬ ((j : ℕ) < i) by omega])
    refine h.trans (le_trans ?_ (Nat.le_add_right _ _))
    apply Finset.card_le_card
    intro h' hh'
    simp only [Finset.mem_filter] at hh' ⊢
    refine ⟨hh'.1, ?_⟩
    obtain ⟨x, hx⟩ := hh'.2
    refine ⟨x, fun hc => hx ?_⟩
    have hgx : g (Function.update x i true) = g (Function.update x i false) :=
      hg _ _ fun j hj => by
        have : j ≠ i := by intro h; subst h; omega
        simp [Function.update_of_ne this]
    simp only [band, hc, hgx]
  · -- Below the boundary: `f` is decided, so the cofactor is `0` or `g|ρ`.
    replace hi : L ≤ (i : ℕ) := Nat.le_of_not_lt hi
    have h := width_le_of_states (band f g) i ((cofactors g i).image some ∪ {none})
      (fun ρ => if f (fixBelow i ρ ρ) then some (cofactor g i ρ) else none)
      (fun o => o.elim (const m false) id)
      (fun ρ => by split_ifs <;> simp [cofactors])
      (fun ρ => by
        have hfρ : ∀ x, f (fixBelow i ρ x) = f (fixBelow i ρ ρ) :=
          fun x => hf _ _ fun j hj => by simp [fixBelow_apply, show (j : ℕ) < i by omega]
        funext x
        simp only [cofactor, band, hfρ x]
        split_ifs with h0
        · simp only [h0, Bool.true_and]; rfl
        · simp [h0, const])
    refine h.trans (le_trans ?_ (Nat.le_add_left _ _))
    rw [Finset.filter_union, Finset.filter_image, Finset.card_union_of_disjoint]
    · rw [Finset.card_image_of_injective _ (Option.some_injective _)]
      have : (({none} : Finset (Option (BoolFun m))).filter
          fun s => DependsOn (s.elim (const m false) id) i) = ∅ := by
        rw [Finset.filter_singleton]
        split_ifs with h0
        · exact absurd h0 (not_dependsOn_const false i)
        · rfl
      rw [this, Finset.card_empty, add_zero, width]
      rfl
    · simp [Finset.disjoint_left]

end PfvAdders.BDD
