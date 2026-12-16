module

public import PfvAdders.BDD.StateBound

@[expose] public section

/-!
# Functions on words

Adder functions are easiest to write on *words* `ℕ → Bool`: position `j` is
variable `j`. `lift φ` turns a word function `φ` into a `BoolFun m` (positions
`≥ m` read as `false`). A prefix cofactor of `lift φ` at level `ℓ` is `φ`
applied to the word that takes positions `< ℓ` from `ρ` and the rest from `x`
(`lift_fixBelow`).

This file restates the state-counting lemma for lifted functions
(`widthAt_lift_eq_of_states`). Its hypotheses are then statements about words
only, with no `Fin m` arithmetic.
-/

namespace PfvAdders.BDD

variable {m : ℕ}

/-- Words: infinite bit sequences. -/
abbrev Word := ℕ → Bool

/-- Read an assignment as a word, `false` from position `m` on. -/
def get (x : Fin m → Bool) : Word := fun j => if h : j < m then x ⟨j, h⟩ else false

/-- The assignment given by the first `m` letters of a word. -/
def ofWord (w : Word) : Fin m → Bool := fun j => w j

/-- Positions below `ℓ` from `u`, the rest from `v`. -/
def splice (ℓ : ℕ) (u v : Word) : Word := fun j => if j < ℓ then u j else v j

/-- A word function as a Boolean function of `m` variables. -/
def lift (φ : Word → Bool) : BoolFun m := fun x => φ (get x)

/-- `φ` reads only the positions in `[lo, hi)`. -/
def ReadsIn {α : Type*} (φ : Word → α) (lo hi : ℕ) : Prop :=
  ∀ u v : Word, (∀ j, lo ≤ j → j < hi → u j = v j) → φ u = φ v

lemma ReadsIn.mono {α : Type*} {φ : Word → α} {lo hi lo' hi' : ℕ} (h : ReadsIn φ lo hi)
    (hlo : lo' ≤ lo) (hhi : hi ≤ hi') : ReadsIn φ lo' hi' :=
  fun u v huv => h u v fun j h1 h2 => huv j (by omega) (by omega)

lemma readsIn_const {α : Type*} (a : α) (lo hi : ℕ) : ReadsIn (fun _ : Word => a) lo hi :=
  fun _ _ _ => rfl

@[simp] lemma splice_apply (ℓ : ℕ) (u v : Word) (j : ℕ) :
    splice ℓ u v j = if j < ℓ then u j else v j := rfl

lemma splice_of_lt {ℓ j : ℕ} (h : j < ℓ) (u v : Word) : splice ℓ u v j = u j := by
  simp [h]

lemma splice_of_le {ℓ j : ℕ} (h : ℓ ≤ j) (u v : Word) : splice ℓ u v j = v j := by
  simp [Nat.not_lt.2 h]

lemma ReadsIn.update_eq {α : Type*} {φ : Word → α} {lo hi : ℕ} (h : ReadsIn φ lo hi)
    (w : Word) {j : ℕ} (hj : j < lo ∨ hi ≤ j) (b : Bool) : φ (Function.update w j b) = φ w :=
  h _ _ fun i h1 h2 => by rw [Function.update_of_ne (by omega)]

lemma ReadsIn.splice_left {α : Type*} {φ : Word → α} {lo hi ℓ : ℕ} (h : ReadsIn φ lo hi)
    (hℓ : hi ≤ ℓ) (u v : Word) : φ (splice ℓ u v) = φ u :=
  h _ _ fun _ _ hj => splice_of_lt (by omega) u v

lemma ReadsIn.splice_right {α : Type*} {φ : Word → α} {lo hi ℓ : ℕ} (h : ReadsIn φ lo hi)
    (hℓ : ℓ ≤ lo) (u v : Word) : φ (splice ℓ u v) = φ v :=
  h _ _ fun _ hj _ => splice_of_le (by omega) u v

lemma get_fixBelow (k : ℕ) (ρ x : Fin m → Bool) :
    get (fixBelow k ρ x) = splice k (get ρ) (get x) := by
  funext j
  simp only [get, fixBelow_apply, splice_apply]
  split_ifs <;> rfl

lemma get_update (x : Fin m → Bool) (i : Fin m) (b : Bool) :
    get (Function.update x i b) = Function.update (get x) i b := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [get]
  · simp only [get, Function.update_of_ne hj]
    split_ifs with h
    · rw [Function.update_of_ne]; intro h'; exact hj (by rw [← h'])
    · rfl

lemma get_ofWord_of_lt (w : Word) {j : ℕ} (hj : j < m) : get (ofWord (m := m) w) j = w j := by
  simp [get, ofWord, hj]

/-- A word function reading only positions below `m` sees an assignment
built from a word exactly as it sees the word. -/
lemma ReadsIn.apply_get_ofWord {α : Type*} {φ : Word → α} {lo : ℕ} (h : ReadsIn φ lo m)
    (w : Word) : φ (get (ofWord (m := m) w)) = φ w :=
  h _ _ fun _ _ hj => get_ofWord_of_lt w hj

lemma lift_fixBelow (φ : Word → Bool) (k : ℕ) (ρ x : Fin m → Bool) :
    lift φ (fixBelow k ρ x) = φ (splice k (get ρ) (get x)) := by
  simp [lift, get_fixBelow]

/-! ## Dependence of lifted functions -/

lemma dependsOn_lift_of {φ : Word → Bool} {lo : ℕ} (hφ : ReadsIn φ lo m) (i : Fin m) (w : Word)
    (hw : φ (Function.update w i true) ≠ φ (Function.update w i false)) :
    DependsOn (lift φ) i := by
  refine ⟨ofWord w, ?_⟩
  simp only [lift, get_update]
  have key : ∀ b, φ (Function.update (get (ofWord (m := m) w)) i b) = φ (Function.update w i b) :=
    fun b => hφ _ _ fun j _ hj => by
      by_cases hji : j = i
      · subst hji; simp
      · simp [Function.update_of_ne hji, get_ofWord_of_lt w hj]
  rwa [key, key]

lemma not_dependsOn_lift_of {φ : Word → Bool} (i : Fin m)
    (h : ∀ w b, φ (Function.update w i b) = φ w) : ¬ DependsOn (lift φ) i := by
  rintro ⟨x, hx⟩
  simp only [lift, get_update, h] at hx
  exact hx rfl

lemma not_dependsOn_lift_of_readsIn {φ : Word → Bool} {lo hi : ℕ} (hφ : ReadsIn φ lo hi)
    (i : Fin m) (hi' : (i : ℕ) < lo ∨ hi ≤ i) : ¬ DependsOn (lift φ) i :=
  not_dependsOn_lift_of i fun w b => hφ _ _ fun j h1 h2 => by
    have : j ≠ (i : ℕ) := by omega
    simp [Function.update_of_ne this]

lemma lift_ne_of {φ ψ : Word → Bool} {lo : ℕ} (hφ : ReadsIn φ lo m) (hψ : ReadsIn ψ lo m)
    (w : Word) (h : φ w ≠ ψ w) : lift (m := m) φ ≠ lift ψ := by
  intro heq
  apply h
  have := congrFun heq (ofWord w)
  simpa only [lift, hφ.apply_get_ofWord, hψ.apply_get_ofWord] using this

/-- No node is labelled by a position the word function does not read. -/
lemma widthAt_lift_eq_zero {φ : Word → Bool} {lo hi : ℕ} (hφ : ReadsIn φ lo hi) {ℓ : ℕ}
    (hℓ : ℓ < lo ∨ hi ≤ ℓ) : widthAt (lift (m := m) φ) ℓ = 0 := by
  unfold widthAt
  split_ifs with h
  · exact width_eq_zero_of_not_dependsOn (not_dependsOn_lift_of_readsIn hφ ⟨ℓ, h⟩ hℓ)
  · rfl

/-- Level `0`: nothing is fixed, so there is one node iff `x₀` is read. -/
lemma widthAt_lift_zero {φ : Word → Bool} {lo : ℕ} (hφ : ReadsIn φ lo m) (hm : 0 < m) (w : Word)
    (hw : φ (Function.update w 0 true) ≠ φ (Function.update w 0 false)) :
    widthAt (lift (m := m) φ) 0 = 1 := by
  rw [widthAt_of_lt _ hm, width_eq_ite_of_ignores_below]
  · simp [dependsOn_lift_of hφ ⟨0, hm⟩ w hw]
  · intro ρ x
    have : fixBelow 0 ρ x = x := by funext j; simp
    rw [this]

/-! ## The state-counting lemma on words -/

/-- Exact width of a lifted word function from a state description.

At level `ℓ`, the word `splice ℓ u v` (prefix `u`, rest `v`) is mapped by `φ`
to `Φ (ψ u) v`. The state `ψ u` lies in `T`, and `ψ` reads only `[0, m)`.
Every state whose function depends on `xℓ` is reached. Each `Φ s` reads only
positions in `[0, m)`. -/
theorem widthAt_lift_eq_of_states {S : Type*} (φ : Word → Bool) {ℓ : ℕ}
    (hℓ : ℓ < m) (T : Finset S) (ψ : Word → S) (Φ : S → Word → Bool)
    (hψ : ∀ u, ψ u ∈ T) (hψloc : ReadsIn ψ 0 m)
    (hsplit : ∀ u v, φ (splice ℓ u v) = Φ (ψ u) v)
    (hreach : ∀ s ∈ T, DependsOn (lift (m := m) (Φ s)) ⟨ℓ, hℓ⟩ → ∃ u, ψ u = s)
    (hΦloc : ∀ s ∈ T, ReadsIn (Φ s) 0 m)
    (hinj : ∀ s ∈ T, ∀ s' ∈ T, DependsOn (lift (m := m) (Φ s)) ⟨ℓ, hℓ⟩ →
      DependsOn (lift (m := m) (Φ s')) ⟨ℓ, hℓ⟩ → s ≠ s' → ∃ w, Φ s w ≠ Φ s' w) :
    widthAt (lift (m := m) φ) ℓ =
      (T.filter fun s => DependsOn (lift (m := m) (Φ s)) ⟨ℓ, hℓ⟩).card := by
  rw [widthAt_of_lt _ hℓ]
  apply width_eq_of_states _ _ T (fun ρ => ψ (get ρ)) (fun s => lift (Φ s))
  · exact fun ρ => hψ _
  · intro ρ
    funext x
    simp only [cofactor, lift, get_fixBelow, hsplit]
  · intro s hs hd
    obtain ⟨u, rfl⟩ := hreach s hs hd
    exact ⟨ofWord u, hψloc.apply_get_ofWord u⟩
  · intro s hs s' hs' hd hd' heq
    by_contra hne
    obtain ⟨w, hw⟩ := hinj s hs s' hs' hd hd' hne
    exact lift_ne_of (hΦloc s hs) (hΦloc s' hs') w hw heq

end PfvAdders.BDD
