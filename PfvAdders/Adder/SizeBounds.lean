module

public import PfvAdders.Adder.Steps

@[expose] public section

/-!
# Exact BDD sizes of the adder functions (PolyAdd Theorem 1 and Lemma 1)

We count internal nodes. The variable
order is `cin, a₀, b₀, a₁, b₁, …`.

We prove exact sizes for three families, for every carry-in source:

| function | carry-in `cin` | constant carry-in |
|---|---|---|
| carry out of bits `l … l+L` (`carryW src l (L+1)`) | `3L + 4` | `3L + 2` |
| sum bit `l+t` (`sumW src l t`) | `3t + 5` | `3t + 3` |
| propagate over `l … l+L` (`propW l (L+1)`) | `3L + 3` | |

The variable carry-in `cin` is only used with `l = 0`.

Special cases:
* **PolyAdd Thm. 1**: `|sᵢ| = 3i + 5` and `|cᵢ| = 3i + 4`. The paper's `3i+7` and `3i+6`
  also count the two terminals.
* **PolyAdd Lemma 1**: `|p_{j,i}| = 3(j-i+1)` and `|g_{j,i}| = 3(j-i)+2`, without terminals,
  as in PolyAdd.
-/

namespace PfvAdders.Adder

open BDD

/-! ## Summation helpers -/

lemma sum_range_two_mul_add_one (f : ℕ → ℕ) (n : ℕ) :
    ∑ ℓ ∈ Finset.range (2 * n + 1), f ℓ =
      f 0 + ∑ k ∈ Finset.range n, (f (2 * k + 1) + f (2 * k + 2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

/-- A sum that vanishes outside the window `[l, l+L)`. -/
lemma sum_window (W : ℕ → ℕ) {n l L : ℕ} (h : l + L ≤ n)
    (h0 : ∀ k, k < l → W k = 0) (h1 : ∀ k, l + L ≤ k → W k = 0) :
    ∑ k ∈ Finset.range n, W k = ∑ t ∈ Finset.range L, W (l + t) := by
  rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le l) (show l ≤ n by omega),
    ← Finset.sum_Ico_consecutive _ (show l ≤ l + L by omega) h,
    Finset.sum_eq_zero (fun k hk => h0 k (Finset.mem_Ico.1 hk).2),
    Finset.sum_eq_zero (s := Finset.Ico (l + L) n) (fun k hk => h1 k (Finset.mem_Ico.1 hk).1),
    Finset.sum_Ico_eq_sum_range]
  simp

/-- The size of a function of an `n`-bit adder, summed bit by bit:
`cin`, then `aₖ` and `bₖ` for each bit `k`. -/
lemma size_eq_bits (n : ℕ) (f : BoolFun (2 * n + 1)) :
    size f =
      widthAt f 0 + ∑ k ∈ Finset.range n, (widthAt f (2 * k + 1) + widthAt f (2 * k + 2)) := by
  rw [size_eq_sum_range, sum_range_two_mul_add_one]

/-! ## Carry-in sources -/

/-- The carries a source can deliver into the lowest bit. -/
def CarryIn.vals : CarryIn → Finset Bool
  | .var => Finset.univ
  | .const b => {b}

/-- BDD nodes on the `cin` level: `1` for the variable, `0` for a constant. -/
def CarryIn.cinNodes : CarryIn → ℕ
  | .var => 1
  | .const _ => 0

/-- The first position a carry chain from bit `l` reads. -/
def CarryIn.lo : CarryIn → ℕ → ℕ
  | .var, _ => 0
  | .const _, l => 2 * l + 1

/-- The variable carry-in is only used at the lowest bit. -/
def CarryIn.Valid (src : CarryIn) (l : ℕ) : Prop := src = .var → l = 0

lemma CarryIn.lo_le (src : CarryIn) (l : ℕ) : src.lo l ≤ 2 * l + 1 := by
  cases src <;> simp [CarryIn.lo]

lemma CarryIn.lo_eq_zero_or (src : CarryIn) {l : ℕ} (h : src.Valid l) :
    src.lo l = 2 * l + 1 ∨ l = 0 := by
  cases src
  · exact Or.inr (h rfl)
  · exact Or.inl rfl

/-- The carry after bits `l … l+j-1` reads `cin` (if it is the source) and the
bits of the range. -/
lemma readsIn_carryChain (src : CarryIn) (l j : ℕ) :
    ReadsIn (fun w => carryFrom w (src.val w) l j) (src.lo l) (2 * (l + j) + 1) := by
  intro u v huv
  cases src with
  | var =>
    simp only [CarryIn.val]
    rw [huv 0 le_rfl (by omega)]
    exact carryFrom_congr _ _ _ fun i h1 h2 => huv i (by simp [CarryIn.lo]) h2
  | const b => exact carryFrom_congr _ _ _ fun i h1 h2 => huv i h1 h2

/-- The values the carry into bit `l+j` can take. -/
def chainVals (src : CarryIn) (j : ℕ) : Finset Bool := if j = 0 then src.vals else Finset.univ

lemma chainVals_card (src : CarryIn) (j : ℕ) :
    (chainVals src j).card = if j = 0 then src.vals.card else 2 := by
  unfold chainVals; split_ifs <;> rfl

lemma carryChain_mem (src : CarryIn) (l j : ℕ) (u : Word) :
    carryFrom u (src.val u) l j ∈ chainVals src j := by
  unfold chainVals
  split_ifs with h
  · subst h; cases src <;> simp [CarryIn.vals, CarryIn.val]
  · exact Finset.mem_univ _

lemma carryChain_reach (src : CarryIn) (l j : ℕ) (c : Bool) (hc : c ∈ chainVals src j) :
    ∃ u, carryFrom u (src.val u) l j = c := by
  refine ⟨fun _ => c, ?_⟩
  unfold chainVals at hc
  split_ifs at hc with h
  · subst h; cases src <;> simp_all [CarryIn.vals, CarryIn.val]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
    exact carryFrom_const_word c _ l j

/-- Split a carry chain after bit `k`. -/
lemma carryFrom_split_at (w : Word) (s : Bool) {l j k : ℕ} (hlk : l ≤ k) (hk : k < l + j) :
    carryFrom w s l j =
      carryFrom w (maj (aw w k) (bw w k) (carryFrom w s l (k - l))) (k + 1) (l + j - (k + 1)) := by
  conv_lhs => rw [show j = (k - l) + (1 + (l + j - (k + 1))) by omega]
  rw [carryFrom_add, Nat.add_comm 1, carryFrom_succ, show l + (k - l) = k by omega]

/-- Every bit of a carry chain is a `CarryStep`. -/
lemma carryStep_chain {n : ℕ} (src : CarryIn) {l k : ℕ} (hlk : l ≤ k) (hk : k < n)
    (φ : Word → Bool) (T : Bool → Word → Bool)
    (hT_loc : ∀ c, ReadsIn (T c) (2 * k + 3) (2 * n + 1)) (hT : ∃ v, T true v ≠ T false v)
    (hφ : ∀ w, φ w = T (maj (aw w k) (bw w k) (carryFrom w (src.val w) l (k - l))) w) :
    CarryStep (2 * n + 1) φ k (fun w => carryFrom w (src.val w) l (k - l)) T where
  lt := by omega
  pre_loc := (readsIn_carryChain src l (k - l)).mono (Nat.zero_le _) (by omega)
  T_loc := hT_loc
  T_sens := hT
  eq := hφ

/-- Nodes on the two levels of a bit `k` inside a carry chain from bit `l`. -/
lemma widthAt_carryStep_chain {n : ℕ} (src : CarryIn) {l k : ℕ} (hlk : l ≤ k) (hk : k < n)
    (φ : Word → Bool) (T : Bool → Word → Bool)
    (hT_loc : ∀ c, ReadsIn (T c) (2 * k + 3) (2 * n + 1)) (hT : ∃ v, T true v ≠ T false v)
    (hφ : ∀ w, φ w = T (maj (aw w k) (bw w k) (carryFrom w (src.val w) l (k - l))) w) :
    widthAt (lift (m := 2 * n + 1) φ) (2 * k + 1) + widthAt (lift (m := 2 * n + 1) φ) (2 * k + 2)
      = (if k = l then src.vals.card else 2) + 1 := by
  have h := carryStep_chain src hlk hk φ T hT_loc hT hφ
  rw [h.widthAt_a (chainVals src (k - l)) (carryChain_mem src l _) (carryChain_reach src l _),
    h.widthAt_b, chainVals_card]
  congr 2
  simp only [Nat.sub_eq_zero_iff_le]
  apply propext
  omega

/-- No nodes on the levels of a bit outside the positions `[lo, hi)` read. -/
lemma widthAt_bit_eq_zero {n : ℕ} {φ : Word → Bool} {lo hi : ℕ} (hφ : ReadsIn φ lo hi) {k : ℕ}
    (hk : 2 * k + 2 < lo ∨ hi ≤ 2 * k + 1) :
    widthAt (lift (m := 2 * n + 1) φ) (2 * k + 1) + widthAt (lift (m := 2 * n + 1) φ) (2 * k + 2)
      = 0 := by
  rw [widthAt_lift_eq_zero hφ (by omega), widthAt_lift_eq_zero hφ (by omega)]

/-- The `cin` level: one node for a variable carry-in. -/
lemma widthAt_zero_chain {n : ℕ} (src : CarryIn) (l : ℕ) (φ : Word → Bool) {hi : ℕ}
    (hφ : ReadsIn φ (src.lo l) hi) (hhi : hi ≤ 2 * n + 1)
    (hw : src = .var → φ (Function.update propWord 0 true) ≠ φ (Function.update propWord 0 false)) :
    widthAt (lift (m := 2 * n + 1) φ) 0 = src.cinNodes := by
  cases src with
  | var => exact widthAt_lift_zero (hφ.mono le_rfl hhi) (by omega) propWord (hw rfl)
  | const b => exact widthAt_lift_eq_zero hφ (Or.inl (by simp [CarryIn.lo]))

/-- Changing `cin` in the all-propagate word changes the carry out of `[0, j)`. -/
lemma carryFrom_update_propWord (b : Bool) (k j : ℕ) :
    carryFrom (Function.update propWord 0 b) b k j = b := by
  rw [carryFrom_congr (v := propWord) b k j fun i h1 _ => by
    rw [Function.update_of_ne (by omega)]]
  simp

/-! ## Carry family -/

/-- Exact size of the carry out of bits `l … l+L`. -/
theorem size_carryW (n : ℕ) (src : CarryIn) {l L : ℕ} (hsrc : src.Valid l) (hn : l + L < n) :
    size (lift (m := 2 * n + 1) (carryW src l (L + 1))) =
      src.cinNodes + src.vals.card + 3 * L + 1 := by
  have hread : ReadsIn (carryW src l (L + 1)) (src.lo l) (2 * (l + (L + 1)) + 1) :=
    readsIn_carryChain src l (L + 1)
  rw [size_eq_bits,
    widthAt_zero_chain src l _ hread (by omega) (fun h => by
      subst h; simp [carryW, CarryIn.val, carryFrom_update_propWord]),
    sum_window _ (show l + (L + 1) ≤ n by omega)
      (fun k hk => widthAt_bit_eq_zero hread (by
        rcases src.lo_eq_zero_or hsrc with h | h <;> rw [h] <;> omega))
      (fun k hk => widthAt_bit_eq_zero hread (by omega))]
  have hbit : ∀ t ∈ Finset.range (L + 1),
      widthAt (lift (m := 2 * n + 1) (carryW src l (L + 1))) (2 * (l + t) + 1) +
        widthAt (lift (m := 2 * n + 1) (carryW src l (L + 1))) (2 * (l + t) + 2) =
      (if t = 0 then src.vals.card else 2) + 1 := by
    intro t ht
    rw [Finset.mem_range] at ht
    rw [widthAt_carryStep_chain src (l := l) (k := l + t) (by omega) (by omega)
      (carryW src l (L + 1)) (fun c v => carryFrom v c (l + t + 1) (l + (L + 1) - (l + t + 1)))
      (fun c => (readsIn_carryFrom c _ _).mono (by omega) (by omega))
      ⟨propWord, by simp⟩
      (fun w => carryFrom_split_at (k := l + t) w _ (by omega) (by omega))]
    simp
  rw [Finset.sum_congr rfl hbit, Finset.sum_range_succ']
  simp
  ring

/-- Exact size of the sum bit `l+t`. -/
theorem size_sumW (n : ℕ) (src : CarryIn) {l t : ℕ} (hsrc : src.Valid l) (hn : l + t < n) :
    size (lift (m := 2 * n + 1) (sumW src l t)) = src.cinNodes + src.vals.card + 3 * t + 2 := by
  have hread : ReadsIn (sumW src l t) (src.lo l) (2 * (l + t) + 3) := by
    intro u v huv
    simp only [sumW, sumBit, aw, bw]
    rw [huv _ (by have := src.lo_le l; omega) (by omega),
      huv _ (by have := src.lo_le l; omega) (by omega)]
    congr 1
    exact readsIn_carryChain src l t u v fun i h1 h2 => huv i h1 (by omega)
  rw [size_eq_bits,
    widthAt_zero_chain src l _ hread (by omega) (fun h => by
      subst h
      simp only [sumW, sumBit, CarryIn.val, Function.update_self, carryFrom_update_propWord]
      simp [xor3]),
    sum_window _ (show l + (t + 1) ≤ n by omega)
      (fun k hk => widthAt_bit_eq_zero hread (by
        rcases src.lo_eq_zero_or hsrc with h | h <;> rw [h] <;> omega))
      (fun k hk => widthAt_bit_eq_zero hread (by omega)),
    Finset.sum_range_succ]
  -- The last bit `l+t`.
  have hlast : SumLast (2 * n + 1) (sumW src l t) (l + t) (fun w => carryFrom w (src.val w) l t) :=
    { lt := by omega
      pre_loc := (readsIn_carryChain src l t).mono (Nat.zero_le _) le_rfl
      eq := fun w => rfl }
  rw [hlast.widthAt_a (chainVals src t) (carryChain_mem src l t) (carryChain_reach src l t),
    show 2 * (l + t) + 2 = 2 * (l + t) + 2 from rfl, hlast.widthAt_b, chainVals_card]
  -- The bits below the last one.
  have hbit : ∀ s ∈ Finset.range t,
      widthAt (lift (m := 2 * n + 1) (sumW src l t)) (2 * (l + s) + 1) +
        widthAt (lift (m := 2 * n + 1) (sumW src l t)) (2 * (l + s) + 2) =
      (if s = 0 then src.vals.card else 2) + 1 := by
    intro s hs
    rw [Finset.mem_range] at hs
    rw [widthAt_carryStep_chain src (l := l) (k := l + s) (by omega) (by omega) _
      (fun c v => xor3 (aw v (l + t)) (bw v (l + t))
        (carryFrom v c (l + s + 1) (l + t - (l + s + 1))))
      (fun c u v huv => by
        simp only [aw, bw]
        rw [huv _ (by omega) (by omega), huv _ (by omega) (by omega),
          carryFrom_congr _ _ _ fun i h1 h2 => huv i (by omega) (by omega)])
      ⟨propWord, by simp [xor3]⟩
      (fun w => by
        simp only [sumW, sumBit]
        rw [carryFrom_split_at (k := l + s) w _ (by omega) (by omega)])]
    simp
  rw [Finset.sum_congr rfl hbit]
  cases t with
  | zero => simp; omega
  | succ t =>
    rw [Finset.sum_range_succ']
    simp
    ring

/-! ## Propagate family -/

/-- Exact size of "all bits `l … l+L` propagate". -/
theorem size_propW (n : ℕ) {l L : ℕ} (hn : l + L < n) :
    size (lift (m := 2 * n + 1) (propW l (L + 1))) = 3 * L + 3 := by
  have hread : ReadsIn (propW l (L + 1)) (2 * l + 1) (2 * (l + (L + 1)) + 1) :=
    readsIn_propFrom l (L + 1)
  rw [size_eq_bits, widthAt_lift_eq_zero hread (Or.inl (by omega)),
    sum_window _ (show l + (L + 1) ≤ n by omega)
      (fun k hk => widthAt_bit_eq_zero hread (by omega))
      (fun k hk => widthAt_bit_eq_zero hread (by omega))]
  have hbit : ∀ t ∈ Finset.range (L + 1),
      widthAt (lift (m := 2 * n + 1) (propW l (L + 1))) (2 * (l + t) + 1) +
        widthAt (lift (m := 2 * n + 1) (propW l (L + 1))) (2 * (l + t) + 2) = 3 := by
    intro t ht
    rw [Finset.mem_range] at ht
    have h : AndStep (2 * n + 1) (propW l (L + 1)) (l + t) (fun w => propFrom w l t)
        (fun w => propFrom w (l + t + 1) (L - t)) :=
      { lt := by omega
        pre_loc := (readsIn_propFrom l t).mono (Nat.zero_le _) (by omega)
        pre_sat := ⟨propWord, by simp⟩
        T_loc := (readsIn_propFrom _ _).mono (by omega) (by omega)
        T_sat := ⟨propWord, by simp⟩
        eq := fun w => by
          simp only [propW]
          rw [show L + 1 = t + ((L - t) + 1) by omega, propFrom_add, propFrom_succ] }
    rw [h.widthAt_a, h.widthAt_b]
  rw [Finset.sum_congr rfl hbit]
  simp
  ring

/-! ## The paper's statements -/

/-- **PolyAdd Thm. 1, sum bits.** `|BDD(sᵢ)| = 3i + 5` internal nodes. -/
theorem size_sum {n i : ℕ} (hi : i < n) : size (sum n i) = 3 * i + 5 := by
  have := size_sumW n .var (l := 0) (t := i) (fun _ => rfl) (by omega)
  simp only [CarryIn.cinNodes, CarryIn.vals, Finset.card_univ, Fintype.card_bool] at this
  rw [sum, this]; ring

/-- **PolyAdd Thm. 1, carries.** `|BDD(cᵢ)| = 3i + 4` internal nodes. -/
theorem size_carry {n i : ℕ} (hi : i < n) : size (carry n i) = 3 * i + 4 := by
  have := size_carryW n .var (l := 0) (L := i) (fun _ => rfl) (by omega)
  simp only [CarryIn.cinNodes, CarryIn.vals, Finset.card_univ, Fintype.card_bool] at this
  rw [carry, this]; ring

/-- **PolyAdd Lemma 1, propagate.** `|BDD(p_{j,i})| = 3(j - i + 1)` for `i ≤ j < n`. -/
theorem size_prop {n i j : ℕ} (hij : i ≤ j) (hj : j < n) :
    size (prop n j i) = 3 * (j - i + 1) := by
  have := size_propW n (l := i) (L := j - i) (by omega)
  rw [prop, show j + 1 - i = j - i + 1 by omega, this]; ring

/-- **PolyAdd Lemma 1, generate.** `|BDD(g_{j,i})| = 3(j - i) + 2` for `i ≤ j < n`. -/
theorem size_gen {n i j : ℕ} (hij : i ≤ j) (hj : j < n) :
    size (gen n j i) = 3 * (j - i) + 2 := by
  have := size_carryW n (.const false) (l := i) (L := j - i) (fun h => by cases h) (by omega)
  simp only [CarryIn.cinNodes, CarryIn.vals, Finset.card_singleton] at this
  rw [gen, show j + 1 - i = j - i + 1 by omega, this]; ring

end PfvAdders.Adder
