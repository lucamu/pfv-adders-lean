module

public import PfvAdders.Adder.Spec

@[expose] public section

/-!
# Node counts at one bit position

Every adder function reads its input left to right. At bit `k` (variables
`aₖ` at `2k+1` and `bₖ` at `2k+2`) it has one of three shapes. For each
shape we count the nodes on the two levels of bit `k`, using the
state-counting lemma.

* `CarryStep`: a carry `pre` comes in from the lower bits, bit `k` applies the
  full adder carry, and the result is passed on to `T`. This gives `|R|` nodes
  on the `aₖ` level, where `R` is the set of reachable carries, and `1` node
  on the `bₖ` level. (`R` has `2` carries in general, `1` when the carry into
  `k` is a constant.)
* `SumLast`: bit `k` outputs `aₖ ⊕ bₖ ⊕ pre`. This gives `|R|` and `2`
  nodes.
* `AndStep`: `pre ∧ (aₖ ≠ bₖ) ∧ T`, a chain of propagate conditions. This
  gives `1` and `2` nodes.
-/

namespace PfvAdders.Adder

open BDD

variable {m : ℕ}

/-! ## Carry step -/

/-- `φ` passes the carry `maj(aₖ, bₖ, pre)` to `T`. The carry `pre` reads only
the variables below `aₖ`. `T` reads only variables above `bₖ` and depends on
its carry argument. -/
structure CarryStep (m : ℕ) (φ : Word → Bool) (k : ℕ) (pre : Word → Bool)
    (T : Bool → Word → Bool) : Prop where
  lt : 2 * k + 2 < m
  pre_loc : ReadsIn pre 0 (2 * k + 1)
  T_loc : ∀ c, ReadsIn (T c) (2 * k + 3) m
  T_sens : ∃ v, T true v ≠ T false v
  eq : ∀ w, φ w = T (maj (aw w k) (bw w k) (pre w)) w

namespace CarryStep

variable {φ : Word → Bool} {k : ℕ} {pre : Word → Bool} {T : Bool → Word → Bool}

/-- `aₖ` level: one node per reachable carry into bit `k`. -/
theorem widthAt_a (h : CarryStep m φ k pre T) (R : Finset Bool)
    (hR : ∀ u, pre u ∈ R) (hR' : ∀ c ∈ R, ∃ u, pre u = c) :
    widthAt (lift (m := m) φ) (2 * k + 1) = R.card := by
  obtain ⟨v0, hv0⟩ := h.T_sens
  have hlt := h.lt
  let Φ : Bool → Word → Bool := fun c v => T (maj (v (2 * k + 1)) (v (2 * k + 2)) c) v
  have hloc : ∀ c, ReadsIn (Φ c) 0 m := by
    intro c u v huv
    simp only [Φ]
    rw [huv (2 * k + 1) (by omega) (by omega), huv (2 * k + 2) (by omega) (by omega)]
    exact (h.T_loc _) u v fun j _ hj => huv j (by omega) hj
  have hdep : ∀ c, DependsOn (lift (m := m) (Φ c)) ⟨2 * k + 1, by omega⟩ := by
    intro c
    apply dependsOn_lift_of (hloc c) _ (Function.update v0 (2 * k + 2) (!c))
    have e : ∀ b, T b (Function.update (Function.update v0 (2 * k + 2) (!c)) (2 * k + 1) b)
        = T b v0 := fun b => by
      rw [(h.T_loc b).update_eq _ (by omega), (h.T_loc b).update_eq _ (by omega)]
    simp only [Φ, Function.update_self,
      Function.update_of_ne (show 2 * k + 2 ≠ 2 * k + 1 by omega), maj_not_right, e]
    exact hv0
  rw [widthAt_lift_eq_of_states φ (by omega) R pre Φ hR
      (h.pre_loc.mono le_rfl (by omega))
      (fun u v => by
        rw [h.eq, h.pre_loc.splice_left le_rfl, (h.T_loc _).splice_right (by omega)]
        simp only [aw, bw]
        rw [splice_of_le (by omega), splice_of_le (by omega)])
      (fun c hc _ => hR' c hc) (fun c _ => hloc c)
      (fun c _ c' _ _ _ hne => by
        refine ⟨Function.update (Function.update v0 (2 * k + 2) false) (2 * k + 1) true, ?_⟩
        have e : ∀ b, T b (Function.update (Function.update v0 (2 * k + 2) false)
            (2 * k + 1) true) = T b v0 := fun b => by
          rw [(h.T_loc b).update_eq _ (by omega), (h.T_loc b).update_eq _ (by omega)]
        simp only [Φ, Function.update_self,
          Function.update_of_ne (show 2 * k + 2 ≠ 2 * k + 1 by omega), maj_true_false, e]
        cases c <;> cases c'
        all_goals first | exact absurd rfl hne | exact hv0 | exact hv0.symm)]
  rw [Finset.filter_true_of_mem fun c _ => hdep c]

/-- `bₖ` level: one node, the "propagate" state `aₖ ≠ carry`. -/
theorem widthAt_b (h : CarryStep m φ k pre T) :
    widthAt (lift (m := m) φ) (2 * k + 2) = 1 := by
  obtain ⟨v0, hv0⟩ := h.T_sens
  have hlt := h.lt
  let Φ : Option Bool → Word → Bool := fun o => o.elim (fun v => T (v (2 * k + 2)) v) T
  let ψ : Word → Option Bool := fun u => if aw u k = pre u then some (aw u k) else none
  have hloc : ∀ o, ReadsIn (Φ o) 0 m := by
    rintro (_ | d) u v huv
    · simp only [Φ, Option.elim_none]
      rw [huv (2 * k + 2) (by omega) (by omega)]
      exact (h.T_loc _) u v fun j _ hj => huv j (by omega) hj
    · exact (h.T_loc d).mono (by omega) le_rfl u v huv
  have hnot : ∀ d, ¬ DependsOn (lift (m := m) (Φ (some d))) ⟨2 * k + 2, hlt⟩ := fun d =>
    not_dependsOn_lift_of_readsIn (h.T_loc d) _ (Or.inl (by simp))
  have hdep : DependsOn (lift (m := m) (Φ none)) ⟨2 * k + 2, hlt⟩ := by
    apply dependsOn_lift_of (hloc none) _ v0
    simp only [Φ, Option.elim_none, Function.update_self]
    rwa [(h.T_loc _).update_eq _ (by omega), (h.T_loc _).update_eq _ (by omega)]
  rw [widthAt_lift_eq_of_states φ hlt Finset.univ ψ Φ (fun _ => Finset.mem_univ _)
      (fun u v huv => by
        simp only [ψ, aw]
        rw [h.pre_loc u v fun j _ hj => huv j (by omega) (by omega),
          huv (2 * k + 1) (by omega) (by omega)])
      (fun u v => by
        rw [h.eq, h.pre_loc.splice_left (by omega), (h.T_loc _).splice_right (by omega)]
        simp only [aw, bw]
        rw [splice_of_lt (by omega), splice_of_le (by omega), maj_eq_ite]
        simp only [ψ]
        split_ifs <;> rfl)
      (fun o _ hd => by
        cases o with
        | some d => exact absurd hd (hnot d)
        | none =>
          refine ⟨Function.update (fun _ => false) (2 * k + 1) (!pre fun _ => false), ?_⟩
          simp only [ψ, aw, Function.update_self, h.pre_loc.update_eq _ (Or.inr le_rfl)]
          simp)
      (fun o _ => hloc o)
      (fun o _ o' _ hd hd' hne => by
        cases o with
        | some d => exact absurd hd (hnot d)
        | none => cases o' with
          | some d => exact absurd hd' (hnot d)
          | none => exact absurd rfl hne)]
  have : (Finset.univ.filter fun o => DependsOn (lift (m := m) (Φ o)) ⟨2 * k + 2, hlt⟩) =
      {none} := by
    ext o
    cases o with
    | none => simp [hdep]
    | some d => simp [hnot d]
  rw [this, Finset.card_singleton]

end CarryStep

/-! ## Last bit of a sum -/

/-- `φ = aₖ ⊕ bₖ ⊕ pre`, where `pre` reads only variables below `aₖ`. -/
structure SumLast (m : ℕ) (φ : Word → Bool) (k : ℕ) (pre : Word → Bool) : Prop where
  lt : 2 * k + 2 < m
  pre_loc : ReadsIn pre 0 (2 * k + 1)
  eq : ∀ w, φ w = xor3 (aw w k) (bw w k) (pre w)

namespace SumLast

variable {φ : Word → Bool} {k : ℕ} {pre : Word → Bool}

/-- `aₖ` level: one node per reachable value of `pre`. -/
theorem widthAt_a (h : SumLast m φ k pre) (R : Finset Bool)
    (hR : ∀ u, pre u ∈ R) (hR' : ∀ c ∈ R, ∃ u, pre u = c) :
    widthAt (lift (m := m) φ) (2 * k + 1) = R.card := by
  have hlt := h.lt
  let Φ : Bool → Word → Bool := fun c v => xor3 (v (2 * k + 1)) (v (2 * k + 2)) c
  have hloc : ∀ c, ReadsIn (Φ c) 0 m := fun c u v huv => by
    simp only [Φ]
    rw [huv (2 * k + 1) (by omega) (by omega), huv (2 * k + 2) (by omega) (by omega)]
  have hdep : ∀ c, DependsOn (lift (m := m) (Φ c)) ⟨2 * k + 1, by omega⟩ := fun c =>
    dependsOn_lift_of (hloc c) _ (fun _ => false) (by
      simp only [Φ, Function.update_self,
        Function.update_of_ne (show 2 * k + 2 ≠ 2 * k + 1 by omega)]
      cases c <;> decide)
  rw [widthAt_lift_eq_of_states φ (by omega) R pre Φ hR
      (h.pre_loc.mono le_rfl (by omega))
      (fun u v => by
        rw [h.eq, h.pre_loc.splice_left le_rfl]
        simp only [aw, bw]
        rw [splice_of_le (by omega), splice_of_le (by omega)])
      (fun c hc _ => hR' c hc) (fun c _ => hloc c)
      (fun c _ c' _ _ _ hne => ⟨fun _ => false, by
        simp only [Φ]; cases c <;> cases c' <;> simp_all [xor3]⟩)]
  rw [Finset.filter_true_of_mem fun c _ => hdep c]

/-- `bₖ` level: two nodes, one per value of `aₖ ⊕ pre`. -/
theorem widthAt_b (h : SumLast m φ k pre) :
    widthAt (lift (m := m) φ) (2 * k + 2) = 2 := by
  have hlt := h.lt
  let Φ : Bool → Word → Bool := fun t v => xor (v (2 * k + 2)) t
  have hloc : ∀ t, ReadsIn (Φ t) 0 m := fun t u v huv => by
    simp only [Φ]; rw [huv (2 * k + 2) (by omega) (by omega)]
  have hdep : ∀ t, DependsOn (lift (m := m) (Φ t)) ⟨2 * k + 2, hlt⟩ := fun t =>
    dependsOn_lift_of (hloc t) _ (fun _ => false) (by
      simp only [Φ, Function.update_self]; cases t <;> decide)
  rw [widthAt_lift_eq_of_states φ hlt Finset.univ (fun u => xor (u (2 * k + 1)) (pre u)) Φ
      (fun _ => Finset.mem_univ _)
      (fun u v huv => by
        simp only
        rw [h.pre_loc u v fun j _ hj => huv j (by omega) (by omega),
          huv (2 * k + 1) (by omega) (by omega)])
      (fun u v => by
        rw [h.eq, h.pre_loc.splice_left (by omega)]
        simp only [aw, bw]
        rw [splice_of_lt (by omega), splice_of_le (by omega)]
        simp only [Φ, xor3]
        cases u (2 * k + 1) <;> cases v (2 * k + 2) <;> cases pre u <;> rfl)
      (fun t _ _ => by
        refine ⟨Function.update (fun _ => false) (2 * k + 1) (xor t (pre fun _ => false)), ?_⟩
        simp only [Function.update_self, h.pre_loc.update_eq _ (Or.inr le_rfl)]
        cases t <;> cases pre (fun _ => false) <;> rfl)
      (fun t _ => hloc t)
      (fun t _ t' _ _ _ hne => ⟨fun _ => false, by
        simp only [Φ]; cases t <;> cases t' <;> simp_all⟩)]
  rw [Finset.filter_true_of_mem fun t _ => hdep t]
  rfl

end SumLast

/-! ## Propagate chain -/

/-- `φ = pre ∧ (aₖ ≠ bₖ) ∧ T`, with `pre` below `aₖ` and `T` above `bₖ`,
both satisfiable. -/
structure AndStep (m : ℕ) (φ : Word → Bool) (k : ℕ) (pre T : Word → Bool) : Prop where
  lt : 2 * k + 2 < m
  pre_loc : ReadsIn pre 0 (2 * k + 1)
  pre_sat : ∃ u, pre u = true
  T_loc : ReadsIn T (2 * k + 3) m
  T_sat : ∃ v, T v = true
  eq : ∀ w, φ w = (pre w && ((aw w k != bw w k) && T w))

namespace AndStep

variable {φ : Word → Bool} {k : ℕ} {pre T : Word → Bool}

/-- `aₖ` level: one node (all lower bits propagate). -/
theorem widthAt_a (h : AndStep m φ k pre T) :
    widthAt (lift (m := m) φ) (2 * k + 1) = 1 := by
  obtain ⟨u1, hu1⟩ := h.pre_sat
  obtain ⟨v1, hv1⟩ := h.T_sat
  have hlt := h.lt
  let Φ : Bool → Word → Bool := fun p v => (p && ((v (2 * k + 1) != v (2 * k + 2)) && T v))
  have hloc : ∀ p, ReadsIn (Φ p) 0 m := fun p u v huv => by
    simp only [Φ]
    rw [huv (2 * k + 1) (by omega) (by omega), huv (2 * k + 2) (by omega) (by omega),
      h.T_loc u v fun j _ hj => huv j (by omega) hj]
  have hnot : ¬ DependsOn (lift (m := m) (Φ false)) ⟨2 * k + 1, by omega⟩ :=
    not_dependsOn_lift_of _ fun _ _ => by simp [Φ]
  have hdep : DependsOn (lift (m := m) (Φ true)) ⟨2 * k + 1, by omega⟩ :=
    dependsOn_lift_of (hloc true) _ (Function.update v1 (2 * k + 2) false) (by
      simp only [Φ, Function.update_self,
        Function.update_of_ne (show 2 * k + 2 ≠ 2 * k + 1 by omega),
        h.T_loc.update_eq _ (Or.inl (show 2 * k + 1 < 2 * k + 3 by omega)),
        h.T_loc.update_eq _ (Or.inl (show 2 * k + 2 < 2 * k + 3 by omega)), hv1]
      decide)
  rw [widthAt_lift_eq_of_states φ (by omega) Finset.univ pre Φ (fun _ => Finset.mem_univ _)
      (h.pre_loc.mono le_rfl (by omega))
      (fun u v => by
        rw [h.eq, h.pre_loc.splice_left le_rfl, h.T_loc.splice_right (by omega)]
        simp only [aw, bw]
        rw [splice_of_le (by omega), splice_of_le (by omega)])
      (fun p _ hd => by
        cases p
        · exact absurd hd hnot
        · exact ⟨u1, hu1⟩)
      (fun p _ => hloc p)
      (fun p _ p' _ hd hd' hne => by
        cases p <;> cases p'
        all_goals first | exact absurd hd hnot | exact absurd hd' hnot | exact absurd rfl hne)]
  have : (Finset.univ.filter fun p => DependsOn (lift (m := m) (Φ p)) ⟨2 * k + 1, by omega⟩) =
      {true} := by
    ext p; cases p <;> simp [hnot, hdep]
  rw [this, Finset.card_singleton]

/-- `bₖ` level: two nodes, one per value of `aₖ`. -/
theorem widthAt_b (h : AndStep m φ k pre T) :
    widthAt (lift (m := m) φ) (2 * k + 2) = 2 := by
  obtain ⟨u1, hu1⟩ := h.pre_sat
  obtain ⟨v1, hv1⟩ := h.T_sat
  have hlt := h.lt
  let Φ : Bool × Bool → Word → Bool := fun s v => (s.1 && ((s.2 != v (2 * k + 2)) && T v))
  have hloc : ∀ s, ReadsIn (Φ s) 0 m := fun s u v huv => by
    simp only [Φ]
    rw [huv (2 * k + 2) (by omega) (by omega), h.T_loc u v fun j _ hj => huv j (by omega) hj]
  have hnot : ∀ a, ¬ DependsOn (lift (m := m) (Φ (false, a))) ⟨2 * k + 2, hlt⟩ := fun a =>
    not_dependsOn_lift_of _ fun _ _ => by simp [Φ]
  have hdep : ∀ a, DependsOn (lift (m := m) (Φ (true, a))) ⟨2 * k + 2, hlt⟩ := fun a =>
    dependsOn_lift_of (hloc _) _ v1 (by
      simp only [Φ, Function.update_self,
        h.T_loc.update_eq _ (Or.inl (show 2 * k + 2 < 2 * k + 3 by omega)), hv1]
      cases a <;> decide)
  rw [widthAt_lift_eq_of_states φ hlt Finset.univ (fun u => (pre u, u (2 * k + 1))) Φ
      (fun _ => Finset.mem_univ _)
      (fun u v huv => by
        simp only
        rw [h.pre_loc u v fun j _ hj => huv j (by omega) (by omega),
          huv (2 * k + 1) (by omega) (by omega)])
      (fun u v => by
        rw [h.eq, h.pre_loc.splice_left (by omega), h.T_loc.splice_right (by omega)]
        simp only [aw, bw]
        rw [splice_of_lt (by omega), splice_of_le (by omega)])
      (fun s _ hd => by
        obtain ⟨p, a⟩ := s
        cases p
        · exact absurd hd (hnot a)
        · refine ⟨Function.update u1 (2 * k + 1) a, ?_⟩
          simp [h.pre_loc.update_eq _ (Or.inr le_rfl), hu1])
      (fun s _ => hloc s)
      (fun s _ s' _ hd hd' hne => by
        obtain ⟨p, a⟩ := s
        obtain ⟨p', a'⟩ := s'
        cases p
        · exact absurd hd (hnot a)
        cases p'
        · exact absurd hd' (hnot a')
        refine ⟨Function.update v1 (2 * k + 2) a, ?_⟩
        have ha : a ≠ a' := fun e => hne (by rw [e])
        simp only [Φ, Function.update_self,
          h.T_loc.update_eq _ (Or.inl (show 2 * k + 2 < 2 * k + 3 by omega)), hv1]
        cases a <;> cases a' <;> simp_all)]
  have : (Finset.univ.filter fun s => DependsOn (lift (m := m) (Φ s)) ⟨2 * k + 2, hlt⟩) =
      {(true, false), (true, true)} := by
    ext ⟨p, a⟩
    cases p <;> cases a <;> simp [hnot, hdep]
  rw [this]
  rfl

end AndStep

end PfvAdders.Adder
