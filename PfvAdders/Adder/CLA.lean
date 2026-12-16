module

public import PfvAdders.Adder.Circuit

@[expose] public section

/-!
# The carry-lookahead adder (CLA) with a parallel-prefix network

Theorem 4 of PolyAdd, for any prefix network.

1. *Leaves*: for every bit `k`, `gₖ = aₖ · bₖ` and `pₖ = aₖ ⊕ bₖ`.
2. *Prefix network*: a list of nodes `⟨hi, mid, lo⟩`. A node combines the
   pairs of the intervals `[mid, hi]` (upper) and `[lo, mid-1]` (lower) with
   PolyAdd's operator
   `(G_u, P_u) ∘ (G_l, P_l) = (G_u + P_u · G_l, P_u · P_l)`, using 3 gates.
   A node is skipped if its indices are not ordered or an operand pair has not
   been computed yet.
3. *Carries*: `cᵢ = G_{i,0} + P_{i,0} · cin` (2 gates).
4. *Sums*: `sᵢ = pᵢ ⊕ c_{i-1}` (1 gate).

Every pair the network computes equals the specification `(g_{hi,lo},
p_{hi,lo})` (`run_good`), *whatever the network*. So the size bounds hold for
every prefix network:

* `cla_correct`: if the network computes every prefix `[0, i]` (`Complete`),
  the circuit computes `a + b + cin`.
* `claGates_length_le`: at most `5n + 3·#nodes` gates.
* `cla_simCost_le`: symbolic simulation costs at most
  `(5n + 3·#nodes) · K · 5 (6n+5)²`: every gate has at most two `ite`
  arguments that grow with `n`.

The Sklansky network (`sklansky`) is complete and has `k·2ᵏ⁻¹` nodes for
`n = 2ᵏ`. This gives **PolyAdd Thm. 4** (`sklansky_simCost_le`).
-/

namespace PfvAdders.Adder

open BDD

/-- Computed `(G, P)` pairs, indexed by interval `[lo, hi]` as `A hi lo`. -/
abbrev Avail (m : ℕ) := ℕ → ℕ → Option (BoolFun m × BoolFun m)

/-- A prefix-network node combining `[mid, hi]` with `[lo, mid-1]`. -/
structure PNode where
  hi : ℕ
  mid : ℕ
  lo : ℕ
  deriving DecidableEq, Repr

/-- The node's intervals are non-empty and adjacent. -/
def PNode.Valid (nd : PNode) : Prop := nd.lo < nd.mid ∧ nd.mid ≤ nd.hi

instance : DecidablePred PNode.Valid := fun nd => by unfold PNode.Valid; infer_instance

section Network

variable {m : ℕ}

/-- The paper's `∘` operator as gates: `G_u + P_u · G_l` and `P_u · P_l`. -/
def combineGates (gu pu gl pl : BoolFun m) : List (Gate m) :=
  [Gate.and pu gl, Gate.or gu (Gate.and pu gl).eval, Gate.and pu pl]

/-- The outputs of the `∘` gates. -/
def combine (gu pu gl pl : BoolFun m) : BoolFun m × BoolFun m :=
  ((Gate.or gu (Gate.and pu gl).eval).eval, (Gate.and pu pl).eval)

/-- Process one node: add its pair and its gates. -/
def step (A : Avail m) (nd : PNode) : Avail m × List (Gate m) :=
  if nd.Valid then
    match A nd.hi nd.mid, A (nd.mid - 1) nd.lo with
    | some (gu, pu), some (gl, pl) =>
      (fun i j => if i = nd.hi ∧ j = nd.lo then some (combine gu pu gl pl) else A i j,
        combineGates gu pu gl pl)
    | _, _ => (A, [])
  else (A, [])

/-- Process a list of nodes in order. -/
def run : Avail m → List PNode → Avail m × List (Gate m)
  | A, [] => (A, [])
  | A, nd :: nds => ((run (step A nd).1 nds).1, (step A nd).2 ++ (run (step A nd).1 nds).2)

lemma step_length (A : Avail m) (nd : PNode) : (step A nd).2.length ≤ 3 := by
  unfold step
  split_ifs
  · split <;> simp [combineGates]
  · simp

lemma run_length (A : Avail m) (nds : List PNode) : (run A nds).2.length ≤ 3 * nds.length := by
  induction nds generalizing A with
  | nil => simp [run]
  | cons nd nds ih =>
    simp only [run, List.length_append, List.length_cons]
    have := step_length A nd
    have := ih (step A nd).1
    omega

/-- Computed pairs stay computed. -/
lemma step_mono {A : Avail m} {nd : PNode} {i j : ℕ} (h : A i j ≠ none) :
    (step A nd).1 i j ≠ none := by
  unfold step
  split_ifs
  · split
    · simp only
      split_ifs <;> simp_all
    · exact h
  · exact h

lemma run_mono {A : Avail m} {nds : List PNode} {i j : ℕ} (h : A i j ≠ none) :
    (run A nds).1 i j ≠ none := by
  induction nds generalizing A with
  | nil => exact h
  | cons nd nds ih => exact ih (step_mono h)

/-- A valid node whose operands are available makes its pair available. -/
lemma step_avail {A : Avail m} {nd : PNode} (hv : nd.Valid) (hu : A nd.hi nd.mid ≠ none)
    (hl : A (nd.mid - 1) nd.lo ≠ none) : (step A nd).1 nd.hi nd.lo ≠ none := by
  obtain ⟨⟨gu, pu⟩, hu'⟩ := Option.ne_none_iff_exists'.1 hu
  obtain ⟨⟨gl, pl⟩, hl'⟩ := Option.ne_none_iff_exists'.1 hl
  simp [step, hv, hu', hl']

/-- If every node is valid and its operands are available before the run,
then every node's pair is available after it. -/
lemma run_avail {A : Avail m} {nds : List PNode}
    (h : ∀ nd ∈ nds, nd.Valid ∧ A nd.hi nd.mid ≠ none ∧ A (nd.mid - 1) nd.lo ≠ none) :
    ∀ nd ∈ nds, (run A nds).1 nd.hi nd.lo ≠ none := by
  induction nds generalizing A with
  | nil => simp
  | cons nd nds ih =>
    have h' : ∀ nd' ∈ nds, nd'.Valid ∧ (step A nd).1 nd'.hi nd'.mid ≠ none ∧
        (step A nd).1 (nd'.mid - 1) nd'.lo ≠ none := fun nd' hnd' => by
      obtain ⟨h1, h2, h3⟩ := h nd' (by simp [hnd'])
      exact ⟨h1, step_mono h2, step_mono h3⟩
    intro nd' hnd'
    rcases List.mem_cons.1 hnd' with rfl | hnd'
    · obtain ⟨h1, h2, h3⟩ := h nd' (by simp)
      exact run_mono (A := (step A nd').1) (nds := nds) (step_avail h1 h2 h3)
    · exact ih h' nd' hnd'

lemma run_append (A : Avail m) (xs ys : List PNode) :
    (run A (xs ++ ys)).1 = (run (run A xs).1 ys).1 := by
  induction xs generalizing A with
  | nil => rfl
  | cons x xs ih => exact ih _

end Network

/-! ## The network computes the specification -/

variable {n : ℕ}

/-- Every computed pair is the specification pair of its interval. -/
def Good (n : ℕ) (A : Avail (2 * n + 1)) : Prop :=
  ∀ i j f, A i j = some f → j ≤ i ∧ i < n ∧ f = (gen n i j, prop n i j)

/-- The combine law on functions: `(g, p)[mid, hi] ∘ (g, p)[lo, mid-1] = (g, p)[lo, hi]`. -/
lemma combine_spec {lo mid hi : ℕ} (h1 : lo < mid) (h2 : mid ≤ hi) :
    combine (gen n hi mid) (prop n hi mid) (gen n (mid - 1) lo) (prop n (mid - 1) lo) =
      (gen n hi lo, prop n hi lo) := by
  have e : hi + 1 - lo = (mid - 1 + 1 - lo) + (hi + 1 - mid) := by omega
  have e' : lo + (mid - 1 + 1 - lo) = mid := by omega
  ext x
  · simp only [combine, gen, prop, Gate.eval_or, Gate.eval_and, lift, carryW, propW, CarryIn.val]
    rw [e, carryFrom_false_add, e']
  · simp only [combine, gen, prop, Gate.eval_and, lift, propW]
    rw [e, propFrom_add, e', Bool.and_comm]

lemma step_good {A : Avail (2 * n + 1)} (hA : Good n A) (nd : PNode) : Good n (step A nd).1 := by
  unfold step
  split_ifs with hv
  · split
    · rename_i gu pu gl pl hu hl
      obtain ⟨hu1, hu2, hu3⟩ := hA _ _ _ hu
      obtain ⟨hl1, hl2, hl3⟩ := hA _ _ _ hl
      simp only [Prod.mk.injEq] at hu3 hl3
      intro i j f hf
      simp only at hf
      split_ifs at hf with hij
      · obtain ⟨rfl, rfl⟩ := hij
        cases hf
        rw [hu3.1, hu3.2, hl3.1, hl3.2, combine_spec hv.1 hv.2]
        exact ⟨by have := hv.1; have := hv.2; omega, hu2, rfl⟩
      · exact hA i j f hf
    · exact hA
  · exact hA

lemma run_good {A : Avail (2 * n + 1)} (hA : Good n A) (nds : List PNode) :
    Good n (run A nds).1 := by
  induction nds generalizing A with
  | nil => exact hA
  | cons nd nds ih => exact ih (step_good hA nd)

/-! ## Operand sizes inside the network -/

lemma size_gen_le {i j : ℕ} (hij : j ≤ i) (hi : i < n) : size (gen n i j) ≤ 3 * n := by
  rw [size_gen hij hi]; omega

lemma size_prop_le {i j : ℕ} (hij : j ≤ i) (hi : i < n) : size (prop n i j) ≤ 3 * n := by
  rw [size_prop hij hi]; omega

/-- `P_u · G_l` for adjacent intervals: at most `|P_u| + |G_l|` nodes. -/
lemma size_prop_and_gen_le {lo mid hi : ℕ} (h1 : lo < mid) (h2 : mid ≤ hi) (hn : hi < n) :
    size (Gate.and (prop n hi mid) (gen n (mid - 1) lo)).eval ≤ 6 * n := by
  rw [Gate.eval_and]
  have hband : (fun v => prop n hi mid v && gen n (mid - 1) lo v) =
      band (gen n (mid - 1) lo) (prop n hi mid) := band_comm _ _
  rw [hband]
  have hg : ReadsIn (carryW (.const false) lo (mid - 1 + 1 - lo)) 0 (2 * mid + 1) :=
    (readsIn_carryChain (.const false) lo _).mono (Nat.zero_le _) (by omega)
  refine (size_band_lift_le hg (readsIn_propW mid (hi + 1 - mid))).trans ?_
  have := size_gen_le (n := n) (i := mid - 1) (j := lo) (by omega) (by omega)
  have := size_prop_le (n := n) (i := hi) (j := mid) h2 hn
  simp only [gen, prop] at *
  omega

lemma step_sizeLe {A : Avail (2 * n + 1)} (hA : Good n A) (nd : PNode) :
    ∀ g ∈ (step A nd).2, g.SizeLe (6 * n + 3) := by
  unfold step
  split_ifs with hv
  · split
    · rename_i gu pu gl pl hu hl
      obtain ⟨hu1, hu2, hu3⟩ := hA _ _ _ hu
      obtain ⟨hl1, hl2, hl3⟩ := hA _ _ _ hl
      simp only [Prod.mk.injEq] at hu3 hl3
      obtain ⟨rfl, rfl⟩ := hu3
      obtain ⟨rfl, rfl⟩ := hl3
      have h0 : size (const (2 * n + 1) false) ≤ 6 * n + 3 := by simp
      have hgu := size_gen_le (n := n) hu1 hu2
      have hpu := size_prop_le (n := n) hu1 hu2
      have hgl := size_gen_le (n := n) hl1 hl2
      have hpl := size_prop_le (n := n) hl1 hl2
      have hpg := size_prop_and_gen_le (n := n) hv.1 hv.2 hu2
      simp only [combineGates, List.mem_cons, List.not_mem_nil, or_false]
      have w3 : 3 * n ≤ 6 * n + 3 := by omega
      have w6 : 6 * n ≤ 6 * n + 3 := by omega
      rintro g (rfl | rfl | rfl)
      · exact ⟨le_trans hpu w3, le_trans hgl w3, h0⟩
      · exact ⟨le_trans hgu w3, le_trans hpg w6, h0⟩
      · exact ⟨le_trans hpu w3, le_trans hpl w3, h0⟩
    · simp
  · simp

lemma run_sizeLe {A : Avail (2 * n + 1)} (hA : Good n A) (nds : List PNode) :
    ∀ g ∈ (run A nds).2, g.SizeLe (6 * n + 3) := by
  induction nds generalizing A with
  | nil => simp [run]
  | cons nd nds ih =>
    intro g hg
    simp only [run, List.mem_append] at hg
    rcases hg with hg | hg
    · exact step_sizeLe hA nd g hg
    · exact ih (step_good hA nd) g hg

/-- The network uses only AND and OR gates. -/
lemma step_kind {m : ℕ} (A : Avail m) (nd : PNode) :
    ∀ g ∈ (step A nd).2, g.kind = .and ∨ g.kind = .or := by
  unfold step
  split_ifs
  · split
    · simp only [combineGates, List.mem_cons, List.not_mem_nil, or_false]
      rintro g (rfl | rfl | rfl) <;> simp [Gate.and, Gate.or]
    · simp
  · simp

lemma run_kind {m : ℕ} (A : Avail m) (nds : List PNode) :
    ∀ g ∈ (run A nds).2, g.kind = .and ∨ g.kind = .or := by
  induction nds generalizing A with
  | nil => simp [run]
  | cons nd nds ih =>
    intro g hg
    simp only [run, List.mem_append] at hg
    rcases hg with hg | hg
    · exact step_kind A nd g hg
    · exact ih _ g hg

/-! ## The adder -/

variable (n)

/-- The leaf pairs `(aₖ · bₖ, aₖ ⊕ bₖ)` for `k < n`. -/
def leafAvail : Avail (2 * n + 1) := fun i j =>
  if i = j ∧ i < n then some ((Gate.and (aF n i) (bF n i)).eval, (Gate.xor (aF n i) (bF n i)).eval)
  else none

/-- The leaf gates. -/
def leafGates : List (Gate (2 * n + 1)) :=
  (List.range n).flatMap fun k => [Gate.and (aF n k) (bF n k), Gate.xor (aF n k) (bF n k)]

variable (nodes : List PNode)

/-- The pairs after running the prefix network. -/
def claAvail : Avail (2 * n + 1) := (run (leafAvail n) nodes).1

/-- The carry `cᵢ = G_{i,0} + P_{i,0} · cin` (`0` if the network does not
compute `[0, i]`). -/
def claCarry (i : ℕ) : BoolFun (2 * n + 1) :=
  match claAvail n nodes i 0 with
  | some (G, P) => (Gate.or G (Gate.and P (cinF n)).eval).eval
  | none => const _ false

/-- The carry gates. -/
def claCarryGates : List (Gate (2 * n + 1)) :=
  (List.range n).flatMap fun i =>
    match claAvail n nodes i 0 with
    | some (G, P) => [Gate.and P (cinF n), Gate.or G (Gate.and P (cinF n)).eval]
    | none => []

/-- The carry into bit `i`: `cin`, then `c_{i-1}`. -/
def claCarryIn : ℕ → BoolFun (2 * n + 1)
  | 0 => cinF n
  | i + 1 => claCarry n nodes i

/-- The sum output `sᵢ = c_{i-1} ⊕ pᵢ`, with the carry first: an XOR counts
its second operand twice (`Gate.weight_xor`), so this gate costs `O(i)`. -/
def claSum (i : ℕ) : BoolFun (2 * n + 1) :=
  (Gate.xor (claCarryIn n nodes i) (Gate.xor (aF n i) (bF n i)).eval).eval

/-- The sum gates. -/
def claSumGates : List (Gate (2 * n + 1)) :=
  (List.range n).map fun i => Gate.xor (claCarryIn n nodes i) (Gate.xor (aF n i) (bF n i)).eval

/-- All gates of the carry-lookahead adder. -/
def claGates : List (Gate (2 * n + 1)) :=
  leafGates n ++ (run (leafAvail n) nodes).2 ++ claCarryGates n nodes ++ claSumGates n nodes

/-- The network computes every prefix pair `[0, i]`. -/
def Complete : Prop := ∀ i < n, claAvail n nodes i 0 ≠ none

variable {n nodes}

lemma leafAvail_good : Good n (leafAvail n) := by
  intro i j f hf
  simp only [leafAvail] at hf
  split_ifs at hf with h
  obtain ⟨rfl, hi⟩ := h
  cases hf
  refine ⟨le_rfl, hi, ?_⟩
  rw [and_ab_eq, xor_ab_eq, gen, prop, Nat.add_sub_cancel_left]

lemma claAvail_good : Good n (claAvail n nodes) := run_good leafAvail_good nodes

/-- Whatever the network, a computed carry is the specification carry. -/
lemma claCarry_eq_of_some {i : ℕ} (h : claAvail n nodes i 0 ≠ none) :
    claCarry n nodes i = carry n i := by
  obtain ⟨f, hf⟩ := Option.ne_none_iff_exists'.1 h
  obtain ⟨-, -, rfl⟩ := claAvail_good _ _ _ hf
  rw [claCarry, hf]
  funext x
  simp only [Gate.eval_or, Gate.eval_and, gen, prop, carry, cinF, lift, carryW, propW,
    CarryIn.val, Nat.sub_zero]
  rw [carryFrom_eq_gen_or_prop (get x) (get x 0)]

lemma claCarry_size_le {i : ℕ} (hi : i < n) : size (claCarry n nodes i) ≤ 3 * n + 1 := by
  by_cases h : claAvail n nodes i 0 = none
  · rw [claCarry, h]; simp
  · rw [claCarry_eq_of_some h, size_carry hi]; omega

/-- The carries are the specification carries (complete networks). -/
theorem claCarry_eq (hc : Complete n nodes) {i : ℕ} (hi : i < n) : claCarry n nodes i = carry n i :=
  claCarry_eq_of_some (hc i hi)

/-- The sum outputs are the specification sum bits (complete networks). -/
theorem claSum_eq (hc : Complete n nodes) {i : ℕ} (hi : i < n) : claSum n nodes i = sum n i := by
  have hin : claCarryIn n nodes i = lift (carryInW i) := by
    cases i with
    | zero => rfl
    | succ i => exact claCarry_eq hc (by omega)
  rw [claSum, hin, xor_ab_eq]
  funext x
  simp [Gate.eval_xor, lift, sum, sumW, sumBit, propW, propFrom, xor3, carryInW, CarryIn.val,
    Bool.xor_comm]

/-- The carry-lookahead adder computes `a + b + cin` if the network is complete. -/
theorem cla_correct (hc : Complete n nodes) (hn : 0 < n) (x : Fin (2 * n + 1) → Bool) :
    num (fun i => claSum n nodes i x) 0 n + 2 ^ n * (claCarry n nodes (n - 1) x).toNat =
      num (aw (get x)) 0 n + num (bw (get x)) 0 n + (get x 0).toNat := by
  rw [← adder_correct (get x) n, claCarry_eq hc (by omega)]
  congr 1
  · simp only [num]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [claSum_eq hc (by omega)]
    rfl
  · simp only [carry, lift, carryW, CarryIn.val, Nat.sub_add_cancel hn]

/-! ## Gate count and cost -/

theorem claGates_length_le : (claGates n nodes).length ≤ 5 * n + 3 * nodes.length := by
  have h1 : (leafGates n).length = 2 * n := by
    simp [leafGates, List.length_flatMap, mul_comm]
  have h2 := run_length (leafAvail n) nodes
  have h3 : (claCarryGates n nodes).length ≤ 2 * n := by
    simp only [claCarryGates, List.length_flatMap]
    calc ((List.range n).map fun i => (match claAvail n nodes i 0 with
            | some (G, P) => [Gate.and P (cinF n), Gate.or G (Gate.and P (cinF n)).eval]
            | none => []).length).sum
        ≤ ((List.range n).map fun _ => 2).sum := by
          apply List.sum_le_sum
          intro i _
          split <;> simp
      _ = 2 * n := by simp [mul_comm]
  have h4 : (claSumGates n nodes).length = n := by simp [claSumGates]
  simp only [claGates, List.length_append]
  omega

theorem claGates_sizeLe (hn : 0 < n) : ∀ g ∈ claGates n nodes, g.SizeLe (6 * n + 3) := by
  have h0 : size (const (2 * n + 1) false) ≤ 6 * n + 3 := by simp
  have hcin : size (cinF n) ≤ 6 * n + 3 := by rw [size_cinF]; omega
  intro g hg
  simp only [claGates, List.mem_append] at hg
  rcases hg with ((hg | hg) | hg) | hg
  · -- leaves
    simp only [leafGates, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
      or_false] at hg
    obtain ⟨k, hk, rfl | rfl⟩ := hg <;>
      exact ⟨le_trans (size_aF hk).le (by omega), le_trans (size_bF hk).le (by omega), h0⟩
  · exact run_sizeLe leafAvail_good nodes g hg
  · -- carries
    simp only [claCarryGates, List.mem_flatMap, List.mem_range] at hg
    obtain ⟨i, hi, hg⟩ := hg
    split at hg
    · rename_i G P hf
      obtain ⟨-, -, hGP⟩ := claAvail_good _ _ _ hf
      simp only [Prod.mk.injEq] at hGP
      obtain ⟨rfl, rfl⟩ := hGP
      have hP := size_prop_le (n := n) (Nat.zero_le i) hi
      have hG := size_gen_le (n := n) (Nat.zero_le i) hi
      have hPc : size (Gate.and (prop n i 0) (cinF n)).eval ≤ 6 * n + 3 := by
        rw [Gate.eval_and, show (fun v => prop n i 0 v && cinF n v) = band (cinF n) (prop n i 0)
          from band_comm _ _]
        have hc1 : size (cinF n) = 1 := size_cinF
        have := size_band_lift_le (m := 2 * n + 1) (φ := fun w => w 0) (L := 1)
          (fun u v h => h 0 le_rfl (by omega)) (readsIn_propW 0 (i + 1 - 0))
        simp only [prop, cinF] at hP hc1 ⊢
        omega
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact ⟨le_trans hP (by omega), hcin, h0⟩
      · exact ⟨le_trans hG (by omega), hPc, h0⟩
    · simp at hg
  · -- sums
    simp only [claSumGates, List.mem_map, List.mem_range] at hg
    obtain ⟨i, hi, rfl⟩ := hg
    refine ⟨?_, le_trans (size_xor_ab hi).le (by omega), h0⟩
    cases i with
    | zero => exact hcin
    | succ i => exact (claCarry_size_le (by omega)).trans (by omega)

/-- Every gate is an AND or OR gate, or an XOR gate with an operand of at
most 3 internal nodes (`aₖ` or `pₖ`). So only two `ite` arguments are large. -/
theorem claGates_kind :
    ∀ g ∈ claGates n nodes,
      g.kind = .and ∨ g.kind = .or ∨ (g.kind = .xor ∧ (size g.x ≤ 3 ∨ size g.y ≤ 3)) := by
  intro g hg
  simp only [claGates, List.mem_append] at hg
  rcases hg with ((hg | hg) | hg) | hg
  · simp only [leafGates, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
      or_false] at hg
    obtain ⟨k, hk, rfl | rfl⟩ := hg
    · simp [Gate.and]
    · exact Or.inr (Or.inr ⟨rfl, Or.inl ((size_aF hk).le.trans (by omega))⟩)
  · rcases run_kind _ _ g hg with h | h <;> simp [h]
  · simp only [claCarryGates, List.mem_flatMap, List.mem_range] at hg
    obtain ⟨i, hi, hg⟩ := hg
    split at hg
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> simp [Gate.and, Gate.or]
    · simp at hg
  · simp only [claSumGates, List.mem_map, List.mem_range] at hg
    obtain ⟨i, hi, rfl⟩ := hg
    exact Or.inr (Or.inr ⟨rfl, Or.inr (size_xor_ab hi).le⟩)

/-- **PolyAdd Thm. 4 for any prefix network.** Symbolic simulation costs at most
`(5n + 3·#nodes) · K · 5 (6n+5)²`. Every gate has at most two large `ite`
arguments (`claGates_kind`). -/
theorem cla_simCost_le (hn : 0 < n) (C : IteCost (2 * n + 1)) :
    simCost C (claGates n nodes) ≤ (5 * n + 3 * nodes.length) * (C.K * (5 * (6 * n + 5) ^ 2)) :=
  (simCost_le_of_weight C _ fun g hg =>
    Gate.weight_le_sq (claGates_sizeLe hn g hg) (claGates_kind g hg)).trans
    (Nat.mul_le_mul_right _ claGates_length_le)

/-- The uniform bound of Remark 2 (`simCost_le`): degree 4 times `log n`. -/
theorem cla_simCost_le_uniform (hn : 0 < n) (C : IteCost (2 * n + 1)) :
    simCost C (claGates n nodes) ≤ (5 * n + 3 * nodes.length) * (C.K * (6 * n + 5) ^ 3) :=
  (simCost_le C _ (claGates_sizeLe hn)).trans (Nat.mul_le_mul_right _ claGates_length_le)

/-! ## The Sklansky network -/

/-- The Sklansky network for the `2ʲ` bits starting at `b`: both halves
recursively, then every prefix of the upper half is combined with the whole
lower half. -/
def sklansky : ℕ → ℕ → List PNode
  | 0, _ => []
  | j + 1, b =>
    sklansky j b ++ sklansky j (b + 2 ^ j) ++
      (List.range (2 ^ j)).map fun t => ⟨b + 2 ^ j + t, b + 2 ^ j, b⟩

theorem sklansky_length (j b : ℕ) : 2 * (sklansky j b).length = j * 2 ^ j := by
  induction j generalizing b with
  | zero => rfl
  | succ j ih =>
    simp only [sklansky, List.length_append, List.length_map, List.length_range]
    have := ih b
    have := ih (b + 2 ^ j)
    rw [pow_succ]
    nlinarith

/-- After the Sklansky network, all prefixes `[b, b+t]` of the block are
available, provided all leaves of the block are. -/
theorem sklansky_avail {m : ℕ} (j b : ℕ) (A : Avail m)
    (hleaf : ∀ x, b ≤ x → x < b + 2 ^ j → A x x ≠ none) :
    ∀ t < 2 ^ j, (run A (sklansky j b)).1 (b + t) b ≠ none := by
  induction j generalizing b A with
  | zero =>
    intro t ht
    obtain rfl : t = 0 := by simpa using ht
    exact hleaf b le_rfl (by simp)
  | succ j ih =>
    intro t ht
    rw [pow_succ] at ht hleaf
    simp only [sklansky, run_append]
    set A1 := (run A (sklansky j b)).1
    set A2 := (run A1 (sklansky j (b + 2 ^ j))).1
    have h1 : ∀ t < 2 ^ j, A1 (b + t) b ≠ none := ih b A fun x h1 h2 => hleaf x h1 (by omega)
    have h2 : ∀ t < 2 ^ j, A2 (b + 2 ^ j + t) (b + 2 ^ j) ≠ none :=
      ih (b + 2 ^ j) A1 fun x h1 h2 => run_mono (hleaf x (by omega) (by omega))
    by_cases htj : t < 2 ^ j
    · exact run_mono (run_mono (h1 t htj))
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt htj)
      have := run_avail (A := A2)
        (nds := (List.range (2 ^ j)).map fun t => (⟨b + 2 ^ j + t, b + 2 ^ j, b⟩ : PNode))
        (by
          simp only [List.mem_map, List.mem_range]
          rintro _ ⟨s, hs, rfl⟩
          have hpos : 0 < 2 ^ j := Nat.pow_pos (by norm_num)
          refine ⟨⟨by simp [hpos], by simp⟩, h2 s hs, ?_⟩
          have := run_mono (nds := sklansky j (b + 2 ^ j)) (h1 (2 ^ j - 1) (by omega))
          simpa [show b + 2 ^ j - 1 = b + (2 ^ j - 1) by omega] using this)
        ⟨b + 2 ^ j + t, b + 2 ^ j, b⟩ (by simp; omega)
      simpa [Nat.add_assoc] using this

/-- The Sklansky network computes every prefix of a `2ᵏ`-bit adder. -/
theorem sklansky_complete (k : ℕ) : Complete (2 ^ k) (sklansky k 0) := by
  intro i hi
  have := sklansky_avail k 0 (leafAvail (2 ^ k)) (fun x _ hx => by
    simp [leafAvail]; omega) i (by simpa using hi)
  simpa [claAvail] using this

/-- **PolyAdd Thm. 4.** Symbolic simulation of the `2ᵏ`-bit carry-lookahead adder with
the Sklansky network costs at most `2ᵏ (3k+5) · K · 5 (6·2ᵏ+5)²`, that is
`O(n³ log n)`. -/
theorem sklansky_simCost_le (k : ℕ) (C : IteCost (2 * 2 ^ k + 1)) :
    simCost C (claGates (2 ^ k) (sklansky k 0)) ≤
      2 ^ k * (3 * k + 5) * (C.K * (5 * (6 * 2 ^ k + 5) ^ 2)) := by
  refine (cla_simCost_le (Nat.pow_pos (by norm_num)) C).trans (Nat.mul_le_mul_right _ ?_)
  have := sklansky_length k 0
  nlinarith [Nat.pow_pos (n := k) (show 0 < 2 by norm_num)]

/-- The Sklansky adder computes `a + b + cin`. -/
theorem sklansky_correct (k : ℕ) (x : Fin (2 * 2 ^ k + 1) → Bool) :
    num (fun i => claSum (2 ^ k) (sklansky k 0) i x) 0 (2 ^ k) +
        2 ^ 2 ^ k * (claCarry (2 ^ k) (sklansky k 0) (2 ^ k - 1) x).toNat =
      num (aw (get x)) 0 (2 ^ k) + num (bw (get x)) 0 (2 ^ k) + (get x 0).toNat :=
  cla_correct (sklansky_complete k) (Nat.pow_pos (by norm_num)) x

end PfvAdders.Adder
