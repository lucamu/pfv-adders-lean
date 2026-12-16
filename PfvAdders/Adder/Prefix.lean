module

public import PfvAdders.Adder.CLA

@[expose] public section

/-!
# Further prefix networks: Kogge–Stone, Brent–Kung, Ladner–Fischer, serial

`cla_simCost_le` bounds the cost of
the carry-lookahead adder for *any* prefix network by
`(5n + 3·#nodes) · K · 5 (6n+5)²`. So every network needs only two facts:
it is complete (it computes every prefix `[0, i]`) and its node count.

| network | nodes | cost |
|---|---|---|
| Sklansky = Ladner–Fischer with no extra depth (`CLA.lean`) | `k·2ᵏ⁻¹` | `O(n³ log n)` |
| Kogge–Stone | `≤ k·n` | `O(n³ log n)` |
| Brent–Kung | `2ᵏ⁺¹ − k − 2` | `O(n³)` |
| Ladner–Fischer, `r` levels (`r = 0`: Sklansky, `r ≥ k`: Brent–Kung) | between the two | — |
| serial | `n − 1` | `O(n³)` |

The published analyses price `∘` as one product `|G_u|·|P_u|·|G_l|` and get
`O(n⁴)` for these networks. Here `∘` is its two real `ite` calls,
`t = P_u · G_l` and `G = G_u + t`, and `|t| ≤ |P_u| + |G_l|`
(`size_prop_and_gen_le`). So each node costs `O(n²)`.

The costs here use the uniform operand bound. With the exact operand sizes
every network, Ladner–Fischer included, costs `O(n³)`: see `SpanCost.lean`.
-/

namespace PfvAdders.Adder

open BDD

/-! ## Kogge–Stone -/

/-- Level `l` of Kogge–Stone: for every bit `i = 2ˡ + t < n`, combine
`[t+1, i]` with `[t+1-2ˡ, t]` (indices truncated at `0`). -/
def ksLevel (n l : ℕ) : List PNode :=
  (List.range (n - 2 ^ l)).map fun t => ⟨2 ^ l + t, t + 1, t + 1 - 2 ^ l⟩

/-- The first `l` levels of the Kogge–Stone network for `n` bits. -/
def koggeStone (n : ℕ) : ℕ → List PNode
  | 0 => []
  | l + 1 => koggeStone n l ++ ksLevel n l

lemma ksLevel_length (n l : ℕ) : (ksLevel n l).length = n - 2 ^ l := by simp [ksLevel]

lemma koggeStone_length_le (n l : ℕ) : (koggeStone n l).length ≤ l * n := by
  induction l with
  | zero => simp [koggeStone]
  | succ l ih =>
    simp only [koggeStone, List.length_append, ksLevel_length]
    rw [Nat.succ_mul]
    exact Nat.add_le_add ih (Nat.sub_le _ _)

/-- After `l` levels, every bit `i` has the pair of the `2ˡ` bits ending at
`i` (fewer near bit 0). -/
def KSInv {m : ℕ} (A : Avail m) (n l : ℕ) : Prop := ∀ i < n, A i (i + 1 - 2 ^ l) ≠ none

lemma ksLevel_inv {m : ℕ} {A : Avail m} {n l : ℕ} (h : KSInv A n l) :
    KSInv (run A (ksLevel n l)).1 n (l + 1) := by
  intro i hi
  have hpos : 0 < 2 ^ l := Nat.pow_pos (by norm_num)
  have h2 : 2 ^ (l + 1) = 2 * 2 ^ l := by rw [pow_succ]; ring
  by_cases hil : i < 2 ^ l
  · have := run_mono (nds := ksLevel n l) (h i hi)
    rwa [show i + 1 - 2 ^ l = i + 1 - 2 ^ (l + 1) by omega] at this
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hil)
    have := run_avail (A := A) (nds := ksLevel n l)
      (by
        simp only [ksLevel, List.mem_map, List.mem_range]
        rintro _ ⟨s, hs, rfl⟩
        refine ⟨⟨by simp; omega, by simp⟩, ?_, ?_⟩
        · have := h (2 ^ l + s) (by omega)
          simpa [show 2 ^ l + s + 1 - 2 ^ l = s + 1 by omega] using this
        · simpa using h s (by omega))
      ⟨2 ^ l + t, t + 1, t + 1 - 2 ^ l⟩ (by simp [ksLevel]; omega)
    simpa [show 2 ^ l + t + 1 - 2 ^ (l + 1) = t + 1 - 2 ^ l by omega] using this

lemma koggeStone_inv {m : ℕ} {A : Avail m} {n : ℕ} (h : KSInv A n 0) (l : ℕ) :
    KSInv (run A (koggeStone n l)).1 n l := by
  induction l with
  | zero => simpa [koggeStone, run] using h
  | succ l ih =>
    rw [koggeStone, run_append]
    exact ksLevel_inv ih

/-- Kogge–Stone with `k` levels is complete for every `n ≤ 2ᵏ`. -/
theorem koggeStone_complete {n k : ℕ} (hn : n ≤ 2 ^ k) : Complete n (koggeStone n k) := by
  intro i hi
  have h0 : KSInv (leafAvail n) n 0 := fun i hi => by simp [leafAvail, hi]
  have := koggeStone_inv h0 k i hi
  simpa [claAvail, show i + 1 - 2 ^ k = 0 by omega] using this

/-- **Kogge–Stone.** Cost `≤ (3k+5) n · K · 5 (6n+5)²` for `n ≤ 2ᵏ`,
that is `O(n³ log n)`. -/
theorem koggeStone_simCost_le {n k : ℕ} (hn : 0 < n) (C : IteCost (2 * n + 1)) :
    simCost C (claGates n (koggeStone n k)) ≤ (3 * k + 5) * n * (C.K * (5 * (6 * n + 5) ^ 2)) := by
  refine (cla_simCost_le hn C).trans (Nat.mul_le_mul_right _ ?_)
  have := koggeStone_length_le n k
  nlinarith

/-- The Kogge–Stone adder computes `a + b + cin`. -/
theorem koggeStone_correct {n k : ℕ} (hn : 0 < n) (hk : n ≤ 2 ^ k) (x : Fin (2 * n + 1) → Bool) :
    num (fun i => claSum n (koggeStone n k) i x) 0 n +
        2 ^ n * (claCarry n (koggeStone n k) (n - 1) x).toNat =
      num (aw (get x)) 0 n + num (bw (get x)) 0 n + (get x 0).toNat :=
  cla_correct (koggeStone_complete hk) hn x

/-! ## Brent–Kung -/

/-- Up-sweep: combine block `2u+1` with block `2u` (blocks of `s` bits from `b`). -/
def bkUp (j b s : ℕ) : List PNode :=
  (List.range (2 ^ j)).map fun u => ⟨b + (2 * u + 2) * s - 1, b + (2 * u + 1) * s, b + 2 * u * s⟩

/-- Down-sweep: complete the prefixes that end at an even block. -/
def bkDown (j b s : ℕ) : List PNode :=
  (List.range (2 ^ j - 1)).map fun v => ⟨b + (2 * v + 3) * s - 1, b + (2 * v + 2) * s, b⟩

/-- Brent–Kung on `2ʲ` blocks of `s` bits starting at `b`: pair neighbouring
blocks (up-sweep), recurse on the `2ʲ⁻¹` blocks of `2s` bits, then complete
the prefixes that end in the middle of a pair (down-sweep). -/
def bk : ℕ → ℕ → ℕ → List PNode
  | 0, _, _ => []
  | j + 1, b, s => bkUp j b s ++ bk j b (2 * s) ++ bkDown j b s

/-- The Brent–Kung network for `2ᵏ` bits. -/
def brentKung (k : ℕ) : List PNode := bk k 0 1

lemma bk_length (j b s : ℕ) : (bk j b s).length + j + 2 = 2 ^ (j + 1) := by
  induction j generalizing s with
  | zero => simp [bk]
  | succ j ih =>
    have := ih (2 * s)
    have hpos : 0 < 2 ^ j := Nat.pow_pos (by norm_num)
    simp only [bk, bkUp, bkDown, List.length_append, List.length_map, List.length_range]
    rw [pow_succ, pow_succ] at *
    omega

/-- Brent–Kung has `2ᵏ⁺¹ − k − 2` nodes, fewer than `2n`. -/
theorem brentKung_length (k : ℕ) : (brentKung k).length + k + 2 = 2 ^ (k + 1) := bk_length k 0 1

/-- The `2ʲ` blocks `[b + u s, b + (u+1) s - 1]` are available. -/
def BlocksAvail {m : ℕ} (A : Avail m) (j b s : ℕ) : Prop :=
  ∀ u < 2 ^ j, A (b + (u + 1) * s - 1) (b + u * s) ≠ none

/-- The `2ʲ` prefixes `[b, b + (u+1) s - 1]` are available. -/
def PrefixesAvail {m : ℕ} (A : Avail m) (j b s : ℕ) : Prop :=
  ∀ u < 2 ^ j, A (b + (u + 1) * s - 1) b ≠ none

/-- One Brent–Kung level around any inner network `N` that turns the `2ʲ`
blocks of `2s` bits into prefixes: up-sweep, `N`, down-sweep turn the `2ʲ⁺¹`
blocks of `s` bits into prefixes. Shared by Brent–Kung and Ladner–Fischer. -/
theorem sweep_avail {m : ℕ} (j b : ℕ) {s : ℕ} (hs : 0 < s) (N : List PNode)
    (hN : ∀ A : Avail m, BlocksAvail A j b (2 * s) → PrefixesAvail (run A N).1 j b (2 * s))
    (A : Avail m) (hblk : BlocksAvail A (j + 1) b s) :
    PrefixesAvail (run A (bkUp j b s ++ N ++ bkDown j b s)).1 (j + 1) b s := by
  intro u hu
  have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
  unfold BlocksAvail at hblk
  rw [hpow] at hu hblk
  simp only [run_append]
  set P := bkUp j b s
  set F := bkDown j b s
  set A1 := (run A P).1
  set A2 := (run A1 N).1
  -- Up-sweep: the blocks of `2s` bits.
  have hA1 : BlocksAvail A1 j b (2 * s) := by
    intro u hu
    have := run_avail (A := A) (nds := P)
      (by
        simp only [P, bkUp, List.mem_map, List.mem_range]
        rintro _ ⟨w, hw, rfl⟩
        have e1 : (2 * w + 1) * s = 2 * w * s + s := by ring
        have e2 : (2 * w + 2) * s = (2 * w + 1) * s + s := by ring
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
        · simp only; omega
        · simp only; omega
        · have := hblk (2 * w + 1) (by omega)
          simpa [show (2 * w + 1 + 1) * s = (2 * w + 2) * s by ring] using this
        · have := hblk (2 * w) (by omega)
          simpa [show b + (2 * w + 1) * s - 1 = b + (2 * w + 1) * s - 1 from rfl] using this)
      ⟨b + (2 * u + 2) * s - 1, b + (2 * u + 1) * s, b + 2 * u * s⟩
      (by simp only [P, bkUp, List.mem_map, List.mem_range]; exact ⟨u, hu, rfl⟩)
    simpa [show (u + 1) * (2 * s) = (2 * u + 2) * s by ring,
      show u * (2 * s) = 2 * u * s by ring] using this
  -- The inner network: the prefixes that end at a pair boundary.
  have hA2 := hN A1 hA1
  -- Down-sweep.
  have hF := run_avail (A := A2) (nds := F)
    (by
      simp only [F, bkDown, List.mem_map, List.mem_range]
      rintro _ ⟨v, hv, rfl⟩
      have e1 : (2 * v + 2) * s = (2 * v + 1) * s + s := by ring
      have e2 : (2 * v + 3) * s = (2 * v + 2) * s + s := by ring
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · simp only; omega
      · simp only; omega
      · have := run_mono (nds := N) (run_mono (nds := P) (hblk (2 * v + 2) (by omega)))
        simpa [show (2 * v + 2 + 1) * s = (2 * v + 3) * s by ring] using this
      · have := hA2 v (by omega)
        simpa [show (v + 1) * (2 * s) = (2 * v + 2) * s by ring] using this)
  rcases Nat.even_or_odd u with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · rcases w with _ | v
    · -- `u = 0`: the first block is a prefix.
      exact run_mono (run_mono (run_mono (by simpa using hblk 0 (by omega))))
    · have := hF ⟨b + (2 * v + 3) * s - 1, b + (2 * v + 2) * s, b⟩
        (by simp only [F, bkDown, List.mem_map, List.mem_range]; exact ⟨v, by omega, rfl⟩)
      simpa [show (v + 1 + (v + 1) + 1) * s = (2 * v + 3) * s by ring] using this
  · have := run_mono (nds := F) (hA2 w (by omega))
    simpa [show (2 * w + 1 + 1) * s = (w + 1) * (2 * s) by ring] using this

/-- With no node, one block is already a prefix. -/
lemma prefixesAvail_zero {m : ℕ} {A : Avail m} {b s : ℕ} (h : BlocksAvail A 0 b s) :
    PrefixesAvail (run A []).1 0 b s := by
  intro u hu
  obtain rfl : u = 0 := by simpa using hu
  simpa [run] using h 0 (by simp)

/-- If the `2ʲ` blocks `[b + u s, b + (u+1) s - 1]` are available, then after
`bk j b s` all prefixes `[b, b + (u+1) s - 1]` are. -/
theorem bk_avail {m : ℕ} (j b : ℕ) {s : ℕ} (hs : 0 < s) (A : Avail m)
    (hblk : BlocksAvail A j b s) : PrefixesAvail (run A (bk j b s)).1 j b s := by
  induction j generalizing s A with
  | zero => exact prefixesAvail_zero hblk
  | succ j ih => exact sweep_avail j b hs _ (fun A h => ih (by omega) A h) A hblk

/-- The Brent–Kung network computes every prefix of a `2ᵏ`-bit adder. -/
theorem brentKung_complete (k : ℕ) : Complete (2 ^ k) (brentKung k) := by
  intro i hi
  have := bk_avail k 0 Nat.one_pos (leafAvail (2 ^ k))
    (fun u hu => by simp [leafAvail]; omega) i hi
  simpa [claAvail, brentKung] using this

/-- **Brent–Kung.** Cost `≤ 11·2ᵏ · K · 5 (6·2ᵏ+5)²`, that is `O(n³)`. -/
theorem brentKung_simCost_le (k : ℕ) (C : IteCost (2 * 2 ^ k + 1)) :
    simCost C (claGates (2 ^ k) (brentKung k)) ≤
      11 * 2 ^ k * (C.K * (5 * (6 * 2 ^ k + 5) ^ 2)) := by
  refine (cla_simCost_le (Nat.pow_pos (by norm_num)) C).trans (Nat.mul_le_mul_right _ ?_)
  have := bk_length k 0 1
  rw [pow_succ] at this
  simp only [brentKung]
  omega

/-- The Brent–Kung adder computes `a + b + cin`. -/
theorem brentKung_correct (k : ℕ) (x : Fin (2 * 2 ^ k + 1) → Bool) :
    num (fun i => claSum (2 ^ k) (brentKung k) i x) 0 (2 ^ k) +
        2 ^ 2 ^ k * (claCarry (2 ^ k) (brentKung k) (2 ^ k - 1) x).toNat =
      num (aw (get x)) 0 (2 ^ k) + num (bw (get x)) 0 (2 ^ k) + (get x 0).toNat :=
  cla_correct (brentKung_complete k) (Nat.pow_pos (by norm_num)) x

/-! ## Ladner–Fischer -/

/-- Sklansky on `2ʲ` blocks of `s` bits starting at `b` (`sklansky` is the
case `s = 1`): both halves, then every prefix of the upper half with the
whole lower half. -/
def sklS : ℕ → ℕ → ℕ → List PNode
  | 0, _, _ => []
  | j + 1, b, s =>
    sklS j b s ++ sklS j (b + 2 ^ j * s) s ++
      (List.range (2 ^ j)).map fun t => ⟨b + (2 ^ j + t + 1) * s - 1, b + 2 ^ j * s, b⟩

theorem sklS_avail {m : ℕ} (j b : ℕ) {s : ℕ} (hs : 0 < s) (A : Avail m)
    (hblk : BlocksAvail A j b s) : PrefixesAvail (run A (sklS j b s)).1 j b s := by
  induction j generalizing b A with
  | zero => exact prefixesAvail_zero hblk
  | succ j ih =>
    intro u hu
    have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
    have hpos : 0 < 2 ^ j := Nat.pow_pos (by norm_num)
    unfold BlocksAvail at hblk
    rw [hpow] at hu hblk
    simp only [sklS, run_append]
    set A1 := (run A (sklS j b s)).1
    set A2 := (run A1 (sklS j (b + 2 ^ j * s) s)).1
    have h1 : PrefixesAvail A1 j b s := ih b A fun u hu => hblk u (by omega)
    have h2 : PrefixesAvail A2 j (b + 2 ^ j * s) s := ih (b + 2 ^ j * s) A1 fun u hu => by
      rw [show b + 2 ^ j * s + (u + 1) * s = b + (2 ^ j + u + 1) * s by ring,
        show b + 2 ^ j * s + u * s = b + (2 ^ j + u) * s by ring]
      exact run_mono (hblk (2 ^ j + u) (by omega))
    by_cases hlt : u < 2 ^ j
    · exact run_mono (run_mono (h1 u hlt))
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hlt)
      have hjs : 0 < 2 ^ j * s := Nat.mul_pos hpos hs
      have := run_avail (A := A2)
        (nds := (List.range (2 ^ j)).map
          fun t => (⟨b + (2 ^ j + t + 1) * s - 1, b + 2 ^ j * s, b⟩ : PNode))
        (by
          simp only [List.mem_map, List.mem_range]
          rintro _ ⟨w, hw, rfl⟩
          have e : (2 ^ j + w + 1) * s = 2 ^ j * s + w * s + s := by ring
          refine ⟨⟨by simp only; omega, by simp only; omega⟩, ?_, ?_⟩
          · have := h2 w hw
            simpa [show b + 2 ^ j * s + (w + 1) * s = b + (2 ^ j + w + 1) * s by ring] using this
          · have := run_mono (nds := sklS j (b + 2 ^ j * s) s) (h1 (2 ^ j - 1) (by omega))
            simpa [Nat.sub_add_cancel hpos] using this)
        ⟨b + (2 ^ j + t + 1) * s - 1, b + 2 ^ j * s, b⟩
        (List.mem_map.2 ⟨t, List.mem_range.2 (by omega), rfl⟩)
      simpa [Nat.add_assoc] using this

/-- The Ladner–Fischer family: `r` Brent–Kung levels (up-sweep … down-sweep)
around a Sklansky network on blocks of `2ʳ` bits. `r = 0` is Sklansky,
`r ≥ k` is Brent–Kung, and `r = 1` is the classic Ladner–Fischer adder
(depth `k + 1`, about half of Sklansky's nodes). -/
def lf : ℕ → ℕ → ℕ → ℕ → List PNode
  | 0, j, b, s => sklS j b s
  | _ + 1, 0, _, _ => []
  | r + 1, j + 1, b, s => bkUp j b s ++ lf r j b (2 * s) ++ bkDown j b s

theorem lf_avail {m : ℕ} (r j b : ℕ) {s : ℕ} (hs : 0 < s) (A : Avail m)
    (hblk : BlocksAvail A j b s) : PrefixesAvail (run A (lf r j b s)).1 j b s := by
  induction r generalizing j s A with
  | zero => exact sklS_avail j b hs A hblk
  | succ r ih =>
    cases j with
    | zero => exact prefixesAvail_zero hblk
    | succ j => exact sweep_avail j b hs _ (fun A h => ih j (by omega) A h) A hblk

/-- The Ladner–Fischer network with `r` Brent–Kung levels for `2ᵏ` bits. -/
def ladnerFischer (r k : ℕ) : List PNode := lf r k 0 1

/-- Every member of the Ladner–Fischer family is complete. -/
theorem ladnerFischer_complete (r k : ℕ) : Complete (2 ^ k) (ladnerFischer r k) := by
  intro i hi
  have := lf_avail r k 0 Nat.one_pos (leafAvail (2 ^ k))
    (fun u hu => by simp [leafAvail]; omega) i hi
  simpa [claAvail, ladnerFischer] using this

/-- The Ladner–Fischer adder computes `a + b + cin`. -/
theorem ladnerFischer_correct (r k : ℕ) (x : Fin (2 * 2 ^ k + 1) → Bool) :
    num (fun i => claSum (2 ^ k) (ladnerFischer r k) i x) 0 (2 ^ k) +
        2 ^ 2 ^ k * (claCarry (2 ^ k) (ladnerFischer r k) (2 ^ k - 1) x).toNat =
      num (aw (get x)) 0 (2 ^ k) + num (bw (get x)) 0 (2 ^ k) + (get x 0).toNat :=
  cla_correct (ladnerFischer_complete r k) (Nat.pow_pos (by norm_num)) x

/-! ## Serial prefix -/

/-- The serial prefix network: `[0, i+1] = [i+1, i+1] ∘ [0, i]`. -/
def serialPrefix (n : ℕ) : List PNode :=
  (List.range (n - 1)).map fun i => ⟨i + 1, i + 1, 0⟩

theorem serialPrefix_complete (n : ℕ) : Complete n (serialPrefix n) := by
  suffices h : ∀ r ≤ n - 1, ∀ i < n, i ≤ r →
      (run (leafAvail n) ((List.range r).map fun i => (⟨i + 1, i + 1, 0⟩ : PNode))).1 i 0 ≠ none by
    intro i hi
    exact h (n - 1) le_rfl i hi (by omega)
  intro r
  induction r with
  | zero =>
    intro _ i hi hir
    obtain rfl : i = 0 := by omega
    simp [run, leafAvail, hi]
  | succ r ih =>
    intro hr i hi hir
    rw [List.range_succ, List.map_append, run_append]
    by_cases h : i ≤ r
    · exact run_mono (ih (by omega) i hi h)
    · obtain rfl : i = r + 1 := by omega
      have := run_avail (A := (run (leafAvail n) ((List.range r).map
          fun i => (⟨i + 1, i + 1, 0⟩ : PNode))).1) (nds := [⟨r + 1, r + 1, 0⟩])
        (by
          simp only [List.mem_singleton]
          rintro _ rfl
          refine ⟨⟨Nat.succ_pos r, le_rfl⟩, ?_, by simpa using ih (by omega) r (by omega) le_rfl⟩
          exact run_mono (by simp [leafAvail]; omega))
        ⟨r + 1, r + 1, 0⟩ (by simp)
      simpa [run] using this

/-- The serial prefix adder: cost `≤ 8n · K · 5 (6n+5)²`, that is `O(n³)`.
The network itself costs only `O(n²)` (`serialPrefix_weight`); the output
stage `cᵢ = G + P·cin`, `sᵢ = pᵢ ⊕ c_{i-1}` is `Θ(n³)` in the product
model whatever the network. -/
theorem serialPrefix_simCost_le {n : ℕ} (hn : 0 < n) (C : IteCost (2 * n + 1)) :
    simCost C (claGates n (serialPrefix n)) ≤ 8 * n * (C.K * (5 * (6 * n + 5) ^ 2)) := by
  refine (cla_simCost_le hn C).trans (Nat.mul_le_mul_right _ ?_)
  simp only [serialPrefix, List.length_map, List.length_range]
  omega

end PfvAdders.Adder
