module

public import PfvAdders.Adder.RCA
public import PfvAdders.Adder.CoSA
public import PfvAdders.Adder.SpanCost
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

/-!
# The cost bounds as `O(·)` statements with one constant `K`

The cost theorems take one cost model
`C : IteCost m` for a fixed number of variables `m = 2n + 1`, so their
constant `C.K` could depend on `n`. "Polynomial" needs one `K` for all
widths. `IteCostFamily` is a cost model for every `m` with a shared `K`, and
below each adder's simulation cost is `O(·)` of a polynomial in the
Mathlib sense (`Asymptotics.IsBigO` along `atTop`).

| adder | cost |
|---|---|
| RCA | `O(n²)` |
| CoSA (`n = 2ᵏ`) | `O(n⁴)` |
| CLA, Sklansky (`n = 2ᵏ`) | `O(n³ log n)`; `O(n³)` from exact sizes |
| CLA, Kogge–Stone (any `n`) | `O(n³ log n)`; `O(n³)` from exact sizes |
| CLA, Ladner–Fischer (`r` fixed, `n = 2^{i+r}`) | `O(n³)` from exact sizes |
| CLA, Brent–Kung (`n = 2ᵏ`) | `O(n³)` |
| CLA, serial prefix (any `n`) | `O(n³)` |

For `n = 2ᵏ` the statements are indexed by `k`; `log n` is then `k`. The
`O(n³ log n)` statements use the uniform operand bound (`cla_simCost_le`),
the `O(n³)` ones the exact operand sizes (`SpanCost.lean`).
-/

namespace PfvAdders.Adder

open BDD Filter Asymptotics

/-- A cost model for every number of variables, with one constant `K`. -/
structure IteCostFamily where
  cost : ∀ {m : ℕ}, BoolFun m → BoolFun m → BoolFun m → ℕ
  K : ℕ
  cost_le : ∀ {m : ℕ} (F G H : BoolFun m), cost F G H ≤ K * (nodes F * nodes G * nodes H)

/-- The family's model for `m` variables. -/
def IteCostFamily.at (C : IteCostFamily) (m : ℕ) : IteCost m := ⟨C.cost, C.K, C.cost_le⟩

@[simp] lemma IteCostFamily.at_K (C : IteCostFamily) (m : ℕ) : (C.at m).K = C.K := rfl

/-- A bound `f n ≤ c · g n` for all large `n`, in `ℕ`, gives `f = O(g)` over `ℝ`. -/
lemma isBigO_of_nat_le {f g : ℕ → ℕ} (c N : ℕ) (h : ∀ n ≥ N, f n ≤ c * g n) :
    (fun n => (f n : ℝ)) =O[atTop] fun n => (g n : ℝ) := by
  refine IsBigO.of_bound (c : ℝ) ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  simp only [Real.norm_natCast]
  exact_mod_cast h n hn

variable (C : IteCostFamily)

/-- **RCA.** `O(n²)`. -/
theorem rca_isBigO :
    (fun n => (simCost (C.at (2 * n + 1)) (rcaGates n) : ℝ)) =O[atTop] fun n => (n : ℝ) ^ 2 := by
  have := isBigO_of_nat_le (f := fun n => simCost (C.at (2 * n + 1)) (rcaGates n))
    (g := fun n => n ^ 2) (6 * C.K * 25 * 8) 1 fun n hn => by
      refine (rca_simCost_le (C.at _)).trans ?_
      simp only [IteCostFamily.at_K]
      have h1 : 3 * n + 5 ≤ 8 * n := by omega
      calc 6 * n * (C.K * (25 * (3 * n + 5))) = 6 * C.K * 25 * (n * (3 * n + 5)) := by ring
        _ ≤ 6 * C.K * 25 * (n * (8 * n)) := by gcongr
        _ = 6 * C.K * 25 * 8 * n ^ 2 := by ring
  simpa using this

/-- **CoSA.** `O(n⁴)` for `n = 2ᵏ` (without `log n`: `cosa_simCost_le_pow`). -/
theorem cosa_isBigO :
    (fun k => (simCost (C.at (2 * 2 ^ k + 1)) (cosaGates k) : ℝ)) =O[atTop]
      fun k => ((2 : ℝ) ^ k) ^ 4 := by
  have := isBigO_of_nat_le (f := fun k => simCost (C.at (2 * 2 ^ k + 1)) (cosaGates k))
    (g := fun k => (2 ^ k) ^ 4) (C.K * 1524) 0 fun k _ => by
      refine (cosa_simCost_le_pow k (C.at _)).trans (le_of_eq ?_)
      simp only [IteCostFamily.at_K]
      rw [show (16 : ℕ) ^ k = (2 ^ k) ^ 4 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
      ring
  simpa using this

/-- Shared step for the prefix adders: `a · K · 5 (6n+5)²` with `a ≤ α g'`. -/
private lemma prefix_bound {n a α g' : ℕ} (K : ℕ) (hn : 1 ≤ n) (ha : a ≤ α * g') :
    a * (K * (5 * (6 * n + 5) ^ 2)) ≤ α * K * 5 * 11 ^ 2 * (g' * n ^ 2) := by
  have h : 6 * n + 5 ≤ 11 * n := by omega
  calc a * (K * (5 * (6 * n + 5) ^ 2)) ≤ (α * g') * (K * (5 * (11 * n) ^ 2)) := by gcongr
    _ = α * K * 5 * 11 ^ 2 * (g' * n ^ 2) := by ring

/-- **Sklansky.** `O(n³ log n)` for `n = 2ᵏ`. -/
theorem sklansky_isBigO :
    (fun k => (simCost (C.at (2 * 2 ^ k + 1)) (claGates (2 ^ k) (sklansky k 0)) : ℝ)) =O[atTop]
      fun k => ((2 : ℝ) ^ k) ^ 3 * k := by
  have := isBigO_of_nat_le
    (f := fun k => simCost (C.at (2 * 2 ^ k + 1)) (claGates (2 ^ k) (sklansky k 0)))
    (g := fun k => (2 ^ k) ^ 3 * k) (8 * C.K * 5 * 11 ^ 2) 1 fun k hk => by
      refine (sklansky_simCost_le k (C.at _)).trans ?_
      simp only [IteCostFamily.at_K]
      refine (prefix_bound (α := 8) (g' := 2 ^ k * k) C.K Nat.one_le_two_pow ?_).trans
        (le_of_eq (by ring))
      calc 2 ^ k * (3 * k + 5) ≤ 2 ^ k * (8 * k) := by gcongr; omega
        _ = 8 * (2 ^ k * k) := by ring
  simpa using this

/-- **Brent–Kung.** `O(n³)` for `n = 2ᵏ`. -/
theorem brentKung_isBigO :
    (fun k => (simCost (C.at (2 * 2 ^ k + 1)) (claGates (2 ^ k) (brentKung k)) : ℝ)) =O[atTop]
      fun k => ((2 : ℝ) ^ k) ^ 3 := by
  have := isBigO_of_nat_le
    (f := fun k => simCost (C.at (2 * 2 ^ k + 1)) (claGates (2 ^ k) (brentKung k)))
    (g := fun k => (2 ^ k) ^ 3) (11 * C.K * 5 * 11 ^ 2) 0 fun k _ => by
      refine (brentKung_simCost_le k (C.at _)).trans ?_
      simp only [IteCostFamily.at_K]
      refine (prefix_bound (α := 11) (g' := 2 ^ k) C.K Nat.one_le_two_pow (le_refl _)).trans
        (le_of_eq (by ring))
  simpa using this

/-- **Serial prefix.** `O(n³)`. -/
theorem serialPrefix_isBigO :
    (fun n => (simCost (C.at (2 * n + 1)) (claGates n (serialPrefix n)) : ℝ)) =O[atTop]
      fun n => (n : ℝ) ^ 3 := by
  have := isBigO_of_nat_le
    (f := fun n => simCost (C.at (2 * n + 1)) (claGates n (serialPrefix n)))
    (g := fun n => n ^ 3) (8 * C.K * 5 * 11 ^ 2) 1 fun n hn => by
      refine (serialPrefix_simCost_le hn (C.at _)).trans ?_
      simp only [IteCostFamily.at_K]
      refine (prefix_bound (α := 8) (g' := n) C.K hn (le_refl _)).trans (le_of_eq (by ring))
  simpa using this

/-- **Kogge–Stone.** With `⌈log₂ n⌉` levels, the cost is `O(n³ ⌈log₂ n⌉)`
for every width `n`. -/
theorem koggeStone_isBigO_clog :
    (fun n => (simCost (C.at (2 * n + 1)) (claGates n (koggeStone n (Nat.clog 2 n))) : ℝ))
      =O[atTop] fun n => (n : ℝ) ^ 3 * Nat.clog 2 n := by
  have := isBigO_of_nat_le
    (f := fun n => simCost (C.at (2 * n + 1)) (claGates n (koggeStone n (Nat.clog 2 n))))
    (g := fun n => n ^ 3 * Nat.clog 2 n) (8 * C.K * 5 * 11 ^ 2) 2 fun n hn => by
      refine (koggeStone_simCost_le (by omega) (C.at _)).trans ?_
      simp only [IteCostFamily.at_K]
      have hc : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by norm_num) (by omega)
      refine (prefix_bound (α := 8) (g' := n * Nat.clog 2 n) C.K (by omega) ?_).trans
        (le_of_eq (by ring))
      calc (3 * Nat.clog 2 n + 5) * n ≤ (8 * Nat.clog 2 n) * n := by gcongr; omega
        _ = 8 * (n * Nat.clog 2 n) := by ring
  simpa using this

/-- `⌈log₂ n⌉ = O(log n)`. -/
lemma clog_isBigO_log : (fun n => (Nat.clog 2 n : ℝ)) =O[atTop] fun n => Real.log n := by
  refine IsBigO.of_bound (2 / Real.log 2) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hlogn : 0 < Real.log n := Real.log_pos hn1
  rw [Real.norm_natCast, Real.norm_of_nonneg hlogn.le]
  -- `2 ^ (⌈log₂ n⌉ - 1) < n`, so `⌈log₂ n⌉ - 1 < log n / log 2`.
  have hc : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by norm_num) (by omega)
  have hlt : 2 ^ (Nat.clog 2 n - 1) < n := by
    have := Nat.pow_pred_clog_lt_self 2 (by omega : 1 < n)
    rwa [Nat.pred_eq_sub_one] at this
  have hlt' : ((2 : ℝ) ^ (Nat.clog 2 n - 1)) < n := by exact_mod_cast hlt
  have hlog : ((Nat.clog 2 n - 1 : ℕ) : ℝ) * Real.log 2 < Real.log n := by
    rw [← Real.log_pow]
    exact Real.log_lt_log (by positivity) hlt'
  have hcast : ((Nat.clog 2 n - 1 : ℕ) : ℝ) = (Nat.clog 2 n : ℝ) - 1 := by
    rw [Nat.cast_sub hc]; simp
  rw [hcast] at hlog
  -- `clog ≤ log n / log 2 + 1 ≤ 2 log n / log 2` since `log 2 ≤ log n`.
  have hl2n : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
  nlinarith

/-- **Kogge–Stone.** `O(n³ log n)` for every width `n`. -/
theorem koggeStone_isBigO :
    (fun n => (simCost (C.at (2 * n + 1)) (claGates n (koggeStone n (Nat.clog 2 n))) : ℝ))
      =O[atTop] fun n => (n : ℝ) ^ 3 * Real.log n :=
  (koggeStone_isBigO_clog C).trans ((isBigO_refl (fun n : ℕ => (n : ℝ) ^ 3) atTop).mul
    clog_isBigO_log)

/-! ## `O(n³)` for every prefix adder, from exact operand sizes -/

/-- **Sklansky, `O(n³)`** (`n = 2ᵏ`), without the `log n` factor. -/
theorem sklansky_isBigO_cube :
    (fun k => (simCost (C.at (2 * 2 ^ k + 1)) (claGates (2 ^ k) (sklansky k 0)) : ℝ)) =O[atTop]
      fun k => ((2 : ℝ) ^ k) ^ 3 := by
  have := isBigO_of_nat_le
    (f := fun k => simCost (C.at (2 * 2 ^ k + 1)) (claGates (2 ^ k) (sklansky k 0)))
    (g := fun k => (2 ^ k) ^ 3) (270 * C.K) 0 fun k _ => by
      have h := sklansky_simCost_le_span k (C.at _)
      simp only [IteCostFamily.at_K] at h
      have hk : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
      have hn : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      generalize 2 ^ k = n at h hk hn ⊢
      have h2 : n ^ 2 ≤ n ^ 3 := Nat.pow_le_pow_right hn (by norm_num)
      have h1 : n ≤ n ^ 3 := by simpa using Nat.pow_le_pow_right hn (by norm_num : 1 ≤ 3)
      have hkn : k * n ≤ n ^ 3 := by nlinarith
      have hb : 23 * n ^ 3 + 217 * n ^ 2 + 268 * n + 32 * k * n ≤ 540 * n ^ 3 := by nlinarith
      have := Nat.mul_le_mul_left C.K hb
      have e : C.K * (540 * n ^ 3) = 2 * (270 * C.K * n ^ 3) := by ring
      omega
  simpa using this

/-- **Kogge–Stone, `O(n³)`** for every width `n`, without the `log n` factor. -/
theorem koggeStone_isBigO_cube :
    (fun n => (simCost (C.at (2 * n + 1)) (claGates n (koggeStone n (Nat.clog 2 n))) : ℝ))
      =O[atTop] fun n => (n : ℝ) ^ 3 := by
  have := isBigO_of_nat_le
    (f := fun n => simCost (C.at (2 * n + 1)) (claGates n (koggeStone n (Nat.clog 2 n))))
    (g := fun n => n ^ 3) (452 * C.K) 2 fun n hn => by
      have h := koggeStone_simCost_le_span n (Nat.clog 2 n) (C.at _)
      simp only [IteCostFamily.at_K] at h
      -- `2^k ≤ 2n` and `k ≤ 2^k` for `k = ⌈log₂ n⌉`.
      have hc : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by norm_num) (by omega)
      have hlt : 2 ^ (Nat.clog 2 n - 1) < n := by
        have := Nat.pow_pred_clog_lt_self 2 (by omega : 1 < n)
        rwa [Nat.pred_eq_sub_one] at this
      have hpow : 2 ^ Nat.clog 2 n ≤ 2 * n := by
        have : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n - 1) := by
          rw [← pow_succ']; congr 1; omega
        omega
      have hk : Nat.clog 2 n ≤ 2 ^ Nat.clog 2 n := Nat.lt_two_pow_self.le
      have h4 : 4 ^ Nat.clog 2 n = (2 ^ Nat.clog 2 n) ^ 2 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [h4] at h
      generalize 2 ^ Nat.clog 2 n = p at h hpow hk
      generalize Nat.clog 2 n = k at h hpow hk
      have hp2 : p ^ 2 ≤ 4 * n ^ 2 := by nlinarith
      have hn1 : 1 ≤ n := by omega
      have hb : 6 * n ^ 3 + 68 * n ^ 2 + 134 * n + n * (24 * p ^ 2 + 60 * p + 14 * k) ≤
          452 * n ^ 3 := by
        have : n ≤ n ^ 2 := by nlinarith
        have : n ^ 2 ≤ n ^ 3 := by nlinarith
        nlinarith
      have := Nat.mul_le_mul_left C.K hb
      have e : C.K * (452 * n ^ 3) = 452 * C.K * n ^ 3 := by ring
      omega
  simpa using this

/-- **Ladner–Fischer, `O(n³)`** for a fixed number `r` of Brent–Kung levels,
indexed by `i` with `n = 2^{i+r}`. -/
theorem ladnerFischer_isBigO (r : ℕ) :
    (fun i => (simCost (C.at (2 * 2 ^ (i + r) + 1))
      (claGates (2 ^ (i + r)) (ladnerFischer r (i + r))) : ℝ)) =O[atTop]
      fun i => ((2 : ℝ) ^ (i + r)) ^ 3 := by
  have := isBigO_of_nat_le
    (f := fun i => simCost (C.at (2 * 2 ^ (i + r) + 1))
      (claGates (2 ^ (i + r)) (ladnerFischer r (i + r))))
    (g := fun i => (2 ^ (i + r)) ^ 3) (372 * C.K) 0 fun i _ => by
      have h := ladnerFischer_simCost_le_span r i (C.at _)
      simp only [IteCostFamily.at_K] at h
      have hi : i ≤ 2 ^ i := Nat.lt_two_pow_self.le
      have hr : r ≤ 2 ^ r := Nat.lt_two_pow_self.le
      have hn : 2 ^ (i + r) = 2 ^ i * 2 ^ r := pow_add _ _ _
      rw [hn] at h ⊢
      have ha1 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
      have hp1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      generalize 2 ^ i = a at h hi ha1 ⊢
      generalize 2 ^ r = p at h hr hp1 ⊢
      -- Every term is at most `(a p)³`.
      have hap : 1 ≤ a * p := Nat.mul_le_mul ha1 hp1
      have n1 : a * p ≤ (a * p) ^ 3 := by nlinarith
      have n2 : (a * p) ^ 2 ≤ (a * p) ^ 3 := by nlinarith [Nat.mul_le_mul ha1 hp1]
      have n3 : r * (a * p) ^ 2 ≤ (a * p) ^ 3 := by
        have : r ≤ a * p := hr.trans (by nlinarith)
        calc r * (a * p) ^ 2 ≤ (a * p) * (a * p) ^ 2 := Nat.mul_le_mul_right _ this
          _ = (a * p) ^ 3 := by ring
      have n4 : p ^ 2 * a ^ 3 ≤ (a * p) ^ 3 := by
        calc p ^ 2 * a ^ 3 ≤ p ^ 3 * a ^ 3 := Nat.mul_le_mul_right _ (by nlinarith)
          _ = (a * p) ^ 3 := by ring
      have n5 : p ^ 2 * a ^ 2 ≤ (a * p) ^ 3 := by
        calc p ^ 2 * a ^ 2 = (a * p) ^ 2 := by ring
          _ ≤ _ := n2
      have n6 : p ^ 2 * (i * a) ≤ (a * p) ^ 3 := by
        calc p ^ 2 * (i * a) ≤ p ^ 2 * (a * a) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hi)
          _ = (a * p) ^ 2 := by ring
          _ ≤ _ := n2
      have hb : 12 * (a * p) ^ 3 + 136 * (a * p) ^ 2 + 268 * (a * p) + 204 * r * (a * p) ^ 2 +
          p ^ 2 * (11 * a ^ 3 + 81 * a ^ 2 + 32 * i * a) ≤ 744 * (a * p) ^ 3 := by
        have e1 : 204 * r * (a * p) ^ 2 = 204 * (r * (a * p) ^ 2) := by ring
        have e2 : p ^ 2 * (11 * a ^ 3 + 81 * a ^ 2 + 32 * i * a) =
            11 * (p ^ 2 * a ^ 3) + 81 * (p ^ 2 * a ^ 2) + 32 * (p ^ 2 * (i * a)) := by ring
        rw [e1, e2]
        omega
      have := Nat.mul_le_mul_left C.K hb
      have e : C.K * (744 * (a * p) ^ 3) = 2 * (372 * C.K * (a * p) ^ 3) := by ring
      omega
  simpa using this

end PfvAdders.Adder
