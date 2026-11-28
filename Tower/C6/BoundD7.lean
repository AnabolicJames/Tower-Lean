import Mathlib
import Tower.C6.E66
import Tower.C6.MellinD7

/-!
# Rung D7, without hypotheses

**`rungD7 : RungD7`**: `Λ(f, 7) = (45/(8π⁷)) L(f, 7)`.  With it, **`c6_of_R2_B8`** gives Conjecture 6
from the two remaining rungs.

The coefficient bound comes from rung E66, `a(n) = Σ_{i+j=n} psiW(i) pq(j)` (`c66_eq_conv`):
`|pq(j)| ≤ 1 + 72 σ₁(j)` (`pq_abs_le`), and for `i, j ≤ n = x⁴`, `σ₁(j) ≤ 4x⁵` and
`|psiW(i)| ≤ 130000 x¹⁴` (`Psi.lean`, `PsiW.lean`).  So `|a(n)| ≤ 75140000 n^{23/4}` (`c66_abs_le`),
`Σ |a(n)|/n⁷ < ∞` (`summable_c66`), and the `q`-series of (135) converges on the imaginary axis
(`polyBdd_c66`).
-/

namespace Tower.C6

open Real Tower.RV6

/-! ## The coefficients of `P/4` -/

theorem pq_abs_le (j : ℕ) : |pq j| ≤ 1 + 72 * sig 1 j := by
  have h2 := sigDiv_le 1 2 j
  have h3 := sigDiv_le 1 3 j
  have h6 := sigDiv_le 1 6 j
  have p2 := sigDiv_nonneg 1 2 j
  have p3 := sigDiv_nonneg 1 3 j
  have p6 := sigDiv_nonneg 1 6 j
  have p1 := sig_nonneg 1 j
  have hI0 : (0 : ℝ) ≤ (if j = 0 then 1 else 0) := by split_ifs <;> norm_num
  have hI1 : (if j = 0 then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
  have e : pq j = ((if j = 0 then 1 else 0) + 5 * sig 1 j - 2 * sigDiv 1 2 j + 3 * sigDiv 1 3 j
      - 30 * sigDiv 1 6 j) + (sig 1 j - 10 * sigDiv 1 2 j + 15 * sigDiv 1 3 j
      - 6 * sigDiv 1 6 j) := rfl
  rw [e, abs_le]
  constructor <;> linarith

/-- For `j ≤ n = x⁴`: `|pq(j)| ≤ 289 x⁵`. -/
theorem pq_le_x (n j : ℕ) (hj : j ≤ n) (x : ℝ) (hx1 : 1 ≤ x) (hxn : (n : ℝ) = x ^ 4)
    (hxr : (n : ℝ) ^ ((1 : ℝ) / 4) = x) : |pq j| ≤ 289 * x ^ 5 := by
  have h := sig_one_le_of_le hj
  rw [hxr, hxn] at h
  have h2 : sig 1 j ≤ 4 * x ^ 5 := by
    calc sig 1 j ≤ x ^ 4 * (4 * x) := h
      _ = 4 * x ^ 5 := by ring
  have hx5 : 1 ≤ x ^ 5 := one_le_pow₀ hx1
  have hp := pq_abs_le j
  linarith

/-- For `i ≤ n`, `n^{1/4} = x ≥ 1`: `|psiW(i)| ≤ 130000 x¹⁴`. -/
theorem psiW_le_x (n i : ℕ) (hi : i ≤ n) (x : ℝ) (hx1 : 1 ≤ x)
    (hxr : (n : ℝ) ^ ((1 : ℝ) / 4) = x) : |psiW i| ≤ 130000 * x ^ 14 := by
  rcases Nat.eq_zero_or_pos i with h0 | hpos
  · subst h0
    rw [psiW_zero, abs_zero]
    positivity
  · obtain ⟨y, hy1, hyn, -, hyr⟩ := Tower.RV6.exists_root i (by omega)
    have hb := psiW_abs_le i y hy1 hyn hyr
    have hyx : y ≤ x := by
      rw [← hyr, ← hxr]
      exact Real.rpow_le_rpow (Nat.cast_nonneg i) (by exact_mod_cast hi) (by norm_num)
    have hy0 : 0 ≤ y := by linarith
    have h14 : y ^ 14 ≤ x ^ 14 := pow_le_pow_left₀ hy0 hyx 14
    linarith

/-! ## The bound on `a(n)` -/

/-- `|a(n)| ≤ 75140000 x²³` for `n = x⁴`, `x ≥ 1`. -/
theorem c66_abs_le (n : ℕ) (x : ℝ) (hx1 : 1 ≤ x) (hxn : (n : ℝ) = x ^ 4)
    (hxr : (n : ℝ) ^ ((1 : ℝ) / 4) = x) : |c66 n| ≤ 75140000 * x ^ 23 := by
  have hx0 : 0 ≤ x := by linarith
  rw [c66_eq_conv]
  have hS := conv_abs_le_gen psiW pq n (130000 * x ^ 14) (289 * x ^ 5)
    (fun i hi => psiW_le_x n i hi x hx1 hxr) (fun j hj => pq_le_x n j hj x hx1 hxn hxr)
  have hn4 : (n : ℝ) + 1 ≤ 2 * x ^ 4 := by
    have h1 : (1 : ℝ) ≤ x ^ 4 := one_le_pow₀ hx1
    linarith
  calc |conv psiW pq n| ≤ ((n : ℝ) + 1) * (130000 * x ^ 14 * (289 * x ^ 5)) := hS
    _ ≤ 2 * x ^ 4 * (130000 * x ^ 14 * (289 * x ^ 5)) :=
        mul_le_mul_of_nonneg_right hn4 (by positivity)
    _ = 75140000 * x ^ 23 := by ring

/-- A sequence with `|a(n)| ≤ C x²³` for `n = x⁴` has `Σ |a(n)|/n⁷ < ∞`. -/
theorem summable_of_x23 (a : ℕ → ℝ) (C : ℝ)
    (h : ∀ (n : ℕ) (x : ℝ), 1 ≤ x → (n : ℝ) = x ^ 4 → (n : ℝ) ^ ((1 : ℝ) / 4) = x →
      |a n| ≤ C * x ^ 23) :
    Summable fun n : ℕ => |a (n + 1)| / ((n + 1 : ℕ) : ℝ) ^ 7 := by
  have hp : Summable fun n : ℕ => C * (((n + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 4))⁻¹ :=
    ((summable_nat_add_iff 1).mpr
      (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 5 / 4))).mul_left C
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hp
  obtain ⟨x, hx1, hxn, -, hxr⟩ := Tower.RV6.exists_root (n + 1) (Nat.succ_le_succ (Nat.zero_le n))
  have hb := h (n + 1) x hx1 hxn hxr
  have hx0 : 0 < x := by linarith
  have hx5 : ((n + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 4) = x ^ 5 := by
    rw [← hxr, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg (n + 1))]
    norm_num
  show |a (n + 1)| / ((n + 1 : ℕ) : ℝ) ^ 7 ≤ C * (((n + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 4))⁻¹
  rw [hx5, hxn, div_le_iff₀ (by positivity)]
  have e : (x ^ 5)⁻¹ * (x ^ 4) ^ 7 = x ^ 23 := by
    have h28 : (x ^ 4) ^ 7 = x ^ 5 * x ^ 23 := by ring
    rw [h28, inv_mul_cancel_left₀ (pow_ne_zero 5 hx0.ne')]
  calc |a (n + 1)| ≤ C * x ^ 23 := hb
    _ = C * (x ^ 5)⁻¹ * (x ^ 4) ^ 7 := by rw [mul_assoc, e]

/-- `Σ |a(n)|/n⁷ < ∞`. -/
theorem summable_c66 : Summable fun n : ℕ => |c66 (n + 1)| / ((n + 1 : ℕ) : ℝ) ^ 7 :=
  summable_of_x23 c66 75140000 c66_abs_le

/-- `|a(n)| ≤ 75140000 n⁶`. -/
theorem polyBdd_c66 : PolyBdd c66 := by
  refine ⟨75140000, 6, by norm_num, by norm_num, fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    rw [c66_zero, abs_zero]
    simp
  · obtain ⟨x, hx1, hxn, -, hxr⟩ := Tower.RV6.exists_root n (by omega)
    have hb := c66_abs_le n x hx1 hxn hxr
    have h23 : x ^ 23 ≤ x ^ 24 := pow_le_pow_right₀ hx1 (by norm_num)
    rw [hxn]
    calc |c66 n| ≤ 75140000 * x ^ 23 := hb
      _ ≤ 75140000 * x ^ 24 := by linarith
      _ = 75140000 * (x ^ 4) ^ 6 := by ring

/-! ## Rung D7 and the target from the two remaining rungs -/

/-- **Rung D7.** `Λ(f, 7) = (45/(8π⁷)) L(f, 7)`, with no hypotheses. -/
theorem rungD7 : RungD7 :=
  rungD7_of_bounds summable_c66 (fun _ hy => polyBdd_summable polyBdd_c66 hy)

/-- Conjecture 6 from the two remaining rungs. -/
theorem c6_of_R2_B8 (h2 : RungR2) (hB : RungB8) : Lf7 = 128 * π ^ 2 / 6075 * detM2 :=
  c6_of_rungs h2 hB rungD7

end Tower.C6
