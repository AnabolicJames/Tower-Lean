import Mathlib
import Tower.C6.QQLadder
import Tower.RV6.ZhouG
import Tower.RV6.HankelDomF
import Tower.RV6.CuspModF
import Tower.RV6.ZeroG

/-!
# `ZhouA`: Zhou's parametrisation of `A = AJ[I₀K₀³]`

**`zhouA`**: `A(xm(y)) = (π³/8) A₀(y)` for `y > 0`, `A₀(y) = ∫_y^∞ g₄(it) dt`.  As `zhouG` in part 1:

* `hasDerivAt_ajF`: `A'(x) = x HJ[I₀K₀³](x)` (`hasDerivAt_AJ_d1`; `I₀K₀³` is in the class `PDom` with a
  `t⁴` bound at `∞`, from its class `HDom` of exponential decay, `pdom_of_hdom`);
* `hasDerivAt_ajF_xm`: `d/dy A(xm y) = xm HJ(xm) xm' = -(π³/8) g₄(y)`, from Zhou's parametrisation of
  `HJ[I₀K₀³]` (`zhouF`), `xm' = -(π/4) P xm`, `xm² Z = 64 U` and `g₄ = 8 U P`;
* `tendsto_ajF_xm`: `A(xm y) → 0` as `y → ∞`; `integrableOn_g4`: `g₄` is integrable on `(y, ∞)`.

So the modular side of Lemma QQ needs only the limit `LimQQ` (`rungQQb_of_lim`).
-/

namespace Tower.C6

open Real MeasureTheory Filter
open Tower.RV6 (AJ AJd1 PDom HDom fB hjF thF0 thF0_eq_fB hdom_thF0 hasDerivAt_AJ_d1 pow_mul_exp_neg_le
  xm xm_pos hasDerivAt_xm xm_sq Zax Zax_pos Uax Pax g4 g4_eq_UP zhouF tendsto_xm_atTop abs_AJ_le
  integrableOn_mul_g4 continuousAt_g4)

/-- `tᵏ |φ(t)|` is bounded on `[1, ∞)` for `φ` of exponential decay. -/
theorem bound_pow_of_hdom {φ : ℝ → ℝ} (hφ : HDom φ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t → t ^ k * |φ t| ≤ C := by
  obtain ⟨-, C, hC, N, -, h2⟩ := hφ
  refine ⟨C * (2 ^ (k + N) * ((k + N).factorial : ℝ)), mul_nonneg hC (by positivity), fun t ht => ?_⟩
  have ht0 : 0 ≤ t := by linarith
  have hb := h2 t ht
  have hpe := pow_mul_exp_neg_le (k + N) ht0
  have he : Real.exp (-(1 / 2) * t) ≤ 1 :=
    calc Real.exp (-(1 / 2) * t) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  have hk : (0 : ℝ) ≤ 2 ^ (k + N) * ((k + N).factorial : ℝ) := by positivity
  calc t ^ k * |φ t| ≤ t ^ k * (C * t ^ N * Real.exp (-t)) :=
        mul_le_mul_of_nonneg_left hb (pow_nonneg ht0 k)
    _ = C * (t ^ (k + N) * Real.exp (-t)) := by ring
    _ ≤ C * (2 ^ (k + N) * ((k + N).factorial : ℝ) * Real.exp (-(1 / 2) * t)) :=
        mul_le_mul_of_nonneg_left hpe hC
    _ ≤ C * (2 ^ (k + N) * ((k + N).factorial : ℝ) * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hk) hC
    _ = C * (2 ^ (k + N) * ((k + N).factorial : ℝ)) := by ring

/-- Exponential decay at `∞` gives the polynomial class `PDom`. -/
theorem pdom_of_hdom {φ : ℝ → ℝ} (hφ : HDom φ) : PDom φ := by
  obtain ⟨C2, -, h2⟩ := bound_pow_of_hdom hφ 2
  obtain ⟨hc, C, hC, N, h1, -⟩ := hφ
  exact ⟨hc, max C C2, le_trans hC (le_max_left _ _),
    fun t ht ht1 => le_trans (h1 t ht ht1) (le_max_left _ _),
    fun t ht => le_trans (h2 t ht) (le_max_right _ _)⟩

theorem hdom_fB : HDom fB := by
  rw [← thF0_eq_fB]
  exact hdom_thF0

/-- `A'(x) = x HJ[I₀K₀³](x)`. -/
theorem hasDerivAt_ajF {x : ℝ} (hx : 0 < x) : HasDerivAt ajF (x * hjF x) x := by
  obtain ⟨C4, -, h4⟩ := bound_pow_of_hdom hdom_fB 4
  have h := hasDerivAt_AJ_d1 (pdom_of_hdom hdom_fB) h4 hx
  have e : AJd1 fB x = x * hjF x := by
    unfold AJd1 hjF
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    ring
  rw [e] at h
  exact h

/-- `d/dy A(xm y) = -(π³/8) g₄(y)`. -/
theorem hasDerivAt_ajF_xm {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun y : ℝ => ajF (xm y)) (-(π ^ 3 / 8) * g4 y) y := by
  have hX := xm_pos y
  have h1 := (hasDerivAt_ajF hX).comp y (hasDerivAt_xm hy)
  have h : HasDerivAt (fun y : ℝ => ajF (xm y))
      (xm y * hjF (xm y) * (-(π / 4) * Pax y * xm y)) y := h1
  refine h.congr_deriv ?_
  rw [zhouF y hy]
  have hx2 : xm y ^ 2 * Zax y = 64 * Uax y := by
    rw [xm_sq hy]
    exact div_mul_cancel₀ _ (Zax_pos hy).ne'
  have hg := g4_eq_UP hy
  linear_combination (-(π ^ 3 / 64) * Pax y) * hx2 + (π ^ 3 / 8) * hg

theorem tendsto_ajF_xm : Tendsto (fun y : ℝ => ajF (xm y)) atTop (nhds 0) := by
  have hP : PDom fB := pdom_of_hdom hdom_fB
  have hb : Tendsto (fun y : ℝ => xm y * ∫ t in Set.Ioi (0 : ℝ), |fB t|) atTop (nhds 0) := by
    have h := tendsto_xm_atTop.mul_const (∫ t in Set.Ioi (0 : ℝ), |fB t|)
    rw [zero_mul] at h
    exact h
  refine squeeze_zero_norm' ?_ hb
  filter_upwards with y
  have h := abs_AJ_le hP (xm_pos y)
  rw [Real.norm_eq_abs]
  exact h

theorem integrableOn_g4 {y : ℝ} (hy : 0 < y) : IntegrableOn g4 (Set.Ioi y) := by
  have h := integrableOn_mul_g4 hy
  have hc : ContinuousOn g4 (Set.Ioi y) :=
    fun t ht => (continuousAt_g4 (lt_trans hy ht)).continuousWithinAt
  refine Integrable.mono' (h.norm.const_mul y⁻¹) (hc.aestronglyMeasurable measurableSet_Ioi)
    (ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => ?_))
  have ht0 : 0 < t := lt_trans hy ht
  have hyt : y < t := ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos ht0]
  have h1 : 1 ≤ y⁻¹ * t := by
    rw [inv_mul_eq_div, le_div_iff₀ hy]
    linarith
  have hg0 := abs_nonneg (g4 t)
  nlinarith

/-- **`ZhouA`**: `A(xm y) = (π³/8) A₀(y)` for `y > 0`. -/
theorem zhouA : ZhouA := by
  intro y hy
  have hint : IntegrableOn (fun s : ℝ => -(π ^ 3 / 8) * g4 s) (Set.Ioi y) :=
    Integrable.const_mul (integrableOn_g4 hy) _
  have hc : ContinuousWithinAt (fun y : ℝ => ajF (xm y)) (Set.Ici y) y :=
    (hasDerivAt_ajF_xm hy).continuousAt.continuousWithinAt
  have hd : ∀ s ∈ Set.Ioi y, HasDerivAt (fun y : ℝ => ajF (xm y)) (-(π ^ 3 / 8) * g4 s) s :=
    fun s hs => hasDerivAt_ajF_xm (lt_trans hy hs)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hc hd hint tendsto_ajF_xm
  rw [integral_const_mul] at h
  show ajF (xm y) = π ^ 3 / 8 * ∫ t in Set.Ioi y, g4 t
  linarith

/-- The modular side of Lemma QQ from the limit `LimQQ` alone. -/
theorem rungQQb_of_lim (hL : LimQQ) : RungQQb := rungQQb_of zhouA hL

/-- Conjecture 6 from `RungR2`, the Bessel side of Lemma QQ, `LimQQ` and the Gram rung. -/
theorem c6_of_R2_QQa_LimQQ_Gram (h2 : RungR2) (ha : RungQQa) (hL : LimQQ) (hG : RungGram) :
    Lf7 = 128 * π ^ 2 / 6075 * detM2 :=
  c6_of_R2_QQa_ZhouA_LimQQ_Gram h2 ha zhouA hL hG

end Tower.C6
