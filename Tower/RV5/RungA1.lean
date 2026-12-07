import Mathlib
import Tower.RV6.Defs
import Tower.RV6.Ladder
import Tower.RV6.BesselJ
import Tower.RV6.Laplace
import Tower.RV6.LogInt
import Tower.RV6.CharFun
import Tower.RV6.CubeLog
import Tower.RV6.RungA1
import Tower.RV5.Defs
import Tower.RV5.Ladder
import Tower.RV5.WalkInt
import Tower.RV5.CharFun
import Tower.RV5.CubeLog

/-!
# Five steps: the declarations of `Tower/RV6/RungA1.lean` that depend on the number of steps

Written by `tools/gen_rv5.py` from the six-step file; everything else is used from `Tower.RV6`.
-/

namespace Tower.RV5

open Real MeasureTheory

open Tower.RV6 (besselJ0 besselJ0_sq_le besselJE besselJE_one_nonneg continuous_besselJ0
  continuous_exp_neg_mul dampSeq dampSeq_anti dampSeq_le_one dampSeq_pos exp_neg_damp_le_one
  integrable_of_antitone_of_tendsto log_dampSeq_le tendsto_dampSeq zero_of_unbounded_mul)

/-- For `t ≥ 1`: `|J₀(t)⁵| t ≤ E(1)`. -/
theorem abs_besselJ0_pow_five_mul_le {t : ℝ} (ht : 1 ≤ t) :
    |besselJ0 t ^ 5| * t ≤ besselJE 1 := by
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
  have hsq := besselJ0_sq_le ht
  have hsq' : besselJ0 t * besselJ0 t * t ≤ besselJE 1 := (le_div_iff₀ ht0).mp hsq
  have h5 := abs_besselJ0_pow_five_le_sq ht0.le
  exact le_trans (mul_le_mul_of_nonneg_right h5 ht0.le) hsq'

/-- The damping term `(1 - e^{-δt}) J₀(t)⁵ / t` is at most `(2 + 2 E(1)) / (1 + t²)` in absolute
value, for `0 ≤ δ ≤ 1`.  (With five steps the power of `J₀` is odd and the term has no sign.) -/
theorem damping_term_abs_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {t : ℝ} (ht : 0 < t) :
    |(1 - Real.exp (-δ * t)) * besselJ0 t ^ 5 / t|
      ≤ (2 + 2 * besselJE 1) * (1 + t ^ 2)⁻¹ := by
  have hq0 : 0 ≤ |besselJ0 t ^ 5| := abs_nonneg _
  have hq1 := abs_besselJ0_pow_five_le_one ht.le
  have hE := besselJE_one_nonneg
  have hδt : 0 ≤ δ * t := mul_nonneg hδ0 ht.le
  have hd1 := exp_neg_damp_le_one hδ0 ht
  have hd2 : -δ * t + 1 ≤ Real.exp (-δ * t) := Real.add_one_le_exp (-δ * t)
  have hd0 := Real.exp_pos (-δ * t)
  have hs0 : 0 ≤ 1 - Real.exp (-δ * t) := by linarith
  have hpos : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have hw : 0 < (1 + t ^ 2)⁻¹ := inv_pos.mpr hpos
  have e1 : (1 + t ^ 2) * (1 + t ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hpos.ne'
  have eabs : |(1 - Real.exp (-δ * t)) * besselJ0 t ^ 5 / t|
      = (1 - Real.exp (-δ * t)) * |besselJ0 t ^ 5| / t := by
    rw [abs_div, abs_mul, abs_of_nonneg hs0, abs_of_pos ht]
  rw [eabs, div_le_iff₀ ht]
  rcases le_total t 1 with h | h
  · have hδt1 : δ * t ≤ 1 * t := mul_le_mul_of_nonneg_right hδ1 ht.le
    have hs1 : 1 - Real.exp (-δ * t) ≤ t := by linarith
    have hsq : (1 - Real.exp (-δ * t)) * |besselJ0 t ^ 5| ≤ t * 1 :=
      mul_le_mul hs1 hq1 hq0 ht.le
    have htt : t * t ≤ 1 * 1 := mul_le_mul h h ht.le zero_le_one
    have ht2 : 0 ≤ 1 - t ^ 2 := by
      rw [pow_two]
      linarith
    have h3 : 0 ≤ (1 + t ^ 2)⁻¹ * (1 - t ^ 2) := mul_nonneg hw.le ht2
    have e2 : (1 + t ^ 2)⁻¹ * (1 - t ^ 2)
        = 2 * (1 + t ^ 2)⁻¹ - (1 + t ^ 2) * (1 + t ^ 2)⁻¹ := by ring
    have h2w : 1 ≤ 2 * (1 + t ^ 2)⁻¹ := by linarith
    have h4 : t * 1 ≤ t * (2 * (1 + t ^ 2)⁻¹) := mul_le_mul_of_nonneg_left h2w ht.le
    have h5 : 0 ≤ 2 * besselJE 1 * (1 + t ^ 2)⁻¹ * t :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hE) hw.le) ht.le
    have e3 : (2 + 2 * besselJE 1) * (1 + t ^ 2)⁻¹ * t
        = t * (2 * (1 + t ^ 2)⁻¹) + 2 * besselJE 1 * (1 + t ^ 2)⁻¹ * t := by ring
    rw [e3]
    linarith
  · have hs1 : 1 - Real.exp (-δ * t) ≤ 1 := by linarith
    have hqt := abs_besselJ0_pow_five_mul_le h
    have hsq : (1 - Real.exp (-δ * t)) * |besselJ0 t ^ 5| ≤ 1 * |besselJ0 t ^ 5| :=
      mul_le_mul_of_nonneg_right hs1 hq0
    have htt : 1 * 1 ≤ t * t := mul_le_mul h h zero_le_one ht.le
    have ht2 : 0 ≤ t ^ 2 - 1 := by
      rw [pow_two]
      linarith
    have h3 : 0 ≤ (1 + t ^ 2)⁻¹ * (t ^ 2 - 1) := mul_nonneg hw.le ht2
    have e2 : (1 + t ^ 2)⁻¹ * (t ^ 2 - 1)
        = 2 * (1 + t ^ 2)⁻¹ * t ^ 2 - (1 + t ^ 2) * (1 + t ^ 2)⁻¹ := by ring
    have h2w : 1 ≤ 2 * (1 + t ^ 2)⁻¹ * t ^ 2 := by linarith
    have hii : |besselJ0 t ^ 5| ≤ 2 * besselJE 1 * (1 + t ^ 2)⁻¹ * t := by
      calc |besselJ0 t ^ 5|
          ≤ |besselJ0 t ^ 5| * (2 * (1 + t ^ 2)⁻¹ * t ^ 2) := le_mul_of_one_le_right hq0 h2w
        _ = |besselJ0 t ^ 5| * t * (2 * (1 + t ^ 2)⁻¹ * t) := by ring
        _ ≤ besselJE 1 * (2 * (1 + t ^ 2)⁻¹ * t) :=
            mul_le_mul_of_nonneg_right hqt
              (mul_nonneg (mul_nonneg zero_le_two hw.le) ht.le)
        _ = 2 * besselJE 1 * (1 + t ^ 2)⁻¹ * t := by ring
    have h5 : 0 ≤ 2 * (1 + t ^ 2)⁻¹ * t := mul_nonneg (mul_nonneg zero_le_two hw.le) ht.le
    have e3 : (2 + 2 * besselJE 1) * (1 + t ^ 2)⁻¹ * t
        = 2 * (1 + t ^ 2)⁻¹ * t + 2 * besselJE 1 * (1 + t ^ 2)⁻¹ * t := by ring
    rw [e3]
    linarith

/-- The damped walk integrand is dominated, uniformly in `0 ≤ δ ≤ 1`. -/
theorem walk_damped_abs_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {t : ℝ} (ht : 0 < t) :
    |(Real.exp (-t) - Real.exp (-δ * t) * besselJ0 t ^ 5) / t|
      ≤ |(Real.exp (-t) - besselJ0 t ^ 5) / t| + (2 + 2 * besselJE 1) * (1 + t ^ 2)⁻¹ := by
  have e : (Real.exp (-t) - Real.exp (-δ * t) * besselJ0 t ^ 5) / t
      = (Real.exp (-t) - besselJ0 t ^ 5) / t
        + (1 - Real.exp (-δ * t)) * besselJ0 t ^ 5 / t := by ring
  have hD1 := damping_term_abs_le hδ0 hδ1 ht
  rw [e]
  calc |(Real.exp (-t) - besselJ0 t ^ 5) / t + (1 - Real.exp (-δ * t)) * besselJ0 t ^ 5 / t|
      ≤ |(Real.exp (-t) - besselJ0 t ^ 5) / t|
        + |(1 - Real.exp (-δ * t)) * besselJ0 t ^ 5 / t| := abs_add_le _ _
    _ ≤ |(Real.exp (-t) - besselJ0 t ^ 5) / t| + (2 + 2 * besselJE 1) * (1 + t ^ 2)⁻¹ := by
        linarith

theorem measurable_walk_damped (δ : ℝ) :
    Measurable fun t : ℝ => (Real.exp (-t) - Real.exp (-δ * t) * besselJ0 t ^ 5) / t := by
  have h1 : Continuous fun t : ℝ => Real.exp (-t) - Real.exp (-δ * t) * besselJ0 t ^ 5 :=
    (Real.continuous_exp.comp continuous_neg).sub
      ((continuous_exp_neg_mul δ).mul (continuous_besselJ0.pow 5))
  exact h1.measurable.div measurable_id

/-- `∫₀^∞ (e^{-t} - e^{-δ_n t} J₀(t)⁵) dt/t → ∫₀^∞ (e^{-t} - J₀(t)⁵) dt/t`. -/
theorem tendsto_walk_damped :
    Filter.Tendsto (fun n : ℕ => ∫ t in Set.Ioi (0 : ℝ),
        (Real.exp (-t) - Real.exp (-dampSeq n * t) * besselJ0 t ^ 5) / t)
      Filter.atTop
      (nhds (∫ t in Set.Ioi (0 : ℝ), (Real.exp (-t) - besselJ0 t ^ 5) / t)) := by
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable
      (fun t : ℝ => (Real.exp (-t) - Real.exp (-dampSeq n * t) * besselJ0 t ^ 5) / t)
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    fun n => (measurable_walk_damped (dampSeq n)).aestronglyMeasurable
  have h0 : Integrable (fun t : ℝ => (Real.exp (-t) - besselJ0 t ^ 5) / t)
      (volume.restrict (Set.Ioi (0 : ℝ))) := integrableOn_walk_integrand
  have hb1 : Integrable (fun t : ℝ => |(Real.exp (-t) - besselJ0 t ^ 5) / t|)
      (volume.restrict (Set.Ioi (0 : ℝ))) := h0.abs
  have hb0 : IntegrableOn (fun t : ℝ => (1 + t ^ 2)⁻¹) (Set.Ioi (0 : ℝ)) :=
    integrable_inv_one_add_sq.integrableOn
  have hb2 : Integrable (fun t : ℝ => (2 + 2 * besselJE 1) * (1 + t ^ 2)⁻¹)
      (volume.restrict (Set.Ioi (0 : ℝ))) := Integrable.const_mul hb0 (2 + 2 * besselJE 1)
  have hb : Integrable (fun t : ℝ => |(Real.exp (-t) - besselJ0 t ^ 5) / t|
      + (2 + 2 * besselJE 1) * (1 + t ^ 2)⁻¹) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    hb1.add hb2
  have hbound : ∀ n : ℕ, ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      ‖(Real.exp (-t) - Real.exp (-dampSeq n * t) * besselJ0 t ^ 5) / t‖
        ≤ |(Real.exp (-t) - besselJ0 t ^ 5) / t| + (2 + 2 * besselJE 1) * (1 + t ^ 2)⁻¹ := by
    intro n
    refine ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => ?_)
    have ht0 : (0 : ℝ) < t := ht
    rw [Real.norm_eq_abs]
    exact walk_damped_abs_le (dampSeq_pos n).le (dampSeq_le_one n) ht0
  have hlim : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      Filter.Tendsto
        (fun n : ℕ => (Real.exp (-t) - Real.exp (-dampSeq n * t) * besselJ0 t ^ 5) / t)
        Filter.atTop (nhds ((Real.exp (-t) - besselJ0 t ^ 5) / t)) := by
    refine Filter.Eventually.of_forall (fun t => ?_)
    have h1 : Continuous fun d : ℝ => -d * t := continuous_neg.mul continuous_const
    have h2 : Continuous fun d : ℝ => Real.exp (-d * t) := Real.continuous_exp.comp h1
    have h3 : Continuous fun d : ℝ => Real.exp (-t) - Real.exp (-d * t) * besselJ0 t ^ 5 :=
      continuous_const.sub (h2.mul continuous_const)
    have h4 : Continuous fun d : ℝ =>
        (Real.exp (-t) - Real.exp (-d * t) * besselJ0 t ^ 5) / t := h3.div_const t
    have hT : Filter.Tendsto
        (fun n : ℕ => (Real.exp (-t) - Real.exp (-dampSeq n * t) * besselJ0 t ^ 5) / t)
        Filter.atTop (nhds ((Real.exp (-t) - Real.exp (-0 * t) * besselJ0 t ^ 5) / t)) :=
      (h4.tendsto 0).comp tendsto_dampSeq
    have e0 : (Real.exp (-t) - Real.exp (-0 * t) * besselJ0 t ^ 5) / t
        = (Real.exp (-t) - besselJ0 t ^ 5) / t := by
      rw [neg_zero, zero_mul, Real.exp_zero, one_mul]
    rw [e0] at hT
    exact hT
  exact tendsto_integral_of_dominated_convergence
    (fun t : ℝ => |(Real.exp (-t) - besselJ0 t ^ 5) / t|
      + (2 + 2 * besselJE 1) * (1 + t ^ 2)⁻¹)
    hmeas hb hbound hlim

/-- `g_δ(τ) = log (δ + √(|X(τ)|² + δ²))`. -/
noncomputable def cubeG (δ : ℝ) (τ : Fin 4 → ℝ) : ℝ :=
  Real.log (δ + Real.sqrt (‖cubeX τ‖ * ‖cubeX τ‖ + δ * δ))

theorem cubeG_arg_pos {δ : ℝ} (hδ : 0 < δ) (τ : Fin 4 → ℝ) :
    0 < δ + Real.sqrt (‖cubeX τ‖ * ‖cubeX τ‖ + δ * δ) := by
  have h := Real.sqrt_nonneg (‖cubeX τ‖ * ‖cubeX τ‖ + δ * δ)
  linarith

theorem continuous_cubeG {δ : ℝ} (hδ : 0 < δ) : Continuous (cubeG δ) := by
  have h1 : Continuous fun τ : Fin 4 → ℝ => ‖cubeX τ‖ * ‖cubeX τ‖ + δ * δ :=
    (continuous_norm_cubeX.mul continuous_norm_cubeX).add continuous_const
  have h2 : Continuous fun τ : Fin 4 → ℝ =>
      Real.sqrt (‖cubeX τ‖ * ‖cubeX τ‖ + δ * δ) := h1.sqrt
  have h3 : Continuous fun τ : Fin 4 → ℝ =>
      δ + Real.sqrt (‖cubeX τ‖ * ‖cubeX τ‖ + δ * δ) := continuous_const.add h2
  have h4 : Continuous fun τ : Fin 4 → ℝ =>
      Real.log (δ + Real.sqrt (‖cubeX τ‖ * ‖cubeX τ‖ + δ * δ)) :=
    h3.log (fun τ => (cubeG_arg_pos hδ τ).ne')
  exact h4

theorem integrable_cubeG {δ : ℝ} (hδ : 0 < δ) :
    Integrable (cubeG δ) (volume.restrict (Set.Icc (0 : Fin 4 → ℝ) 1)) :=
  (continuous_cubeG hδ).integrableOn_Icc

theorem integral_cubeG {δ : ℝ} (hδ : 0 < δ) :
    ∫ τ in Set.Icc (0 : Fin 4 → ℝ) 1, cubeG δ τ
      = Real.log 2 + ∫ t in Set.Ioi (0 : ℝ),
          (Real.exp (-t) - Real.exp (-δ * t) * besselJ0 t ^ 5) / t :=
  integral_cube_logG hδ

/-- `g_δ ≤ log 8` for `0 < δ ≤ 1`. -/
theorem cubeG_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (τ : Fin 4 → ℝ) :
    cubeG δ τ ≤ Real.log 8 := by
  have ha : 0 ≤ ‖cubeX τ‖ := norm_nonneg _
  have ha6 := norm_cubeX_le τ
  have haa : ‖cubeX τ‖ * ‖cubeX τ‖ ≤ 6 * 6 := mul_le_mul ha6 ha6 ha (by norm_num)
  have hdd : δ * δ ≤ 1 * 1 := mul_le_mul hδ1 hδ1 hδ.le zero_le_one
  have e49 : (7 : ℝ) ^ 2 = 49 := by norm_num
  have h7 : (0 : ℝ) ≤ 7 := by norm_num
  have hs : Real.sqrt (‖cubeX τ‖ * ‖cubeX τ‖ + δ * δ) ≤ 7 := by
    rw [Real.sqrt_le_left h7, e49]
    linarith
  have harg : δ + Real.sqrt (‖cubeX τ‖ * ‖cubeX τ‖ + δ * δ) ≤ 8 := by linarith
  show Real.log (δ + Real.sqrt (‖cubeX τ‖ * ‖cubeX τ‖ + δ * δ)) ≤ Real.log 8
  exact Real.log_le_log (cubeG_arg_pos hδ τ) harg

/-- `g_δ` is monotone in `δ > 0`. -/
theorem cubeG_mono {δ' δ : ℝ} (hδ' : 0 < δ') (h : δ' ≤ δ) (τ : Fin 4 → ℝ) :
    cubeG δ' τ ≤ cubeG δ τ := by
  have hdd : δ' * δ' ≤ δ * δ := mul_le_mul h h hδ'.le (le_trans hδ'.le h)
  have hle : ‖cubeX τ‖ * ‖cubeX τ‖ + δ' * δ' ≤ ‖cubeX τ‖ * ‖cubeX τ‖ + δ * δ := by linarith
  have hs : Real.sqrt (‖cubeX τ‖ * ‖cubeX τ‖ + δ' * δ')
      ≤ Real.sqrt (‖cubeX τ‖ * ‖cubeX τ‖ + δ * δ) := Real.sqrt_le_sqrt hle
  have harg : δ' + Real.sqrt (‖cubeX τ‖ * ‖cubeX τ‖ + δ' * δ')
      ≤ δ + Real.sqrt (‖cubeX τ‖ * ‖cubeX τ‖ + δ * δ) := by linarith
  show Real.log (δ' + Real.sqrt (‖cubeX τ‖ * ‖cubeX τ‖ + δ' * δ'))
    ≤ Real.log (δ + Real.sqrt (‖cubeX τ‖ * ‖cubeX τ‖ + δ * δ))
  exact Real.log_le_log (cubeG_arg_pos hδ' τ) harg

/-- On the zero set of `X`, `g_δ = log (2δ)`. -/
theorem cubeG_of_eq_zero {δ : ℝ} (hδ : 0 ≤ δ) {τ : Fin 4 → ℝ} (hτ : cubeX τ = 0) :
    cubeG δ τ = Real.log (δ + δ) := by
  unfold cubeG
  rw [hτ, norm_zero, zero_mul, zero_add, Real.sqrt_mul_self hδ]

/-- Off the zero set of `X`, `g_{δ_n} → log |X|`. -/
theorem tendsto_cubeG {τ : Fin 4 → ℝ} (hτ : cubeX τ ≠ 0) :
    Filter.Tendsto (fun n : ℕ => cubeG (dampSeq n) τ) Filter.atTop
      (nhds (Real.log ‖cubeX τ‖)) := by
  have ha : 0 < ‖cubeX τ‖ := norm_pos_iff.mpr hτ
  have h1 : Continuous fun d : ℝ => ‖cubeX τ‖ * ‖cubeX τ‖ + d * d :=
    continuous_const.add (continuous_id'.mul continuous_id')
  have h2 : Continuous fun d : ℝ => d + Real.sqrt (‖cubeX τ‖ * ‖cubeX τ‖ + d * d) :=
    continuous_id'.add h1.sqrt
  have hT : Filter.Tendsto
      (fun n : ℕ => dampSeq n + Real.sqrt (‖cubeX τ‖ * ‖cubeX τ‖ + dampSeq n * dampSeq n))
      Filter.atTop (nhds ((0 : ℝ) + Real.sqrt (‖cubeX τ‖ * ‖cubeX τ‖ + 0 * 0))) :=
    (h2.tendsto 0).comp tendsto_dampSeq
  have e0 : (0 : ℝ) + Real.sqrt (‖cubeX τ‖ * ‖cubeX τ‖ + 0 * 0) = ‖cubeX τ‖ := by
    rw [mul_zero, add_zero, zero_add, Real.sqrt_mul_self ha.le]
  rw [e0] at hT
  exact hT.log ha.ne'

/-- The integrals of `g_{δ_n}` over the cube tend to `walkSide`. -/
theorem tendsto_integral_cubeG :
    Filter.Tendsto (fun n : ℕ => ∫ τ in Set.Icc (0 : Fin 4 → ℝ) 1, cubeG (dampSeq n) τ)
      Filter.atTop (nhds walkSide) := by
  have hfun : (fun n : ℕ => ∫ τ in Set.Icc (0 : Fin 4 → ℝ) 1, cubeG (dampSeq n) τ)
      = fun n : ℕ => Real.log 2 + ∫ t in Set.Ioi (0 : ℝ),
          (Real.exp (-t) - Real.exp (-dampSeq n * t) * besselJ0 t ^ 5) / t := by
    funext n
    exact integral_cubeG (dampSeq_pos n)
  have h : Filter.Tendsto (fun n : ℕ => Real.log 2 + ∫ t in Set.Ioi (0 : ℝ),
        (Real.exp (-t) - Real.exp (-dampSeq n * t) * besselJ0 t ^ 5) / t) Filter.atTop
      (nhds (Real.log 2 + ∫ t in Set.Ioi (0 : ℝ), (Real.exp (-t) - besselJ0 t ^ 5) / t)) :=
    tendsto_const_nhds.add tendsto_walk_damped
  rw [hfun]
  exact h

/-- The zero set of `X`. -/
def cubeZ : Set (Fin 4 → ℝ) := {τ | cubeX τ = 0}

theorem measurableSet_cubeZ : MeasurableSet cubeZ := by
  have h : IsClosed {τ : Fin 4 → ℝ | cubeX τ = 0} :=
    isClosed_eq continuous_cubeX continuous_const
  exact h.measurableSet

/-- The indicator function of the zero set of `X`. -/
noncomputable def cubeInd (τ : Fin 4 → ℝ) : ℝ := cubeZ.indicator (fun _ => (1 : ℝ)) τ

theorem cubeInd_of_eq_zero {τ : Fin 4 → ℝ} (h : cubeX τ = 0) : cubeInd τ = 1 := by
  have hm : τ ∈ cubeZ := h
  show cubeZ.indicator (fun _ => (1 : ℝ)) τ = 1
  exact Set.indicator_of_mem hm _

theorem cubeInd_of_ne_zero {τ : Fin 4 → ℝ} (h : cubeX τ ≠ 0) : cubeInd τ = 0 := by
  have hm : τ ∉ cubeZ := h
  show cubeZ.indicator (fun _ => (1 : ℝ)) τ = 0
  exact Set.indicator_of_notMem hm _

theorem cubeInd_nonneg (τ : Fin 4 → ℝ) : 0 ≤ cubeInd τ := by
  show 0 ≤ cubeZ.indicator (fun _ => (1 : ℝ)) τ
  exact Set.indicator_nonneg (fun _ _ => zero_le_one) τ

theorem integrable_cubeInd :
    Integrable cubeInd (volume.restrict (Set.Icc (0 : Fin 4 → ℝ) 1)) := by
  have h : Integrable (cubeZ.indicator fun _ : Fin 4 → ℝ => (1 : ℝ))
      (volume.restrict (Set.Icc (0 : Fin 4 → ℝ) 1)) :=
    (integrable_const (1 : ℝ)).indicator measurableSet_cubeZ
  exact h

/-- `(log 8 - log (2δ_n)) · vol{X = 0} ≤ log 8 - c` whenever `c ≤ ∫ g_{δ_n}`. -/
theorem cube_zero_set_bound (n : ℕ) {c : ℝ}
    (hc : c ≤ ∫ τ in Set.Icc (0 : Fin 4 → ℝ) 1, cubeG (dampSeq n) τ) :
    (Real.log 8 - Real.log (dampSeq n + dampSeq n))
        * ∫ τ in Set.Icc (0 : Fin 4 → ℝ) 1, cubeInd τ ≤ Real.log 8 - c := by
  have hδ := dampSeq_pos n
  have hδ1 := dampSeq_le_one n
  have hpt : ∀ τ : Fin 4 → ℝ,
      (Real.log 8 - Real.log (dampSeq n + dampSeq n)) * cubeInd τ
        ≤ Real.log 8 * 1 - cubeG (dampSeq n) τ := by
    intro τ
    by_cases hτ : cubeX τ = 0
    · rw [cubeInd_of_eq_zero hτ, cubeG_of_eq_zero hδ.le hτ]
      linarith
    · rw [cubeInd_of_ne_zero hτ]
      have h := cubeG_le hδ hδ1 τ
      linarith
  have hi1 : Integrable
      (fun τ : Fin 4 → ℝ => (Real.log 8 - Real.log (dampSeq n + dampSeq n)) * cubeInd τ)
      (volume.restrict (Set.Icc (0 : Fin 4 → ℝ) 1)) := Integrable.const_mul integrable_cubeInd _
  have hi2 : Integrable (fun _ : Fin 4 → ℝ => Real.log 8 * 1)
      (volume.restrict (Set.Icc (0 : Fin 4 → ℝ) 1)) := integrable_const _
  have hi3 : Integrable (fun τ : Fin 4 → ℝ => Real.log 8 * 1 - cubeG (dampSeq n) τ)
      (volume.restrict (Set.Icc (0 : Fin 4 → ℝ) 1)) := hi2.sub (integrable_cubeG hδ)
  have hmono : ∫ τ in Set.Icc (0 : Fin 4 → ℝ) 1,
        (Real.log 8 - Real.log (dampSeq n + dampSeq n)) * cubeInd τ
      ≤ ∫ τ in Set.Icc (0 : Fin 4 → ℝ) 1, (Real.log 8 * 1 - cubeG (dampSeq n) τ) :=
    integral_mono hi1 hi3 hpt
  have e1 : ∫ τ in Set.Icc (0 : Fin 4 → ℝ) 1,
        (Real.log 8 - Real.log (dampSeq n + dampSeq n)) * cubeInd τ
      = (Real.log 8 - Real.log (dampSeq n + dampSeq n))
        * ∫ τ in Set.Icc (0 : Fin 4 → ℝ) 1, cubeInd τ := integral_const_mul _ _
  have e2 : ∫ τ in Set.Icc (0 : Fin 4 → ℝ) 1, (Real.log 8 * 1 - cubeG (dampSeq n) τ)
      = Real.log 8 - ∫ τ in Set.Icc (0 : Fin 4 → ℝ) 1, cubeG (dampSeq n) τ := by
    rw [integral_sub hi2 (integrable_cubeG hδ), integral_const_mul, integral_cube_one, mul_one]
  rw [e1, e2] at hmono
  linarith

theorem integral_cubeInd_eq_zero : ∫ τ in Set.Icc (0 : Fin 4 → ℝ) 1, cubeInd τ = 0 := by
  obtain ⟨c, hc⟩ := tendsto_integral_cubeG.bddBelow_range
  have hnn : (0 : (Fin 4 → ℝ) → ℝ) ≤ cubeInd := fun τ => cubeInd_nonneg τ
  have hv_nn : 0 ≤ ∫ τ in Set.Icc (0 : Fin 4 → ℝ) 1, cubeInd τ := integral_nonneg hnn
  refine zero_of_unbounded_mul (K := Real.log 8 - c) hv_nn (fun n => ?_)
  have hcn : c ≤ ∫ τ in Set.Icc (0 : Fin 4 → ℝ) 1, cubeG (dampSeq n) τ :=
    hc (Set.mem_range_self n)
  have h1 := log_dampSeq_le n
  have h2 := cube_zero_set_bound n hcn
  have h3 : Real.log ((n : ℝ) + 1) ≤ Real.log 8 - Real.log (dampSeq n + dampSeq n) := by
    linarith
  have h4 : Real.log ((n : ℝ) + 1) * ∫ τ in Set.Icc (0 : Fin 4 → ℝ) 1, cubeInd τ
      ≤ (Real.log 8 - Real.log (dampSeq n + dampSeq n))
        * ∫ τ in Set.Icc (0 : Fin 4 → ℝ) 1, cubeInd τ :=
    mul_le_mul_of_nonneg_right h3 hv_nn
  linarith

/-- `X(τ) ≠ 0` for almost every `τ` in the cube. -/
theorem ae_cubeX_ne_zero :
    ∀ᵐ τ ∂((volume : Measure (Fin 4 → ℝ)).restrict (Set.Icc (0 : Fin 4 → ℝ) 1)),
      cubeX τ ≠ 0 := by
  have hnn : (0 : (Fin 4 → ℝ) → ℝ) ≤ cubeInd := fun τ => cubeInd_nonneg τ
  have h0 : cubeInd =ᵐ[(volume : Measure (Fin 4 → ℝ)).restrict (Set.Icc (0 : Fin 4 → ℝ) 1)] 0 :=
    (integral_eq_zero_iff_of_nonneg hnn integrable_cubeInd).mp integral_cubeInd_eq_zero
  filter_upwards [h0] with τ hτ hX
  have h1 : cubeInd τ = 1 := cubeInd_of_eq_zero hX
  have h2 : cubeInd τ = 0 := hτ
  linarith

/-- **Rung A1.** `m(1 + x₁ + ⋯ + x₄) = log 2 + ∫₀^∞ (e^{-t} - J₀(t)⁵) dt/t`. -/
theorem rungA1 : RungA1 := by
  have hf : ∀ n : ℕ, Integrable (cubeG (dampSeq n))
      (volume.restrict (Set.Icc (0 : Fin 4 → ℝ) 1)) := fun n => integrable_cubeG (dampSeq_pos n)
  have hFm : AEStronglyMeasurable (fun τ : Fin 4 → ℝ => Real.log ‖cubeX τ‖)
      (volume.restrict (Set.Icc (0 : Fin 4 → ℝ) 1)) :=
    (Real.measurable_log.comp continuous_norm_cubeX.measurable).aestronglyMeasurable
  have hanti : ∀ᵐ τ ∂((volume : Measure (Fin 4 → ℝ)).restrict (Set.Icc (0 : Fin 4 → ℝ) 1)),
      Antitone fun n : ℕ => cubeG (dampSeq n) τ := by
    refine Filter.Eventually.of_forall (fun τ => ?_)
    intro n m hnm
    show cubeG (dampSeq m) τ ≤ cubeG (dampSeq n) τ
    exact cubeG_mono (dampSeq_pos m) (dampSeq_anti hnm) τ
  have hlim : ∀ᵐ τ ∂((volume : Measure (Fin 4 → ℝ)).restrict (Set.Icc (0 : Fin 4 → ℝ) 1)),
      Filter.Tendsto (fun n : ℕ => cubeG (dampSeq n) τ) Filter.atTop
        (nhds (Real.log ‖cubeX τ‖)) := by
    filter_upwards [ae_cubeX_ne_zero] with τ hτ
    exact tendsto_cubeG hτ
  obtain ⟨c, hc⟩ := tendsto_integral_cubeG.bddBelow_range
  have hcn : ∀ n : ℕ, c ≤ ∫ τ in Set.Icc (0 : Fin 4 → ℝ) 1, cubeG (dampSeq n) τ :=
    fun n => hc (Set.mem_range_self n)
  have hF : Integrable (fun τ : Fin 4 → ℝ => Real.log ‖cubeX τ‖)
      (volume.restrict (Set.Icc (0 : Fin 4 → ℝ) 1)) :=
    integrable_of_antitone_of_tendsto hf hFm hanti hlim hcn
  have hMCT : Filter.Tendsto
      (fun n : ℕ => ∫ τ in Set.Icc (0 : Fin 4 → ℝ) 1, cubeG (dampSeq n) τ)
      Filter.atTop (nhds (∫ τ in Set.Icc (0 : Fin 4 → ℝ) 1, Real.log ‖cubeX τ‖)) :=
    integral_tendsto_of_tendsto_of_antitone hf hF hanti hlim
  have huniq : ∫ τ in Set.Icc (0 : Fin 4 → ℝ) 1, Real.log ‖cubeX τ‖ = walkSide :=
    tendsto_nhds_unique hMCT tendsto_integral_cubeG
  show mu5 = walkSide
  rw [mu5_eq_cubeX]
  exact huniq

end Tower.RV5
