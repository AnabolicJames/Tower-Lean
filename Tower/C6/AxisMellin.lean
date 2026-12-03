import Mathlib
import Tower.C6.AxisLipschitz

/-!
# The Gram rung, step 15 (part 2): the two Mellin integrals `∫ u axS 3 u = -1/4` and `∫ u axS 5 u = 0`

`G = axS 1` has `G' = -axS 2`, `G'' = 2 axS 3`, `G''' = -6 axS 4`, `G'''' = 24 axS 5` on all of `ℝ` (`hasDerivAt_axS`).
The antiderivatives `-u axS 2 - axS 1` of `2u axS 3` and `-6u axS 4 - 2 axS 3` of `24u axS 5` vanish at `0`
(`axS_one_zero`, `axS_three_zero`) and tend to `-1/2` and `0` at `∞` (`tendsto_axS_one`, `tendsto_axS_succ`, from
`lipschitz_axis` and `PhiS_le`), so with `integrableOn_mul_axS`:
* **`integral_mul_axS_three`**: `∫₀^∞ u axS 3 u du = -1/4`,
* **`integral_mul_axS_five`**: `∫₀^∞ u axS 5 u du = 0`.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

/-- `PhiS j u ≤ e^{-u/2} PhiS j (1/2)` for `u ≥ 1`. -/
theorem PhiS_le (j : ℕ) {u : ℝ} (hu : 1 ≤ u) : PhiS j u ≤ Real.exp (-(1 / 2 * u)) * PhiS j (1 / 2) := by
  unfold PhiS
  rw [← tsum_mul_left]
  refine (summable_PhiS_term j (by linarith : (0 : ℝ) < u)).tsum_le_tsum (fun n => ?_)
    ((summable_PhiS_term j (by norm_num : (0 : ℝ) < 1 / 2)).mul_left _)
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hexp : Real.exp (-(((n : ℝ) + 1) * u)) ≤ Real.exp (-(1 / 2 * u)) * Real.exp (-(((n : ℝ) + 1) * (1 / 2))) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg hn (by linarith : (0 : ℝ) ≤ u - 1 / 2)]
  calc ((n : ℝ) + 1) ^ j * Real.exp (-(((n : ℝ) + 1) * u))
      ≤ ((n : ℝ) + 1) ^ j * (Real.exp (-(1 / 2 * u)) * Real.exp (-(((n : ℝ) + 1) * (1 / 2)))) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = Real.exp (-(1 / 2 * u)) * (((n : ℝ) + 1) ^ j * Real.exp (-(((n : ℝ) + 1) * (1 / 2)))) := by ring

theorem PhiS_nonneg (j : ℕ) (u : ℝ) : 0 ≤ PhiS j u :=
  tsum_nonneg (fun n => by positivity)

/-- `axS (j+1) u = PhiS j u / j! - 1/u^{j+1}` for `j ≥ 1`, `u > 0`. -/
theorem axS_succ_eq {j : ℕ} (hj : 1 ≤ j) {u : ℝ} (hu : 0 < u) :
    axS (j + 1) u = PhiS j u / (j.factorial : ℝ) - 1 / u ^ (j + 1) := by
  have h := lipschitz_axis j hu
  rw [if_neg (by omega)] at h
  have hf : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos j).ne'
  have hu' : u ≠ 0 := hu.ne'
  calc axS (j + 1) u = ((j.factorial : ℝ) * axS (j + 1) u) / (j.factorial : ℝ) := by field_simp
    _ = (PhiS j u - (j.factorial : ℝ) / u ^ (j + 1) + 0) / (j.factorial : ℝ) := by rw [← h]
    _ = PhiS j u / (j.factorial : ℝ) - 1 / u ^ (j + 1) := by
        first | (field_simp; done) | (field_simp; ring)

/-- `|axS (j+1) u| ≤ e^{-u/2} PhiS j (1/2)/j! + 1/u^{j+1}` for `j ≥ 1`, `u ≥ 1`. -/
theorem abs_axS_succ_le {j : ℕ} (hj : 1 ≤ j) {u : ℝ} (hu : 1 ≤ u) :
    |axS (j + 1) u| ≤ Real.exp (-(1 / 2 * u)) * PhiS j (1 / 2) / (j.factorial : ℝ) + 1 / u ^ (j + 1) := by
  have hu0 : 0 < u := by linarith
  rw [axS_succ_eq hj hu0]
  have hf : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have h1 := PhiS_le j hu
  have h2 := PhiS_nonneg j u
  have h3 : 0 ≤ 1 / u ^ (j + 1) := by positivity
  have h4 : PhiS j u / (j.factorial : ℝ) ≤ Real.exp (-(1 / 2 * u)) * PhiS j (1 / 2) / (j.factorial : ℝ) :=
    div_le_div_of_nonneg_right h1 hf.le
  have h5 : 0 ≤ PhiS j u / (j.factorial : ℝ) := div_nonneg h2 hf.le
  rw [abs_le]
  constructor <;> linarith

theorem tendsto_exp_half : Tendsto (fun u : ℝ => Real.exp (-(1 / 2 * u))) atTop (𝓝 0) := by
  have h := Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
  have h2 := h.inv_tendsto_atTop
  refine h2.congr (fun u => ?_)
  simp only [Function.comp, id, Pi.inv_apply]
  rw [Real.exp_neg]

theorem tendsto_mul_exp_half : Tendsto (fun u : ℝ => u * Real.exp (-(1 / 2 * u))) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
  have h2 := h.const_mul 2
  rw [mul_zero] at h2
  refine h2.congr (fun u => ?_)
  simp only [Function.comp, id, pow_one]
  ring

theorem tendsto_one_div_pow {j : ℕ} (hj : 1 ≤ j) : Tendsto (fun u : ℝ => 1 / u ^ j) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop (α := ℝ) (by omega : j ≠ 0)).inv_tendsto_atTop
  refine h.congr (fun u => ?_)
  simp only [Pi.inv_apply, one_div]

/-- `axS 1 u → 1/2`. -/
theorem tendsto_axS_one : Tendsto (axS 1) atTop (𝓝 (1 / 2)) := by
  have h1 : Tendsto (fun u : ℝ => Real.exp u - 1) atTop atTop := by
    have h := tendsto_atTop_add_const_right atTop (-1 : ℝ) Real.tendsto_exp_atTop
    exact h.congr (fun u => by ring)
  have h2 := h1.inv_tendsto_atTop
  have h3 : Tendsto (fun u : ℝ => (Real.exp u - 1)⁻¹ - u⁻¹ + 1 / 2) atTop (𝓝 (0 - 0 + 1 / 2)) :=
    (h2.sub tendsto_inv_atTop_zero).add_const _
  rw [sub_zero, zero_add] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with u hu
  rw [axS, (hasSum_axT_one hu).tsum_eq]
  ring

/-- `axS (j+1) u → 0` and `u axS (j+1) u → 0` for `j ≥ 1`. -/
theorem tendsto_axS_succ {j : ℕ} (hj : 1 ≤ j) :
    Tendsto (axS (j + 1)) atTop (𝓝 0) ∧ Tendsto (fun u => u * axS (j + 1) u) atTop (𝓝 0) := by
  have hA : Tendsto (fun u : ℝ => Real.exp (-(1 / 2 * u)) * PhiS j (1 / 2) / (j.factorial : ℝ) + 1 / u ^ (j + 1))
      atTop (𝓝 (0 * PhiS j (1 / 2) / (j.factorial : ℝ) + 0)) :=
    ((tendsto_exp_half.mul_const _).div_const _).add (tendsto_one_div_pow (by omega))
  have hB : Tendsto (fun u : ℝ => u * Real.exp (-(1 / 2 * u)) * PhiS j (1 / 2) / (j.factorial : ℝ) + 1 / u ^ j)
      atTop (𝓝 (0 * PhiS j (1 / 2) / (j.factorial : ℝ) + 0)) :=
    ((tendsto_mul_exp_half.mul_const _).div_const _).add (tendsto_one_div_pow hj)
  simp only [zero_mul, zero_div, add_zero] at hA hB
  constructor
  · refine squeeze_zero_norm' ?_ hA
    filter_upwards [eventually_ge_atTop 1] with u hu
    rw [Real.norm_eq_abs]
    exact abs_axS_succ_le hj hu
  · refine squeeze_zero_norm' ?_ hB
    filter_upwards [eventually_ge_atTop 1] with u hu
    have hu0 : 0 < u := by linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hu0]
    have h := mul_le_mul_of_nonneg_left (abs_axS_succ_le hj hu) hu0.le
    have hu0' : u ≠ 0 := hu0.ne'
    have e : u * (1 / u ^ (j + 1)) = 1 / u ^ j := by
      rw [pow_succ]
      field_simp
    calc u * |axS (j + 1) u|
        ≤ u * (Real.exp (-(1 / 2 * u)) * PhiS j (1 / 2) / (j.factorial : ℝ) + 1 / u ^ (j + 1)) := h
      _ = u * Real.exp (-(1 / 2 * u)) * PhiS j (1 / 2) / (j.factorial : ℝ) + 1 / u ^ j := by
          rw [mul_add, e]
          ring

theorem axS_one_zero : axS 1 0 = 0 := by
  unfold axS
  have e : (fun n : ℕ => axT 1 0 n) = fun _ => 0 := by
    funext n
    rw [axT_one_eq]
    ring
  rw [e, tsum_zero]

theorem axT_three_zero (n : ℕ) : axT 3 0 n = 0 := by
  unfold axT
  have hw : ((0 : ℝ) : ℂ) - Complex.I * (aN n : ℂ) = -Complex.I * (aN n : ℂ) := by simp
  rw [hw, zpow_neg, zpow_natCast]
  have h3 : (-Complex.I * (aN n : ℂ)) ^ 3 = Complex.I * ((aN n ^ 3 : ℝ) : ℂ) := by
    push_cast
    linear_combination (-(aN n : ℂ) ^ 3 * Complex.I) * Complex.I_sq
  rw [h3]
  have h2 : ∀ z : ℂ, (2 * z).re = 2 * z.re := fun z => by simp
  have hre : (Complex.I * ((aN n ^ 3 : ℝ) : ℂ)).re = 0 := by
    rw [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [h2, Complex.inv_re, hre, zero_div, mul_zero]

theorem axS_three_zero : axS 3 0 = 0 := by
  unfold axS
  have e : (fun n : ℕ => axT 3 0 n) = fun _ => 0 := funext axT_three_zero
  rw [e, tsum_zero]

theorem continuous_axS {m : ℕ} (hm : 1 ≤ m) : Continuous (axS m) :=
  continuous_iff_continuousAt.2 fun u => (hasDerivAt_axS hm u).continuousAt

/-- `|u axS (j+1) u| ≤ e^{-u/2} u PhiS j (1/2)/j! + u^{-2}` for `j ≥ 2`, `u ≥ 1`. -/
theorem abs_mul_axS_le {j : ℕ} (hj : 2 ≤ j) {u : ℝ} (hu : 1 ≤ u) :
    |u * axS (j + 1) u| ≤ PhiS j (1 / 2) / (j.factorial : ℝ) * (u ^ 1 * Real.exp (-(1 / 2 * u))) + (u ^ 2)⁻¹ := by
  have hu0 : 0 < u := by linarith
  have hu0' : u ≠ 0 := hu0.ne'
  rw [abs_mul, abs_of_pos hu0]
  have h := mul_le_mul_of_nonneg_left (abs_axS_succ_le (j := j) (by omega) hu) hu0.le
  have hp : u ^ 2 ≤ u ^ j := pow_le_pow_right₀ hu hj
  have e : u * (1 / u ^ (j + 1)) = 1 / u ^ j := by
    rw [pow_succ]
    field_simp
  have h2 : 1 / u ^ j ≤ (u ^ 2)⁻¹ := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by positivity) hp
  calc u * |axS (j + 1) u|
      ≤ u * (Real.exp (-(1 / 2 * u)) * PhiS j (1 / 2) / (j.factorial : ℝ) + 1 / u ^ (j + 1)) := h
    _ = PhiS j (1 / 2) / (j.factorial : ℝ) * (u ^ 1 * Real.exp (-(1 / 2 * u))) + 1 / u ^ j := by
        rw [mul_add, e]
        ring
    _ ≤ PhiS j (1 / 2) / (j.factorial : ℝ) * (u ^ 1 * Real.exp (-(1 / 2 * u))) + (u ^ 2)⁻¹ := by
        linarith

theorem integrableOn_inv_sq_Ioi_one : IntegrableOn (fun u : ℝ => (u ^ 2)⁻¹) (Ioi 1) := by
  have h := integrableOn_Ioi_one_zpow (m := -2) (by norm_num)
  refine h.congr_fun (fun u _ => ?_) measurableSet_Ioi
  show u ^ (-2 : ℤ) = (u ^ 2)⁻¹
  rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]

/-- `u axS k u` is integrable on `(0, ∞)` for `k ≥ 3`. -/
theorem integrableOn_mul_axS {k : ℕ} (hk : 3 ≤ k) : IntegrableOn (fun u => u * axS k u) (Ioi 0) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hj : 2 ≤ j := by omega
  have hc : Continuous (fun u => u * axS (j + 1) u) := continuous_id.mul (continuous_axS (by omega))
  have h0 : IntegrableOn (fun u => u * axS (j + 1) u) (Ioc 0 1) :=
    (hc.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hg1 : IntegrableOn (fun u : ℝ => u ^ 1 * Real.exp (-(1 / 2 * u))) (Ioi 1) :=
    (integrableOn_pow_mul_exp_neg (by norm_num : (0 : ℝ) < 1 / 2) 1).mono_set (Ioi_subset_Ioi zero_le_one)
  have hg : IntegrableOn (fun u : ℝ => PhiS j (1 / 2) / (j.factorial : ℝ) * (u ^ 1 * Real.exp (-(1 / 2 * u)))
      + (u ^ 2)⁻¹) (Ioi 1) :=
    Integrable.add (ε' := ℝ) (Integrable.const_mul hg1 _) integrableOn_inv_sq_Ioi_one
  have h1 : IntegrableOn (fun u => u * axS (j + 1) u) (Ioi 1) :=
    Integrable.mono' hg hc.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioi (fun u hu => by
      rw [Real.norm_eq_abs]
      exact abs_mul_axS_le hj (le_of_lt hu)))
  have hU : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hU]
  exact h0.union h1

/-- **`∫₀^∞ u axS 3 u du = -1/4`.** -/
theorem integral_mul_axS_three : ∫ u in Ioi (0 : ℝ), u * axS 3 u = -1 / 4 := by
  have hd : ∀ x : ℝ, HasDerivAt (fun u => -(u * axS 2 u) - axS 1 u) (2 * (x * axS 3 x)) x := by
    intro x
    have h1 : HasDerivAt (axS 1) (-((1 : ℕ) : ℝ) * axS 2 x) x := hasDerivAt_axS le_rfl x
    have h2 : HasDerivAt (axS 2) (-((2 : ℕ) : ℝ) * axS 3 x) x := hasDerivAt_axS (by norm_num) x
    have h := ((hasDerivAt_id' x).mul h2).neg.sub h1
    refine h.congr_deriv ?_
    push_cast
    ring
  have hlim : Tendsto (fun u => -(u * axS 2 u) - axS 1 u) atTop (𝓝 (-0 - 1 / 2)) :=
    ((tendsto_axS_succ (j := 1) le_rfl).2.neg).sub tendsto_axS_one
  have h := integral_Ioi_of_hasDerivAt_of_tendsto ((hd 0).continuousAt.continuousWithinAt)
    (fun x _ => hd x) ((integrableOn_mul_axS (by norm_num : 3 ≤ 3)).const_mul 2) hlim
  rw [integral_const_mul, axS_one_zero] at h
  norm_num at h
  linarith

/-- **`∫₀^∞ u axS 5 u du = 0`.** -/
theorem integral_mul_axS_five : ∫ u in Ioi (0 : ℝ), u * axS 5 u = 0 := by
  have hd : ∀ x : ℝ, HasDerivAt (fun u => -(6 * (u * axS 4 u)) - 2 * axS 3 u) (24 * (x * axS 5 x)) x := by
    intro x
    have h3 : HasDerivAt (axS 3) (-((3 : ℕ) : ℝ) * axS 4 x) x := hasDerivAt_axS (by norm_num) x
    have h4 : HasDerivAt (axS 4) (-((4 : ℕ) : ℝ) * axS 5 x) x := hasDerivAt_axS (by norm_num) x
    have h := (((hasDerivAt_id' x).mul h4).const_mul 6).neg.sub (h3.const_mul 2)
    refine h.congr_deriv ?_
    push_cast
    ring
  have hlim : Tendsto (fun u => -(6 * (u * axS 4 u)) - 2 * axS 3 u) atTop (𝓝 (-(6 * 0) - 2 * 0)) :=
    (((tendsto_axS_succ (j := 3) (by norm_num)).2.const_mul 6).neg).sub
      ((tendsto_axS_succ (j := 2) (by norm_num)).1.const_mul 2)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto ((hd 0).continuousAt.continuousWithinAt)
    (fun x _ => hd x) ((integrableOn_mul_axS (by norm_num : 3 ≤ 5)).const_mul 24) hlim
  rw [integral_const_mul, axS_three_zero] at h
  norm_num at h
  linarith

end Tower.C6
