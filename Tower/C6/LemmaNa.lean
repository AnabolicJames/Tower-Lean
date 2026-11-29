import Mathlib
import Tower.C6.GLetterPP
import Tower.C6.RungC0

/-!
# The Gram rung, step G5 (part 4): Lemma N, analytic half

`RI₃(P, g₄, g₄) = (2/π) Q₀₀` (**`RI3_Pax_g4_g4`**).  The inner primitives are explicit: `rp g₄ = A₀` (`rp_g4`) and
`rp(g₄ · A₀) = A₀²/2` (`rp_g4_A0`); the outer integrand `P A₀²/2` decays at infinity, so its regularised primitive is
`∫_y^∞ P A₀²/2 = ½ ∫_y^∞ (P A₀² - ct) + ½ ∫_y^∞ ct`, where `∫_y^∞ ct = 2/(15309 y⁷) + C₀/(81 y⁴) + 2C₀²/(3y)` has no
constant term (`integral_ctQ_Ioi`).  The constant term at `0` is therefore `½ ∫₀^∞ (P A₀² - ct) = (2/π) Q₀₀`, because
`|∫₀^y (P A₀² - ct)| ≤ K y` (`fQ_bound_Ioc`, from `rungC0`).
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

/-! ### Decay at infinity forces `B = 0` -/

theorem poly_eq_zero_of_tendsto {B : Polynomial ℝ} (h : Tendsto (fun y => B.eval y) atTop (𝓝 0)) : B = 0 := by
  by_cases hdeg : 0 < B.degree
  · exfalso
    have h1 : Tendsto (fun y => |B.eval y|) atTop atTop := Polynomial.abs_tendsto_atTop hdeg
    have h2 : Tendsto (fun y => |B.eval y|) atTop (𝓝 0) := by
      have h3 := h.abs
      rwa [abs_zero] at h3
    exact not_tendsto_nhds_of_tendsto_atTop h1 0 h2
  · have hc : B = Polynomial.C (B.coeff 0) := Polynomial.eq_C_of_degree_le_zero (not_lt.mp hdeg)
    have h3 : Tendsto (fun _ : ℝ => B.coeff 0) atTop (𝓝 0) := by
      refine h.congr (fun y => ?_)
      rw [hc, Polynomial.eval_C, Polynomial.coeff_C_zero]
    have h4 := tendsto_nhds_unique tendsto_const_nhds h3
    rw [hc, h4, map_zero]

theorem IsPP.B_eq_zero {f : ℝ → ℝ} {A B : Polynomial ℝ} (hf : IsPP f A B) (h : Tendsto f atTop (𝓝 0)) :
    B = 0 := by
  obtain ⟨-, K, κ, -, hκ, -, hinf⟩ := hf
  refine poly_eq_zero_of_tendsto ?_
  have hb : Tendsto (fun y => K * Real.exp (-(κ * y))) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hκ)).const_mul K
    rw [mul_zero] at h1
    exact h1
  have hr : Tendsto (fun y => f y - B.eval y) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [eventually_ge_atTop 1] with y hy
    rw [Real.norm_eq_abs]
    exact hinf y hy
  have h2 := h.sub hr
  rw [sub_zero] at h2
  refine h2.congr (fun y => ?_)
  ring

theorem HasPP.isPP_zero {f : ℝ → ℝ} (hf : HasPP f) (h : Tendsto f atTop (𝓝 0)) : ∃ A, IsPP f A 0 := by
  obtain ⟨A, B, hPP⟩ := hf
  have hB := hPP.B_eq_zero h
  subst hB
  exact ⟨A, hPP⟩

theorem IsPP.integrableOn_Ioi_zero {f : ℝ → ℝ} {A : Polynomial ℝ} (hf : IsPP f A 0) {y : ℝ} (hy : 0 < y) :
    IntegrableOn f (Ioi y) := by
  have hr : rinf f 0 = f := funext (fun t => by simp [rinf])
  have hI1 : IntegrableOn f (Ioi 1) := by
    have h1 := hf.integrableOn_rinf
    rwa [hr] at h1
  rcases le_or_gt 1 y with h1 | h1
  · exact hI1.mono_set (Ioi_subset_Ioi h1)
  · have hc := hf.continuousOn
    have hsub : Icc y 1 ⊆ Ioi 0 := fun t ht => lt_of_lt_of_le hy ht.1
    have hIy : IntegrableOn f (Ioc y 1) := ((hc.mono hsub).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    rw [← Ioc_union_Ioi_eq_Ioi h1.le]
    exact hIy.union hI1

/-! ### The Gram letters at infinity -/

theorem tendsto_g4_atTop : Tendsto RV6.g4 atTop (𝓝 0) := by
  have hb : Tendsto (fun y => 256 * lcA 4 * Real.exp (-(π * y))) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop Real.pi_pos)).const_mul
      (256 * lcA 4)
    rw [mul_zero] at h1
    exact h1
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [eventually_ge_atTop 1] with y hy
  rw [Real.norm_eq_abs, g4_eq_lc (by linarith)]
  obtain ⟨a1, a2⟩ := abs_le.mp (abs_lc_le 4 (1 / 6) hy)
  obtain ⟨b1, b2⟩ := abs_le.mp (abs_lc_le 4 (1 / 3) hy)
  obtain ⟨c1, c2⟩ := abs_le.mp (abs_lc_le 4 (1 / 2) hy)
  obtain ⟨d1, d2⟩ := abs_le.mp (abs_lc_le 4 0 hy)
  rw [abs_le]
  constructor <;> linarith

theorem tendsto_Pax_atTop : Tendsto RV6.Pax atTop (𝓝 4) := by
  have hb : Tendsto (fun y => 96 * lcA 2 * Real.exp (-(π * y))) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop Real.pi_pos)).const_mul
      (96 * lcA 2)
    rw [mul_zero] at h1
    exact h1
  have h2 : Tendsto (fun y => RV6.Pax y - 4) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [eventually_ge_atTop 1] with y hy
    rw [Real.norm_eq_abs, Pax_eq_lc (by linarith)]
    obtain ⟨a1, a2⟩ := abs_le.mp (abs_lc_le 2 (1 / 6) hy)
    obtain ⟨b1, b2⟩ := abs_le.mp (abs_lc_le 2 (1 / 2) hy)
    rw [abs_le]
    constructor <;> linarith
  have h3 := h2.add_const 4
  simpa using h3

theorem tendsto_A0_atTop : Tendsto A0 atTop (𝓝 0) := by
  have hb : Tendsto (fun y => KA * Real.exp (-(2 * π) * y)) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (by positivity : (0 : ℝ) < 2 * π))).const_mul KA
    rw [mul_zero] at h1
    refine h1.congr (fun y => ?_)
    simp [Function.comp, neg_mul]
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [eventually_ge_atTop 1] with y hy
  rw [Real.norm_eq_abs]
  exact A0_tail hy

/-! ### The inner primitives -/

theorem rp_g4 {y : ℝ} (hy : 0 < y) : rp RV6.g4 y = A0 y := by
  obtain ⟨A, hA⟩ := isLetter_g4.hasPP.isPP_zero tendsto_g4_atTop
  rw [hA.rp_eq_integral_Ioi hy]
  rfl

theorem rp_g4_A0 {y : ℝ} (hy : 0 < y) : rp (fun z => RV6.g4 z * rp RV6.g4 z) y = A0 y ^ 2 / 2 := by
  have hF : HasPP (fun z => RV6.g4 z * rp RV6.g4 z) := (isLetter_g4.mul isLetter_g4.hasPP_rp).hasPP
  have hdec : Tendsto (fun z => RV6.g4 z * rp RV6.g4 z) atTop (𝓝 0) := by
    have h1 : Tendsto (fun z => RV6.g4 z * A0 z) atTop (𝓝 0) := by
      have h2 := tendsto_g4_atTop.mul tendsto_A0_atTop
      rwa [mul_zero] at h2
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with z hz
    rw [rp_g4 hz]
  obtain ⟨A, hA⟩ := hF.isPP_zero hdec
  rw [hA.rp_eq_integral_Ioi hy]
  have hI := hA.integrableOn_Ioi_zero hy
  have hcongr : ∫ t in Ioi y, RV6.g4 t * rp RV6.g4 t = ∫ t in Ioi y, RV6.g4 t * A0 t :=
    setIntegral_congr_fun measurableSet_Ioi (fun t ht => by
      show RV6.g4 t * rp RV6.g4 t = RV6.g4 t * A0 t
      rw [rp_g4 (hy.trans ht)])
  rw [hcongr]
  have hd : ∀ x, 0 < x → HasDerivAt (fun t => -(A0 t * A0 t / 2)) (RV6.g4 x * A0 x) x := by
    intro x hx
    have h := (((hasDerivAt_A0 hx).fun_mul (hasDerivAt_A0 hx)).div_const 2).fun_neg
    convert h using 1
    ring
  have hint : IntegrableOn (fun t => RV6.g4 t * A0 t) (Ioi y) :=
    hI.congr_fun (fun t ht => by
      show RV6.g4 t * rp RV6.g4 t = RV6.g4 t * A0 t
      rw [rp_g4 (hy.trans ht)]) measurableSet_Ioi
  have hlim : Tendsto (fun t => -(A0 t * A0 t / 2)) atTop (𝓝 0) := by
    have h := ((tendsto_A0_atTop.mul tendsto_A0_atTop).div_const 2).neg
    simpa using h
  rw [integral_Ioi_of_hasDerivAt_of_tendsto (hd y hy).continuousAt.continuousWithinAt
    (fun x hx => hd x (hy.trans hx)) hint hlim]
  ring

/-! ### The counterterm -/

theorem hasDerivAt_inv_pow_prim (j : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => -(t⁻¹ ^ (j + 1) / ((j : ℝ) + 1))) (x⁻¹ ^ (j + 2)) x := by
  have hj : (j : ℝ) + 1 ≠ 0 := by positivity
  have hx0 : x ≠ 0 := hx.ne'
  have h := (((hasDerivAt_inv hx0).fun_pow (j + 1)).div_const ((j : ℝ) + 1)).fun_neg
  convert h using 1
  rw [Nat.add_sub_cancel]
  push_cast
  have hc : ((j : ℝ) + 1) / ((j : ℝ) + 1) = 1 := div_self hj
  first
    | linear_combination (-(x⁻¹ ^ j * (x ^ 2)⁻¹)) * hc
    | (field_simp; ring1)

theorem tendsto_inv_pow_prim (j : ℕ) : Tendsto (fun t : ℝ => -(t⁻¹ ^ (j + 1) / ((j : ℝ) + 1))) atTop (𝓝 0) := by
  have h := (((tendsto_inv_atTop_zero : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0)).pow (j + 1)).div_const
    ((j : ℝ) + 1)).neg
  simpa using h

theorem integral_inv_pow_Ioi (j : ℕ) {y : ℝ} (hy : 0 < y) :
    ∫ t in Ioi y, t⁻¹ ^ (j + 2) = y⁻¹ ^ (j + 1) / ((j : ℝ) + 1) := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg (hasDerivAt_inv_pow_prim j hy).continuousAt.continuousWithinAt
    (fun x hx => hasDerivAt_inv_pow_prim j (hy.trans hx))
    (fun x hx => pow_nonneg (inv_nonneg.mpr (hy.trans hx).le) _) (tendsto_inv_pow_prim j)]
  ring

theorem integrableOn_inv_pow_Ioi (j : ℕ) {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun t : ℝ => t⁻¹ ^ (j + 2)) (Ioi y) :=
  integrableOn_Ioi_deriv_of_nonneg (hasDerivAt_inv_pow_prim j hy).continuousAt.continuousWithinAt
    (fun x hx => hasDerivAt_inv_pow_prim j (hy.trans hx))
    (fun x hx => pow_nonneg (inv_nonneg.mpr (hy.trans hx).le) _) (tendsto_inv_pow_prim j)

theorem ctQ_eq_inv {t : ℝ} (ht : t ≠ 0) :
    ctQ t = 2 / 2187 * t⁻¹ ^ (6 + 2) + 4 * C0 / 81 * t⁻¹ ^ (3 + 2) + 2 * C0 ^ 2 / 3 * t⁻¹ ^ (0 + 2) := by
  unfold ctQ
  first
    | ring1
    | (field_simp; ring1)
    | (field_simp; done)

theorem integrableOn_ctQ_Ioi {y : ℝ} (hy : 0 < y) : IntegrableOn ctQ (Ioi y) := by
  have h : IntegrableOn (fun t : ℝ => 2 / 2187 * t⁻¹ ^ (6 + 2) + 4 * C0 / 81 * t⁻¹ ^ (3 + 2)
      + 2 * C0 ^ 2 / 3 * t⁻¹ ^ (0 + 2)) (Ioi y) :=
    ((Integrable.const_mul (integrableOn_inv_pow_Ioi 6 hy) (2 / 2187)).fun_add
      (Integrable.const_mul (integrableOn_inv_pow_Ioi 3 hy) (4 * C0 / 81))).fun_add
      (Integrable.const_mul (integrableOn_inv_pow_Ioi 0 hy) (2 * C0 ^ 2 / 3))
  exact h.congr_fun (fun t ht => (ctQ_eq_inv (hy.trans ht).ne').symm) measurableSet_Ioi

theorem integral_ctQ_Ioi {y : ℝ} (hy : 0 < y) :
    ∫ t in Ioi y, ctQ t = 2 / (15309 * y ^ 7) + C0 / (81 * y ^ 4) + 2 * C0 ^ 2 / (3 * y) := by
  have i8 : IntegrableOn (fun t : ℝ => 2 / 2187 * t⁻¹ ^ (6 + 2)) (Ioi y) :=
    Integrable.const_mul (integrableOn_inv_pow_Ioi 6 hy) (2 / 2187)
  have i5 : IntegrableOn (fun t : ℝ => 4 * C0 / 81 * t⁻¹ ^ (3 + 2)) (Ioi y) :=
    Integrable.const_mul (integrableOn_inv_pow_Ioi 3 hy) (4 * C0 / 81)
  have i2 : IntegrableOn (fun t : ℝ => 2 * C0 ^ 2 / 3 * t⁻¹ ^ (0 + 2)) (Ioi y) :=
    Integrable.const_mul (integrableOn_inv_pow_Ioi 0 hy) (2 * C0 ^ 2 / 3)
  have i85 : IntegrableOn (fun t : ℝ => 2 / 2187 * t⁻¹ ^ (6 + 2) + 4 * C0 / 81 * t⁻¹ ^ (3 + 2)) (Ioi y) :=
    i8.fun_add i5
  have e : ∫ t in Ioi y, ctQ t = ∫ t in Ioi y, (2 / 2187 * t⁻¹ ^ (6 + 2) + 4 * C0 / 81 * t⁻¹ ^ (3 + 2)
      + 2 * C0 ^ 2 / 3 * t⁻¹ ^ (0 + 2)) :=
    setIntegral_congr_fun measurableSet_Ioi (fun t ht => ctQ_eq_inv (hy.trans ht).ne')
  rw [e, integral_add i85 i2, integral_add i8 i5, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_inv_pow_Ioi 6 hy, integral_inv_pow_Ioi 3 hy, integral_inv_pow_Ioi 0 hy]
  have hy0 : y ≠ 0 := hy.ne'
  first
    | ring1
    | (push_cast; ring1)
    | (push_cast; field_simp; ring1)
    | (push_cast; field_simp; done)

/-! ### The constant term -/

theorem integrableOn_fQ_Ioi_pos {y : ℝ} (hy : 0 < y) (hy1 : y < 1) : IntegrableOn fQ (Ioi y) := by
  have h1 : IntegrableOn fQ (Ioc y 1) := (integrableOn_fQ_Ioc rungC0).mono_set (Ioc_subset_Ioc_left hy.le)
  rw [← Ioc_union_Ioi_eq_Ioi hy1.le]
  exact h1.union integrableOn_fQ_Ioi

theorem rp_PA0 {y : ℝ} (hy : 0 < y) (hy1 : y < 1) :
    rp (fun z => RV6.Pax z * rp (fun w => RV6.g4 w * rp RV6.g4 w) z) y
      = 1 / 2 * (∫ t in Ioi y, fQ t) + 1 / 2 * (2 / (15309 * y ^ 7) + C0 / (81 * y ^ 4) + 2 * C0 ^ 2 / (3 * y)) := by
  have hF : HasPP (fun z => RV6.Pax z * rp (fun w => RV6.g4 w * rp RV6.g4 w) z) :=
    (isLetter_Pax.mul (isLetter_g4.mul isLetter_g4.hasPP_rp).hasPP_rp).hasPP
  have hdec : Tendsto (fun z => RV6.Pax z * rp (fun w => RV6.g4 w * rp RV6.g4 w) z) atTop (𝓝 0) := by
    have h1 : Tendsto (fun z => RV6.Pax z * (A0 z ^ 2 / 2)) atTop (𝓝 0) := by
      have h2 := tendsto_Pax_atTop.mul ((tendsto_A0_atTop.pow 2).div_const 2)
      simpa using h2
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with z hz
    rw [rp_g4_A0 hz]
  obtain ⟨A, hA⟩ := hF.isPP_zero hdec
  rw [hA.rp_eq_integral_Ioi hy, ← integral_ctQ_Ioi hy, ← mul_add,
    ← integral_add (integrableOn_fQ_Ioi_pos hy hy1) (integrableOn_ctQ_Ioi hy), ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
  have ht0 : 0 < t := hy.trans ht
  show RV6.Pax t * rp (fun w => RV6.g4 w * rp RV6.g4 w) t = 1 / 2 * (fQ t + ctQ t)
  rw [rp_g4_A0 ht0]
  unfold fQ
  ring

/-- **Lemma N, analytic half**: `RI₃(P, g₄, g₄) = (2/π) Q₀₀`. -/
theorem RI3_Pax_g4_g4 : RI3 RV6.Pax RV6.g4 RV6.g4 = 2 / π * Q00 := by
  have hp0 : (Polynomial.C (1 / 15309) * Polynomial.X ^ 7 + Polynomial.C (C0 / 162) * Polynomial.X ^ 4
      + Polynomial.C (C0 ^ 2 / 3) * Polynomial.X : Polynomial ℝ).coeff 0 = 0 := by
    simp
  have hCT : HasCTzero (rp (fun z => RV6.Pax z * rp (fun w => RV6.g4 w * rp RV6.g4 w) z))
      (1 / 2 * ∫ t in Ioi 0, fQ t) := by
    refine HasCTzero.of_nhdsGT hp0 ?_
    have hb : Tendsto (fun y : ℝ => 1 / 2 * KQ0 * y) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun y : ℝ => 1 / 2 * KQ0 * y) (𝓝 0) (𝓝 0) := by
        have h2 : Tendsto (fun y : ℝ => y) (𝓝 0) (𝓝 0) := tendsto_id
        have h3 := h2.const_mul (1 / 2 * KQ0)
        rwa [mul_zero] at h3
      exact tendsto_nhdsWithin_of_tendsto_nhds h1
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [Ioo_mem_nhdsGT one_pos] with y hy
    have hy0 : 0 < y := hy.1
    have hy1 : y < 1 := hy.2
    have hsplit : ∫ t in Ioi 0, fQ t = (∫ t in (0 : ℝ)..y, fQ t) + ∫ t in Ioi y, fQ t := by
      rw [intervalIntegral.integral_of_le hy0.le, ← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        ((integrableOn_fQ_Ioc rungC0).mono_set (Ioc_subset_Ioc le_rfl hy1.le)) (integrableOn_fQ_Ioi_pos hy0 hy1),
        Ioc_union_Ioi_eq_Ioi hy0.le]
    have hp : (Polynomial.C (1 / 15309) * Polynomial.X ^ 7 + Polynomial.C (C0 / 162) * Polynomial.X ^ 4
        + Polynomial.C (C0 ^ 2 / 3) * Polynomial.X : Polynomial ℝ).eval y⁻¹
        = 1 / 2 * (2 / (15309 * y ^ 7) + C0 / (81 * y ^ 4) + 2 * C0 ^ 2 / (3 * y)) := by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X]
      have hy00 : y ≠ 0 := hy0.ne'
      first
        | ring1
        | (field_simp; ring1)
        | (field_simp; done)
    have e : rp (fun z => RV6.Pax z * rp (fun w => RV6.g4 w * rp RV6.g4 w) z) y - 1 / 2 * (∫ t in Ioi 0, fQ t)
        - (Polynomial.C (1 / 15309) * Polynomial.X ^ 7 + Polynomial.C (C0 / 162) * Polynomial.X ^ 4
          + Polynomial.C (C0 ^ 2 / 3) * Polynomial.X : Polynomial ℝ).eval y⁻¹
        = -(1 / 2 * ∫ t in (0 : ℝ)..y, fQ t) := by
      rw [rp_PA0 hy0 hy1, hp, hsplit]
      ring
    have hb2 : ‖∫ t in (0 : ℝ)..y, fQ t‖ ≤ KQ0 * |y - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const (fun t ht => ?_)
      rw [uIoc_of_le hy0.le] at ht
      rw [Real.norm_eq_abs]
      exact fQ_bound_Ioc rungC0 ⟨ht.1, ht.2.trans hy1.le⟩
    rw [sub_zero, abs_of_pos hy0] at hb2
    show ‖rp (fun z => RV6.Pax z * rp (fun w => RV6.g4 w * rp RV6.g4 w) z) y - 1 / 2 * (∫ t in Ioi 0, fQ t)
        - (Polynomial.C (1 / 15309) * Polynomial.X ^ 7 + Polynomial.C (C0 / 162) * Polynomial.X ^ 4
          + Polynomial.C (C0 ^ 2 / 3) * Polynomial.X : Polynomial ℝ).eval y⁻¹‖ ≤ 1 / 2 * KQ0 * y
    rw [e, norm_neg, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have h12 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    calc 1 / 2 * ‖∫ t in (0 : ℝ)..y, fQ t‖ ≤ 1 / 2 * (KQ0 * y) := mul_le_mul_of_nonneg_left hb2 h12
      _ = 1 / 2 * KQ0 * y := by ring
  unfold RI3
  rw [CTzero_eq hCT]
  unfold Q00
  simp only [fQ]
  have hπ : π ≠ 0 := Real.pi_pos.ne'
  first
    | ring1
    | (field_simp; ring1)
    | (field_simp; done)

end Tower.C6
