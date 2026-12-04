import Mathlib
import Tower.C6.HardCont

/-!
# Wave C6-L130: the length-one regularised integral of an even letter does not depend on the point

For even `k ≥ 4` and `x₀, x ∈ (0,1)` put `Vle(x₀, x, y) = ∫_{x₀}^x lO_{k-1}(ξ, y) dξ`.  The heat equation
`∂_ξ lc_k = dS_{k-1} = ∂_y ls_{k-1}` gives `∂_y Vle = lE_k(x) - lE_k(x₀)` (**`hasDerivAt_Vle`**), so
`rp lE_k(x) - rp lE_k(x₀) = -Vle` (**`rp_lE_sub`**: zero derivative, both sides tend to `0` at `∞`).  `Vle` is a single power
at `0` up to a remainder uniform in `ξ` (`isPPc_lO`), so it has no constant term (**`hasCTzero_Vle`**), and
**`RI1_lE_const`**: `RI₁(lE_k(x)) = RI₁(lE_k(x₀))`.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

theorem continuous_dS (k : ℕ) {y : ℝ} (hy : 0 < y) : Continuous (fun x => dS k x y) := by
  unfold dS
  refine continuous_tsum (fun p => by fun_prop) ((summable_mn 1 k hy).mul_left (2 * π)) (fun p x => ?_)
  have hB : 0 ≤ 2 * π * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ^ k) := by have := Real.pi_pos; positivity
  have hs := abs_sin_le_one (2 * π * ((p.1 : ℝ) + 1) * x)
  have he := (ew_pos y p).le
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg he, pow_one,
    show -(2 * π) * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ^ k) = -(2 * π * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ^ k)) by ring,
    abs_neg, abs_of_nonneg hB]
  calc 2 * π * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ^ k) * |Real.sin (2 * π * ((p.1 : ℝ) + 1) * x)| * ew y p
      ≤ 2 * π * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ^ k) * 1 * ew y p := by gcongr
    _ = 2 * π * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ^ k * ew y p) := by ring

/-- `∫_{x₀}^x lO_{k-1}(ξ, y) dξ`. -/
noncomputable def Vle (k : ℕ) (x0 x y : ℝ) : ℝ := ∫ ξ in x0..x, lO (k - 1) ξ y

theorem hasDerivAt_Vle {k : ℕ} (hk : 4 ≤ k) (x0 x : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun y => Vle k x0 x y) (lE k x y - lE k x0 y) y := by
  have hk2 : k - 2 + 1 = k - 1 := by omega
  have hk1 : k - 1 + 1 = k := by omega
  have hy2 : 0 < y / 2 := by linarith
  have hd : ∀ (ξ y' : ℝ), 0 < y' → HasDerivAt (fun y => lO (k - 1) ξ y) (-2 * dS (k - 1) ξ y') y' := by
    intro ξ y' hy'
    have h := hasDerivAt_ls_y (k - 2) ξ hy'
    rw [hk2] at h
    unfold lO
    exact h.const_mul (-2)
  have hbound : ∀ (ξ y' : ℝ), y / 2 < y' → ‖-2 * dS (k - 1) ξ y'‖ ≤ 2 * (2 * π * mnS 1 (k - 1) (y / 2)) := by
    intro ξ y' hy'
    have h1 := abs_dS_le (k - 1) ξ (show 0 < y' by linarith)
    have h2 := mnS_anti 1 (k - 1) hy2 hy'.le
    rw [Real.norm_eq_abs, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
    have := Real.pi_pos
    nlinarith
  have hint : IntervalIntegrable (fun ξ => lO (k - 1) ξ y) volume x0 x :=
    (continuous_lO_x (k := k - 1) (by omega) hy).intervalIntegrable _ _
  have hs : Ioi (y / 2) ∈ 𝓝 y := Ioi_mem_nhds (by linarith)
  have hres := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := fun y ξ => lO (k - 1) ξ y) (F' := fun y ξ => -2 * dS (k - 1) ξ y) (x₀ := y) (a := x0) (b := x)
    (bound := fun _ => 2 * (2 * π * mnS 1 (k - 1) (y / 2))) hs
    ((eventually_gt_nhds hy).mono (fun y' hy' => (continuous_lO_x (k := k - 1) (by omega) hy').aestronglyMeasurable))
    hint
    (continuous_const.mul (continuous_dS (k - 1) hy)).aestronglyMeasurable
    (ae_of_all _ (fun ξ _ y' hy' => hbound ξ y' (mem_Ioi.mp hy')))
    intervalIntegrable_const
    (ae_of_all _ (fun ξ _ y' hy' => hd ξ y' (by have := mem_Ioi.mp hy'; linarith)))
  have hD : HasDerivAt (fun y' => Vle k x0 x y') (∫ ξ in x0..x, -2 * dS (k - 1) ξ y) y := hres.2
  have hval : ∫ ξ in x0..x, -2 * dS (k - 1) ξ y = lE k x y - lE k x0 y := by
    rw [intervalIntegral.integral_const_mul]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun ξ => lc (k - 1 + 1) ξ y)
      (f' := fun ξ => dS (k - 1) ξ y) (a := x0) (b := x) (fun ξ _ => hasDerivAt_lc_x (k - 1) hy ξ)
      ((continuous_dS (k - 1) hy).intervalIntegrable _ _)
    rw [hftc, hk1]
    unfold lE
    ring
  rw [hval] at hD
  exact hD

/-- **`rp lE_k(x) - rp lE_k(x₀) = -Vle`**. -/
theorem rp_lE_sub {k : ℕ} (hk : 4 ≤ k) (he : Even k) {x0 x : ℝ} (hx00 : 0 < x0) (hx01 : x0 < 1) (hx0 : 0 < x)
    (hx1 : x < 1) {y : ℝ} (hy : 0 < y) : rp (lE k x) y - rp (lE k x0) y = -Vle k x0 x y := by
  have hf := isPP_lE (by omega : 2 ≤ k) he hx0 hx1
  have hf0 := isPP_lE (by omega : 2 ≤ k) he hx00 hx01
  let D : ℝ → ℝ := fun t => rp (lE k x) t - rp (lE k x0) t + Vle k x0 x t
  have hDd : ∀ t, 0 < t → HasDerivAt D 0 t := by
    intro t ht
    have h1 := hasDerivAt_rp hf.continuousOn ht
    have h2 := hasDerivAt_rp hf0.continuousOn ht
    have h3 := hasDerivAt_Vle hk x0 x ht
    have h4 := (h1.sub h2).add h3
    refine h4.congr_deriv ?_
    ring
  have hconst : ∀ Y, 0 < Y → D Y = D y := by
    intro Y hY
    have hsub : ∀ t ∈ uIcc y Y, 0 < t := by
      intro t ht
      rcases le_total y Y with h | h
      · rw [uIcc_of_le h] at ht
        exact lt_of_lt_of_le hy ht.1
      · rw [uIcc_of_ge h] at ht
        exact lt_of_lt_of_le hY ht.1
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := D) (f' := fun _ => (0 : ℝ)) (a := y) (b := Y)
      (fun t ht => hDd t (hsub t ht)) intervalIntegrable_const
    simp only [intervalIntegral.integral_zero] at h
    linarith
  -- the limit at infinity
  obtain ⟨-, K, κ, hK, hκ, -, hinf⟩ := hf
  obtain ⟨-, K0, κ0, hK0, hκ0, -, hinf0⟩ := hf0
  have hexp : ∀ c : ℝ, 0 < c → Tendsto (fun Y : ℝ => Real.exp (-(c * Y))) atTop (𝓝 0) := by
    intro c hc
    have h1 : Tendsto (fun Y : ℝ => -(c * Y)) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hc)).congr (fun Y => rfl)
    exact (Real.tendsto_exp_atBot.comp h1).congr (fun Y => rfl)
  have hrp_top : ∀ (f : ℝ → ℝ) {A : Polynomial ℝ} {Kf κf : ℝ}, IsPP f A (Polynomial.C ((bernoulli k : ℝ) / k)) →
      0 ≤ Kf → 0 < κf → (∀ t, 1 ≤ t → |f t - (Polynomial.C ((bernoulli k : ℝ) / k)).eval t| ≤ Kf * Real.exp (-(κf * t))) →
      ∀ Y, 1 ≤ Y → |rp f Y + (bernoulli k : ℝ) / k * Y| ≤ Kf / κf * Real.exp (-(κf * Y)) := by
    intro f A Kf κf hfp hKf hκf hinff Y hY
    rw [hfp.rp_eq_of_one_le hY, intB_C]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, pow_one]
    have hI : IntegrableOn (fun t => Kf * Real.exp (-κf * t)) (Ioi Y) :=
      Integrable.const_mul (exp_neg_integrableOn_Ioi Y hκf) Kf
    have hb : ‖∫ t in Ioi Y, rinf f (Polynomial.C ((bernoulli k : ℝ) / k)) t‖ ≤ ∫ t in Ioi Y, Kf * Real.exp (-κf * t) := by
      refine norm_integral_le_of_norm_le hI (ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => ?_))
      simp only [Real.norm_eq_abs, neg_mul]
      exact hinff t (hY.trans (le_of_lt ht))
    have hval : ∫ t in Ioi Y, Kf * Real.exp (-κf * t) = Kf / κf * Real.exp (-(κf * Y)) := by
      rw [integral_const_mul, integral_exp_mul_Ioi (a := -κf) (by linarith) Y, neg_div_neg_eq, neg_mul]
      ring
    rw [Real.norm_eq_abs, hval] at hb
    have e : (∫ t in Ioi Y, rinf f (Polynomial.C ((bernoulli k : ℝ) / k)) t) - (bernoulli k : ℝ) / k * Y
        + (bernoulli k : ℝ) / k * Y = ∫ t in Ioi Y, rinf f (Polynomial.C ((bernoulli k : ℝ) / k)) t := by ring
    rw [e]
    exact hb
  have hlim1 : Tendsto (fun Y => rp (lE k x) Y - rp (lE k x0) Y) atTop (𝓝 0) := by
    have hb : Tendsto (fun Y => K / κ * Real.exp (-(κ * Y)) + K0 / κ0 * Real.exp (-(κ0 * Y))) atTop (𝓝 0) := by
      have h := ((hexp κ hκ).const_mul (K / κ)).add ((hexp κ0 hκ0).const_mul (K0 / κ0))
      simpa using h
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [eventually_ge_atTop 1] with Y hY
    have a1 := hrp_top (lE k x) (isPP_lE (by omega : 2 ≤ k) he hx0 hx1) hK hκ hinf Y hY
    have a2 := hrp_top (lE k x0) (isPP_lE (by omega : 2 ≤ k) he hx00 hx01) hK0 hκ0 hinf0 Y hY
    rw [Real.norm_eq_abs]
    have e : rp (lE k x) Y - rp (lE k x0) Y
        = (rp (lE k x) Y + (bernoulli k : ℝ) / k * Y) - (rp (lE k x0) Y + (bernoulli k : ℝ) / k * Y) := by ring
    rw [e]
    exact (abs_sub _ _).trans (add_le_add a1 a2)
  have hlim2 : Tendsto (fun Y => Vle k x0 x Y) atTop (𝓝 0) := by
    have hb : Tendsto (fun Y => |x - x0| * (2 * lcA (k - 1) * Real.exp (-(π * Y)))) atTop (𝓝 0) := by
      have h := ((hexp π Real.pi_pos).const_mul (2 * lcA (k - 1))).const_mul |x - x0|
      simpa using h
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [eventually_ge_atTop 1] with Y hY
    have hb2 : ∀ ξ ∈ Set.uIoc x0 x, ‖lO (k - 1) ξ Y‖ ≤ 2 * lcA (k - 1) * Real.exp (-(π * Y)) := by
      intro ξ _
      unfold lO
      rw [Real.norm_eq_abs, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
      have := abs_ls_le (k - 1) ξ hY
      linarith
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hb2
    unfold Vle
    calc ‖∫ ξ in x0..x, lO (k - 1) ξ Y‖ ≤ 2 * lcA (k - 1) * Real.exp (-(π * Y)) * |x - x0| := h
      _ = |x - x0| * (2 * lcA (k - 1) * Real.exp (-(π * Y))) := by ring
  have hlimD : Tendsto D atTop (𝓝 (0 + 0)) := hlim1.add hlim2
  rw [add_zero] at hlimD
  have hev : ∀ᶠ Y in atTop, D Y = D y := by
    filter_upwards [eventually_gt_atTop 0] with Y hY
    exact hconst Y hY
  have hDy : D y = 0 := tendsto_nhds_unique ((tendsto_const_nhds (x := D y)).congr' (hev.mono
    (fun Y h => h.symm))) hlimD
  have : rp (lE k x) y - rp (lE k x0) y + Vle k x0 x y = 0 := hDy
  linarith

/-- `Vle` has no constant term at `0`. -/
theorem hasCTzero_Vle {k : ℕ} (hk : 4 ≤ k) (he : Even k) {x0 x : ℝ} (hx00 : 0 < x0) (hx01 : x0 < 1) (hx0 : 0 < x)
    (hx1 : x < 1) : HasCTzero (fun y => Vle k x0 x y) 0 := by
  have ho : Odd (k - 1) := by
    obtain ⟨j, hj⟩ := he
    exact ⟨j - 1, by omega⟩
  set δ : ℝ := min (min x0 (1 - x0)) (min x (1 - x)) with hδdef
  have hδ0 : 0 < δ := lt_min (lt_min hx00 (by linarith)) (lt_min hx0 (by linarith))
  have hδ1 : δ ≤ x0 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ 1 - x0 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ3 : δ ≤ x := (min_le_right _ _).trans (min_le_left _ _)
  have hδ4 : δ ≤ 1 - x := (min_le_right _ _).trans (min_le_right _ _)
  set c : ℝ → ℝ := fun ξ => (-1) ^ ((k - 1 - 1) / 2) * (bernoulliFun (k - 1) ξ / ((k - 1 : ℕ) : ℝ)) with hc
  have hcc : Continuous c := by
    have := continuous_bernoulliFun' (k - 1)
    rw [hc]
    fun_prop
  set P : ℝ := ∫ ξ in x0..x, c ξ with hP
  set K : ℝ := KLet (k - 1) δ with hK
  have hκ : 0 < π * δ / 2 := by have := Real.pi_pos; positivity
  have hrem : ∀ ξ ∈ Set.uIoc x0 x, ∀ y, 0 < y → y ≤ 1 →
      ‖lO (k - 1) ξ y - c ξ * y⁻¹ ^ (k - 1)‖ ≤ K * Real.exp (-(π * δ / 2 / y)) := by
    intro ξ hξ y hy hy1
    have hξ' : δ ≤ ξ ∧ ξ ≤ 1 - δ := by
      rcases le_total x0 x with h | h
      · rw [uIoc_of_le h] at hξ
        constructor <;> linarith [hξ.1, hξ.2]
      · rw [uIoc_of_ge h] at hξ
        constructor <;> linarith [hξ.1, hξ.2]
    have hpp := isPPc_lO (k := k - 1) (by omega) ho hδ0 hξ'.1 hξ'.2
    have h := hpp.2.2.2.1 y hy hy1
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] at h
    rw [Real.norm_eq_abs]
    exact h
  refine HasCTzero.of_nhdsGT (p := Polynomial.C P * Polynomial.X ^ (k - 1))
    (by rw [Polynomial.coeff_C_mul_X_pow]; exact if_neg (by omega)) ?_
  have hb1 : Tendsto (fun y : ℝ => -(π * δ / 2 / y)) (𝓝[>] 0) atBot := by
    have h := tendsto_neg_atTop_atBot.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop hκ)
    refine h.congr (fun y => ?_)
    simp [Function.comp, div_eq_mul_inv]
  have hb : Tendsto (fun y => |x - x0| * (K * Real.exp (-(π * δ / 2 / y)))) (𝓝[>] 0) (𝓝 0) := by
    have h := ((Real.tendsto_exp_atBot.comp hb1).const_mul K).const_mul |x - x0|
    simpa using h
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [Ioo_mem_nhdsGT one_pos] with y hy
  have hy0 : 0 < y := hy.1
  have hi1 : IntervalIntegrable (fun ξ => lO (k - 1) ξ y) volume x0 x :=
    (continuous_lO_x (k := k - 1) (by omega) hy0).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun ξ => c ξ * y⁻¹ ^ (k - 1)) volume x0 x :=
    (hcc.mul continuous_const).intervalIntegrable _ _
  have e : Vle k x0 x y - 0 - (Polynomial.C P * Polynomial.X ^ (k - 1)).eval y⁻¹
      = ∫ ξ in x0..x, (lO (k - 1) ξ y - c ξ * y⁻¹ ^ (k - 1)) := by
    rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_mul_const]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    unfold Vle
    rw [hP]
    ring
  rw [e]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (fun ξ hξ => hrem ξ hξ y hy0 hy.2.le)
  calc ‖∫ ξ in x0..x, (lO (k - 1) ξ y - c ξ * y⁻¹ ^ (k - 1))‖
      ≤ K * Real.exp (-(π * δ / 2 / y)) * |x - x0| := h
    _ = |x - x0| * (K * Real.exp (-(π * δ / 2 / y))) := by ring

/-- **`RI₁(lE_k(x))` does not depend on `x ∈ (0,1)`.** -/
theorem RI1_lE_const {k : ℕ} (hk : 4 ≤ k) (he : Even k) {x0 x : ℝ} (hx00 : 0 < x0) (hx01 : x0 < 1) (hx0 : 0 < x)
    (hx1 : x < 1) : RI1 (lE k x) = RI1 (lE k x0) := by
  have hf0 := isPP_lE (by omega : 2 ≤ k) he hx00 hx01
  obtain ⟨c0, c1⟩ := coeff_CX_pow_zero_one ((-1) ^ (k / 2) * (bernoulliFun k x0 / k)) (k := k) (by omega)
  have h0 := (hf0.isPP_rp c0 c1).hasCTzero
  have hV := hasCTzero_Vle hk he hx00 hx01 hx0 hx1
  have hsum := h0.add (hV.const_mul (-1))
  have hcongr : CTzero (rp (lE k x)) = CTzero (fun y => rp (lE k x0) y + (-1) * Vle k x0 x y) :=
    CTzero_congr (F := rp (lE k x)) (G := fun y => rp (lE k x0) y + (-1) * Vle k x0 x y)
      (fun y hy => by have := rp_lE_sub hk he hx00 hx01 hx0 hx1 hy; linarith)
  unfold RI1
  rw [hcongr, CTzero_eq hsum, CTzero_eq h0]
  ring

end Tower.C6
