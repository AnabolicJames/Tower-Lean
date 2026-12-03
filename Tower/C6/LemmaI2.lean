import Mathlib
import Tower.C6.LemmaI1

/-!
# Wave C6-L69: (I2), the integration by parts

Step 11, part 6 of the Gram rung (Lemma R′).  For `g` with expansions `A_g(1/y)` at `0` (no constant,
no `1/y` term) and `cg` at `∞`, `r = rp g` has `A_r = intA A_g + C cz` and `B_r = C(-cg) X`.  For every
integer `w ≤ 0`, integrating `Φ = (r + cg y) y^w` over `(1, ∞)` and `Ψ = (r - A_r(1/y)) y^w` over `(0, 1]`
gives
`w MsAB r A_r B_r w = MsAB g A_g (C cg) (w+1) + polInf (C cg) (w+1) - polZero A_g (w+1) - cg - A_r(1)
  - w polInf B_r w + w polZero A_r w`.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

theorem isPP_rp_C {g : ℝ → ℝ} {Ag : Polynomial ℝ} {cg : ℝ} (hg : IsPP g Ag (Polynomial.C cg))
    (hA0 : Ag.coeff 0 = 0) (hA1 : Ag.coeff 1 = 0) :
    IsPP (rp g) (intA Ag + Polynomial.C (czero g Ag (Polynomial.C cg)))
      (Polynomial.C (-cg) * Polynomial.X ^ 1) := by
  have h := hg.isPP_rp hA0 hA1
  rw [neg_intB_C] at h
  exact h

theorem i2_hasDerivAt_Ar {Ag : Polynomial ℝ} (hA0 : Ag.coeff 0 = 0) (hA1 : Ag.coeff 1 = 0) (cz : ℝ) {y : ℝ}
    (hy : 0 < y) : HasDerivAt (fun y => (intA Ag + Polynomial.C cz).eval y⁻¹) (-Ag.eval y⁻¹) y := by
  have h := (hasDerivAt_intA hA0 hA1 hy).add_const cz
  have e : (fun y : ℝ => (intA Ag + Polynomial.C cz).eval y⁻¹) = fun y => (intA Ag).eval y⁻¹ + cz := by
    funext y
    rw [Polynomial.eval_add, Polynomial.eval_C]
  rw [e]
  exact h

/-! ### The two primitives -/

theorem i2_hasDerivAt_top {g : ℝ → ℝ} (hc : ContinuousOn g (Ioi 0)) (cg : ℝ) (w : ℤ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun y => (rp g y + cg * y) * y ^ w)
      ((-g y + cg) * y ^ w + (rp g y + cg * y) * ((w : ℝ) * y ^ (w - 1))) y := by
  have h := ((hasDerivAt_rp hc hy).fun_add ((hasDerivAt_id' (x := y)).const_mul cg)).fun_mul
    (hasDerivAt_zpow w y (Or.inl hy.ne'))
  refine h.congr_deriv ?_
  ring

theorem i2_hasDerivAt_bot {g : ℝ → ℝ} (hc : ContinuousOn g (Ioi 0)) {Ag Ar : Polynomial ℝ}
    (hAr : ∀ y, 0 < y → HasDerivAt (fun y => Ar.eval y⁻¹) (-Ag.eval y⁻¹) y) (w : ℤ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun y => (rp g y - Ar.eval y⁻¹) * y ^ w)
      ((-g y + Ag.eval y⁻¹) * y ^ w + (rp g y - Ar.eval y⁻¹) * ((w : ℝ) * y ^ (w - 1))) y := by
  have h := ((hasDerivAt_rp hc hy).fun_sub (hAr y hy)).fun_mul (hasDerivAt_zpow w y (Or.inl hy.ne'))
  refine h.congr_deriv ?_
  ring

/-! ### The limits -/

theorem i2_tendsto_top {g : ℝ → ℝ} {Ar : Polynomial ℝ} {cg : ℝ}
    (hr : IsPP (rp g) Ar (Polynomial.C (-cg) * Polynomial.X ^ 1)) {w : ℤ} (hw : w ≤ 0) :
    Tendsto (fun y => (rp g y + cg * y) * y ^ w) atTop (𝓝 0) := by
  obtain ⟨-, K, κ, hK, hκ, -, hinf⟩ := hr
  have hb : Tendsto (fun u => K * Real.exp (-(κ * u))) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hκ)).const_mul K
    rw [mul_zero] at h1
    exact h1
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
  have h1 := hinf y hy
  have e : rp g y - (Polynomial.C (-cg) * Polynomial.X ^ 1).eval y = rp g y + cg * y := by
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    ring
  rw [e] at h1
  have hyw0 : 0 < y ^ w := zpow_pos (by linarith) w
  have hyw1 : y ^ w ≤ 1 := zpow_le_one_of_nonpos₀ hy hw
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hyw0]
  calc |rp g y + cg * y| * y ^ w ≤ |rp g y + cg * y| * 1 :=
        mul_le_mul_of_nonneg_left hyw1 (abs_nonneg _)
    _ = |rp g y + cg * y| := mul_one _
    _ ≤ K * Real.exp (-(κ * y)) := h1

theorem i2_tendsto_bot {g : ℝ → ℝ} {Ar Br : Polynomial ℝ} (hr : IsPP (rp g) Ar Br) {w : ℤ} (hw : w ≤ 0) :
    Tendsto (fun y => (rp g y - Ar.eval y⁻¹) * y ^ w) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨-, K, κ, hK, hκ, h0, -⟩ := hr
  obtain ⟨n, hn⟩ : ∃ n : ℕ, w = -(n : ℤ) := ⟨(-w).toNat, by omega⟩
  have hκ2 : 0 < κ / 2 := half_pos hκ
  have h1 : Tendsto (fun y : ℝ => -(κ / 2 * y⁻¹)) (𝓝[>] 0) atBot :=
    (tendsto_neg_atTop_atBot.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop hκ2)).congr (fun y => rfl)
  have hb : Tendsto (fun y => K * ((2 / κ) ^ n * n.factorial) * Real.exp (-(κ / 2 * y⁻¹))) (𝓝[>] 0) (𝓝 0) := by
    have h2 := (Real.tendsto_exp_atBot.comp h1).const_mul (K * ((2 / κ) ^ n * n.factorial))
    rw [mul_zero] at h2
    exact h2
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [Ioo_mem_nhdsGT one_pos] with y hy
  have hy0 : 0 < y := hy.1
  have hyi : 0 ≤ y⁻¹ := (inv_pos.mpr hy0).le
  have hpow : y ^ w = y⁻¹ ^ n := by rw [hn, zpow_neg, zpow_natCast, ← inv_pow]
  have hb0 := h0 y hy0 hy.2.le
  have hpe := pow_mul_exp_neg_le n hκ hyi
  have e1 : Real.exp (-(κ / y)) = Real.exp (-(κ * y⁻¹)) := by rw [div_eq_mul_inv]
  rw [e1] at hb0
  rw [Real.norm_eq_abs, abs_mul, hpow, abs_of_nonneg (pow_nonneg hyi n)]
  calc |rp g y - Ar.eval y⁻¹| * y⁻¹ ^ n ≤ K * Real.exp (-(κ * y⁻¹)) * y⁻¹ ^ n :=
        mul_le_mul_of_nonneg_right hb0 (pow_nonneg hyi n)
    _ = K * (y⁻¹ ^ n * Real.exp (-(κ * y⁻¹))) := by ring
    _ ≤ K * ((2 / κ) ^ n * n.factorial * Real.exp (-(κ / 2 * y⁻¹))) := mul_le_mul_of_nonneg_left hpe hK
    _ = K * ((2 / κ) ^ n * n.factorial) * Real.exp (-(κ / 2 * y⁻¹)) := by ring

/-! ### The two integrations by parts -/

theorem i2_top {g : ℝ → ℝ} {Ag Ar : Polynomial ℝ} {cg : ℝ} (hg : IsPP g Ag (Polynomial.C cg))
    (hr : IsPP (rp g) Ar (Polynomial.C (-cg) * Polynomial.X ^ 1)) {w : ℤ} (hw : w ≤ 0) :
    (w : ℝ) * (∫ y in Ioi 1, (rp g y - (Polynomial.C (-cg) * Polynomial.X ^ 1).eval y) * y ^ (w - 1))
      = -(rp g 1 + cg) + ∫ y in Ioi 1, (g y - (Polynomial.C cg).eval y) * y ^ (w + 1 - 1) := by
  have hc := hg.continuousOn
  have t2 := hg.integrableOn_top (w + 1)
  have t3 := hr.integrableOn_top w
  have hd : ∀ y ∈ Ioi (1 : ℝ), HasDerivAt (fun y => (rp g y + cg * y) * y ^ w)
      ((w : ℝ) * ((rp g y - (Polynomial.C (-cg) * Polynomial.X ^ 1).eval y) * y ^ (w - 1))
        - (g y - (Polynomial.C cg).eval y) * y ^ (w + 1 - 1)) y := by
    intro y hy
    have hy0 : (0 : ℝ) < y := lt_trans one_pos hy
    refine (i2_hasDerivAt_top hc cg w hy0).congr_deriv ?_
    rw [show w + 1 - 1 = w by ring]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    ring
  have hint : IntegrableOn (fun y => (w : ℝ) * ((rp g y - (Polynomial.C (-cg) * Polynomial.X ^ 1).eval y)
      * y ^ (w - 1)) - (g y - (Polynomial.C cg).eval y) * y ^ (w + 1 - 1)) (Ioi 1) :=
    Integrable.sub (Integrable.const_mul t3 (w : ℝ)) t2
  have hcont : ContinuousWithinAt (fun y => (rp g y + cg * y) * y ^ w) (Ici 1) 1 :=
    (i2_hasDerivAt_top hc cg w one_pos).continuousAt.continuousWithinAt
  have hF := integral_Ioi_of_hasDerivAt_of_tendsto hcont hd hint (i2_tendsto_top hr hw)
  rw [integral_sub (Integrable.const_mul t3 (w : ℝ)) t2, integral_const_mul] at hF
  simp only [one_zpow, mul_one] at hF
  linear_combination hF

theorem i2_bot {g : ℝ → ℝ} {Ag Bg Ar Br : Polynomial ℝ} (hg : IsPP g Ag Bg) (hr : IsPP (rp g) Ar Br)
    (hAr : ∀ y, 0 < y → HasDerivAt (fun y => Ar.eval y⁻¹) (-Ag.eval y⁻¹) y) {w : ℤ} (hw : w ≤ 0) :
    (w : ℝ) * (∫ y in Ioc 0 1, (rp g y - Ar.eval y⁻¹) * y ^ (w - 1))
      = (rp g 1 - Ar.eval 1) + ∫ y in Ioc 0 1, (g y - Ag.eval y⁻¹) * y ^ (w + 1 - 1) := by
  have hc := hg.continuousOn
  have b2 := hg.integrableOn_bot (w + 1)
  have b3 := hr.integrableOn_bot w
  have hd : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun y => (rp g y - Ar.eval y⁻¹) * y ^ w)
      ((w : ℝ) * ((rp g y - Ar.eval y⁻¹) * y ^ (w - 1)) - (g y - Ag.eval y⁻¹) * y ^ (w + 1 - 1)) y := by
    intro y hy
    refine (i2_hasDerivAt_bot hc hAr w hy.1).congr_deriv ?_
    rw [show w + 1 - 1 = w by ring]
    ring
  have hint : IntervalIntegrable (fun y => (w : ℝ) * ((rp g y - Ar.eval y⁻¹) * y ^ (w - 1))
      - (g y - Ag.eval y⁻¹) * y ^ (w + 1 - 1)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact Integrable.sub (Integrable.const_mul b3 (w : ℝ)) b2
  have hb : Tendsto (fun y => (rp g y - Ar.eval y⁻¹) * y ^ w) (𝓝[<] 1)
      (𝓝 ((rp g 1 - Ar.eval 1⁻¹) * 1 ^ w)) :=
    (i2_hasDerivAt_bot hc hAr w one_pos).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hd hint
    (i2_tendsto_bot hr hw) hb
  rw [intervalIntegral.integral_of_le zero_le_one, integral_sub (Integrable.const_mul b3 (w : ℝ)) b2,
    integral_const_mul] at hF
  simp only [inv_one, one_zpow, mul_one, sub_zero] at hF
  linear_combination hF

/-! ### (I2) before the constants -/

/-- **(I2), integrated by parts.**  For every integer `w ≤ 0`. -/
theorem MsAB_rp_ibp {g : ℝ → ℝ} {Ag : Polynomial ℝ} {cg : ℝ} (hg : IsPP g Ag (Polynomial.C cg))
    (hA0 : Ag.coeff 0 = 0) (hA1 : Ag.coeff 1 = 0) {w : ℤ} (hw : w ≤ 0) :
    (w : ℝ) * MsAB (rp g) (intA Ag + Polynomial.C (czero g Ag (Polynomial.C cg)))
        (Polynomial.C (-cg) * Polynomial.X ^ 1) w
      = MsAB g Ag (Polynomial.C cg) (w + 1) + polInf (Polynomial.C cg) (w + 1) - polZero Ag (w + 1) - cg
        - (intA Ag + Polynomial.C (czero g Ag (Polynomial.C cg))).eval 1
        - w * polInf (Polynomial.C (-cg) * Polynomial.X ^ 1) w
        + w * polZero (intA Ag + Polynomial.C (czero g Ag (Polynomial.C cg))) w := by
  obtain ⟨Ar, hAr⟩ : ∃ Ar : Polynomial ℝ, Ar = intA Ag + Polynomial.C (czero g Ag (Polynomial.C cg)) :=
    ⟨_, rfl⟩
  rw [← hAr]
  have hr : IsPP (rp g) Ar (Polynomial.C (-cg) * Polynomial.X ^ 1) := by
    rw [hAr]
    exact isPP_rp_C hg hA0 hA1
  have hAd : ∀ y, 0 < y → HasDerivAt (fun y => Ar.eval y⁻¹) (-Ag.eval y⁻¹) y := by
    intro y hy
    rw [hAr]
    exact i2_hasDerivAt_Ar hA0 hA1 _ hy
  have hT := i2_top hg hr hw
  have hB := i2_bot hg hr hAd hw
  unfold MsAB
  linear_combination hT + hB

end Tower.C6
