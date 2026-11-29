import Mathlib
import Tower.C6.Mstar

/-!
# The Gram rung, step 7 (preparation): integration by parts in regularised words

The `t`-derivative of a word on the line replaces one letter by a `y`-derivative (the heat equation of wave C6-L26), and
integration by parts then lowers the length: the line form of Brunault–Zudilin's (22).  A regularised primitive is determined
by its derivative and its constant term at `∞` (`rp_eq_of_hasDerivAt`); `rp` itself has no constant term there
(`IsPP.hasCTtop_rp`).  For `u` with pure-power expansions `A` at `0`, `B` at `∞` and derivative `du`:
`rp du = B₀ - u` (`rp_deriv`), `rp (du · rp h) = rp (u h) - u · rp h` (`rp_ibp`), and for letters `f, g, h`
`RI₃(f, g, du) = B₀ RI₂(f, g) - RI₂(f, g u)`, `RI₃(f, du, h) = RI₂(f, u h) - RI₂(f u, h)`,
`RI₃(du, g, h) = RI₂(u g, h) - A₀ RI₂(g, h)`, `RI₂(f, du) = B₀ RI₁ f - RI₁(f u)`, `RI₂(du, g) = RI₁(u g) - A₀ RI₁ g`.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

/-! ### Constant terms at `∞` -/

theorem IsPP.hasCTtop {f : ℝ → ℝ} {A B : Polynomial ℝ} (hf : IsPP f A B) : HasCTtop f (B.coeff 0) := by
  obtain ⟨-, K, κ, -, hκ, -, hinf⟩ := hf
  refine ⟨B - Polynomial.C (B.coeff 0), by simp, ?_⟩
  have hb : Tendsto (fun y => K * Real.exp (-(κ * y))) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hκ)).const_mul K
    rw [mul_zero] at h1
    exact h1
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [eventually_ge_atTop 1] with y hy
  rw [Real.norm_eq_abs]
  have e : f y - B.coeff 0 - (B - Polynomial.C (B.coeff 0)).eval y = f y - B.eval y := by
    simp only [Polynomial.eval_sub, Polynomial.eval_C]
    ring
  rw [e]
  exact hinf y hy

theorem HasCTtop.const (c : ℝ) : HasCTtop (fun _ => c) c :=
  HasCTtop.of_tendsto tendsto_const_nhds

theorem HasCTtop.sub {F G : ℝ → ℝ} {c d : ℝ} (hF : HasCTtop F c) (hG : HasCTtop G d) :
    HasCTtop (fun y => F y - G y) (c - d) := by
  have h := hF.add (hG.const_mul (-1))
  have e1 : (fun y => F y + -1 * G y) = (fun y => F y - G y) := funext (fun y => by ring)
  have e2 : c + -1 * d = c - d := by ring
  rw [e1, e2] at h
  exact h

/-- A regularised primitive is determined by its derivative and its constant term at `∞`. -/
theorem rp_eq_of_hasDerivAt {F Φ : ℝ → ℝ} {c : ℝ} (hF : ContinuousOn F (Ioi 0))
    (hΦ : ∀ y, 0 < y → HasDerivAt Φ (-F y) y) (hc : HasCTtop Φ c) {y : ℝ} (hy : 0 < y) :
    rp F y = Φ y - c := by
  have hint : ∀ Y, 0 < Y → ∫ t in (1 : ℝ)..Y, F t = Φ 1 - Φ Y := by
    intro Y hY
    have hI : IntervalIntegrable (fun t => -F t) volume 1 Y :=
      ((hF.mono (uIcc_one_subset hY)).neg).intervalIntegrable
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Φ) (f' := fun t => -F t)
      (fun t ht => hΦ t (uIcc_one_subset hY ht)) hI
    rw [intervalIntegral.integral_neg] at h1
    linarith
  have hCT : HasCTtop (fun Y => ∫ t in (1 : ℝ)..Y, F t) (Φ 1 - c) := by
    have h2 := (HasCTtop.const (Φ 1)).sub hc
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with Y hY
    rw [hint Y hY]
  unfold rp
  rw [CTtop_eq hCT, hint y hy]
  ring

theorem IsPP.hasCTtop_rp {f : ℝ → ℝ} {A B : Polynomial ℝ} (hf : IsPP f A B) : HasCTtop (rp f) 0 := by
  refine ⟨-intB B, by simp [intB_coeff_zero], ?_⟩
  have hI := hf.integrableOn_rinf
  have hlim : Tendsto (fun Y => ∫ t in (1 : ℝ)..Y, rinf f B t) atTop (𝓝 (∫ t in Ioi 1, rinf f B t)) :=
    intervalIntegral_tendsto_integral_Ioi 1 hI tendsto_id
  have hsplit : ∀ Y, 1 ≤ Y →
      ∫ t in Ioi Y, rinf f B t = (∫ t in Ioi 1, rinf f B t) - ∫ t in (1 : ℝ)..Y, rinf f B t := by
    intro Y hY
    rw [intervalIntegral.integral_of_le hY, ← Ioc_union_Ioi_eq_Ioi hY,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi (hI.mono_set Ioc_subset_Ioi_self)
        (hI.mono_set (Ioi_subset_Ioi hY))]
    ring
  have h3 : Tendsto (fun Y => (∫ t in Ioi 1, rinf f B t) - ∫ t in (1 : ℝ)..Y, rinf f B t) atTop (𝓝 0) := by
    have h4 := (tendsto_const_nhds : Tendsto (fun _ : ℝ => ∫ t in Ioi 1, rinf f B t) atTop
      (𝓝 (∫ t in Ioi 1, rinf f B t))).sub hlim
    rw [sub_self] at h4
    exact h4
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with Y hY
  rw [hf.rp_eq_of_one_le hY, hsplit Y hY, Polynomial.eval_neg]
  ring

/-! ### Integration by parts -/

theorem rp_deriv {u du : ℝ → ℝ} {A B : Polynomial ℝ} (hu : IsPP u A B)
    (hd : ∀ y, 0 < y → HasDerivAt u (du y) y) (hdc : ContinuousOn du (Ioi 0)) {y : ℝ} (hy : 0 < y) :
    rp du y = B.coeff 0 - u y := by
  have hct : HasCTtop (fun z => -u z) (-B.coeff 0) := by
    have h1 := hu.hasCTtop.const_mul (-1)
    have e1 : (fun y => -1 * u y) = (fun z => -u z) := funext (fun z => by ring)
    have e2 : -1 * B.coeff 0 = -B.coeff 0 := by ring
    rw [e1, e2] at h1
    exact h1
  rw [rp_eq_of_hasDerivAt (Φ := fun z => -u z) hdc (fun z hz => (hd z hz).fun_neg) hct hy]
  beta_reduce
  ring

theorem rp_ibp {u du h : ℝ → ℝ} {A B : Polynomial ℝ} (hu : IsPP u A B)
    (hd : ∀ y, 0 < y → HasDerivAt u (du y) y) (hdc : ContinuousOn du (Ioi 0)) (hh : IsLetter h)
    {y : ℝ} (hy : 0 < y) :
    rp (fun z => du z * rp h z) y = rp (fun z => u z * h z) y - u y * rp h y := by
  obtain ⟨Ah, Bh, hhp, hA0, hA1⟩ := hh
  have hrh := hhp.isPP_rp hA0 hA1
  have huh := hu.mul hhp
  have hurh := hu.mul hrh
  have hFc : ContinuousOn (fun z => du z * rp h z) (Ioi 0) := hdc.mul hrh.continuousOn
  have hΦ : ∀ z, 0 < z → HasDerivAt (fun z => rp (fun w => u w * h w) z - u z * rp h z)
      (-(du z * rp h z)) z := by
    intro z hz
    have h1 := hasDerivAt_rp huh.continuousOn hz
    have h2 := (hd z hz).fun_mul (hasDerivAt_rp hhp.continuousOn hz)
    convert h1.fun_sub h2 using 1
    ring
  have hct2 := hurh.hasCTtop
  have hc2 : (B * -intB Bh).coeff 0 = 0 := by
    rw [Polynomial.mul_coeff_zero, Polynomial.coeff_neg, intB_coeff_zero, neg_zero, mul_zero]
  rw [hc2] at hct2
  have hct := huh.hasCTtop_rp.sub hct2
  rw [sub_self] at hct
  rw [rp_eq_of_hasDerivAt hFc hΦ hct hy]
  beta_reduce
  ring

/-! ### Regularised words with a derivative letter -/

theorem RI3_ibp_right {f g u du : ℝ → ℝ} {A B : Polynomial ℝ} (hf : IsLetter f) (hg : IsLetter g)
    (hu : IsPP u A B) (hd : ∀ y, 0 < y → HasDerivAt u (du y) y) (hdc : ContinuousOn du (Ioi 0)) :
    RI3 f g du = B.coeff 0 * RI2 f g - RI2 f (fun y => g y * u y) := by
  have hrd : ∀ z, 0 < z → rp du z = B.coeff 0 - u z := fun z hz => rp_deriv hu hd hdc hz
  have hgu : IsLetter (fun y => g y * u y) := hg.mul ⟨A, B, hu⟩
  have hin : ∀ z, 0 < z → rp (fun w => g w * rp du w) z = B.coeff 0 * rp g z + -1 * rp (fun w => g w * u w) z := by
    intro z hz
    have e1 : rp (fun w => g w * rp du w) z = rp (fun w => B.coeff 0 * g w + -1 * (g w * u w)) z :=
      rp_congr (fun w hw => by beta_reduce; rw [hrd w hw]; ring) hz
    rw [e1, HasPP.rp_add (hg.const_mul (B.coeff 0)).hasPP (hgu.const_mul (-1)).hasPP hz,
      HasPP.rp_const_mul hg.hasPP (B.coeff 0) hz, HasPP.rp_const_mul hgu.hasPP (-1) hz]
  have hfg := hf.mul hg.hasPP_rp
  have hfgu := hf.mul hgu.hasPP_rp
  have hout : ∀ y, 0 < y → rp (fun y => f y * rp (fun z => g z * rp du z) y) y
      = B.coeff 0 * rp (fun y => f y * rp g y) y + -1 * rp (fun y => f y * rp (fun z => g z * u z) y) y := by
    intro y hy
    have e2 : rp (fun y => f y * rp (fun z => g z * rp du z) y) y
        = rp (fun y => B.coeff 0 * (f y * rp g y) + -1 * (f y * rp (fun z => g z * u z) y)) y :=
      rp_congr (fun t ht => by beta_reduce; rw [hin t ht]; ring) hy
    rw [e2, HasPP.rp_add (hfg.const_mul (B.coeff 0)).hasPP (hfgu.const_mul (-1)).hasPP hy,
      HasPP.rp_const_mul hfg.hasPP (B.coeff 0) hy, HasPP.rp_const_mul hfgu.hasPP (-1) hy]
  obtain ⟨c1, hc1⟩ := hfg.hasPP_rp.hasCTzero
  obtain ⟨c2, hc2⟩ := hfgu.hasPP_rp.hasCTzero
  unfold RI3 RI2
  beta_reduce
  rw [CTzero_congr hout, CTzero_add' ⟨_, hc1.const_mul (B.coeff 0)⟩ ⟨_, hc2.const_mul (-1)⟩,
    CTzero_const_mul' ⟨_, hc1⟩, CTzero_const_mul' ⟨_, hc2⟩]
  ring

theorem RI3_ibp_mid {f h u du : ℝ → ℝ} {A B : Polynomial ℝ} (hf : IsLetter f) (hh : IsLetter h)
    (hu : IsPP u A B) (hd : ∀ y, 0 < y → HasDerivAt u (du y) y) (hdc : ContinuousOn du (Ioi 0)) :
    RI3 f du h = RI2 f (fun y => u y * h y) - RI2 (fun y => f y * u y) h := by
  have huh : IsLetter (fun y => u y * h y) := (hh.mul ⟨A, B, hu⟩).congr (fun y _ => mul_comm _ _)
  have hfu : IsLetter (fun y => f y * u y) := hf.mul ⟨A, B, hu⟩
  have hP := hf.mul huh.hasPP_rp
  have hQ := hfu.mul hh.hasPP_rp
  have hout : ∀ y, 0 < y → rp (fun y => f y * rp (fun z => du z * rp h z) y) y
      = rp (fun y => f y * rp (fun z => u z * h z) y) y + -1 * rp (fun y => f y * u y * rp h y) y := by
    intro y hy
    have e2 : rp (fun y => f y * rp (fun z => du z * rp h z) y) y
        = rp (fun y => f y * rp (fun z => u z * h z) y + -1 * (f y * u y * rp h y)) y :=
      rp_congr (fun t ht => by beta_reduce; rw [rp_ibp hu hd hdc hh ht]; ring) hy
    rw [e2, HasPP.rp_add hP.hasPP (hQ.const_mul (-1)).hasPP hy, HasPP.rp_const_mul hQ.hasPP (-1) hy]
  obtain ⟨c1, hc1⟩ := hP.hasPP_rp.hasCTzero
  obtain ⟨c2, hc2⟩ := hQ.hasPP_rp.hasCTzero
  unfold RI3 RI2
  beta_reduce
  rw [CTzero_congr hout, CTzero_add' ⟨_, hc1⟩ ⟨_, hc2.const_mul (-1)⟩, CTzero_const_mul' ⟨_, hc2⟩]
  ring

theorem RI3_ibp_left {g h u du : ℝ → ℝ} {A B : Polynomial ℝ} (hg : IsLetter g) (hh : IsLetter h)
    (hu : IsPP u A B) (hd : ∀ y, 0 < y → HasDerivAt u (du y) y) (hdc : ContinuousOn du (Ioi 0)) :
    RI3 du g h = RI2 (fun y => u y * g y) h - A.coeff 0 * RI2 g h := by
  have hK : IsLetter (fun z => g z * rp h z) := hg.mul hh.hasPP_rp
  have huK : IsLetter (fun y => u y * (g y * rp h y)) :=
    (hK.mul ⟨A, B, hu⟩).congr (fun y _ => mul_comm _ _)
  obtain ⟨AK, BK, hKp, hK0, hK1⟩ := hK
  have hrK := hKp.isPP_rp hK0 hK1
  have hprod := hu.mul hrK
  have hout : ∀ y, 0 < y → rp (fun y => du y * rp (fun z => g z * rp h z) y) y
      = rp (fun y => u y * (g y * rp h y)) y + -1 * (u y * rp (fun z => g z * rp h z) y) := by
    intro y hy
    rw [rp_ibp hu hd hdc ⟨AK, BK, hKp, hK0, hK1⟩ hy]
    ring
  obtain ⟨c1, hc1⟩ := huK.hasPP_rp.hasCTzero
  have hc2 := hprod.hasCTzero
  have e1 : CTzero (rp (fun y => u y * (g y * rp h y))) = CTzero (rp (fun y => u y * g y * rp h y)) :=
    CTzero_congr (fun y hy => rp_congr (fun t _ => by beta_reduce; ring) hy)
  have e2 : CTzero (fun y => u y * rp (fun z => g z * rp h z) y) = A.coeff 0 * CTzero (rp (fun z => g z * rp h z)) := by
    rw [CTzero_eq hc2, CTzero_eq hrK.hasCTzero, Polynomial.mul_coeff_zero]
  unfold RI3 RI2
  beta_reduce
  rw [CTzero_congr hout, CTzero_add' ⟨_, hc1⟩ ⟨_, hc2.const_mul (-1)⟩,
    CTzero_const_mul' ⟨_, hc2⟩, e1, e2]
  ring

theorem RI2_ibp_right {f u du : ℝ → ℝ} {A B : Polynomial ℝ} (hf : IsLetter f) (hu : IsPP u A B)
    (hd : ∀ y, 0 < y → HasDerivAt u (du y) y) (hdc : ContinuousOn du (Ioi 0)) :
    RI2 f du = B.coeff 0 * RI1 f - RI1 (fun y => f y * u y) := by
  have hrd : ∀ z, 0 < z → rp du z = B.coeff 0 - u z := fun z hz => rp_deriv hu hd hdc hz
  have hfu : IsLetter (fun y => f y * u y) := hf.mul ⟨A, B, hu⟩
  have hout : ∀ y, 0 < y → rp (fun y => f y * rp du y) y = B.coeff 0 * rp f y + -1 * rp (fun y => f y * u y) y := by
    intro y hy
    have e2 : rp (fun y => f y * rp du y) y = rp (fun y => B.coeff 0 * f y + -1 * (f y * u y)) y :=
      rp_congr (fun t ht => by beta_reduce; rw [hrd t ht]; ring) hy
    rw [e2, HasPP.rp_add (hf.const_mul (B.coeff 0)).hasPP (hfu.const_mul (-1)).hasPP hy,
      HasPP.rp_const_mul hf.hasPP (B.coeff 0) hy, HasPP.rp_const_mul hfu.hasPP (-1) hy]
  obtain ⟨c1, hc1⟩ := hf.hasPP_rp.hasCTzero
  obtain ⟨c2, hc2⟩ := hfu.hasPP_rp.hasCTzero
  unfold RI2 RI1
  beta_reduce
  rw [CTzero_congr hout, CTzero_add' ⟨_, hc1.const_mul (B.coeff 0)⟩ ⟨_, hc2.const_mul (-1)⟩,
    CTzero_const_mul' ⟨_, hc1⟩, CTzero_const_mul' ⟨_, hc2⟩]
  ring

theorem RI2_ibp_left {g u du : ℝ → ℝ} {A B : Polynomial ℝ} (hg : IsLetter g) (hu : IsPP u A B)
    (hd : ∀ y, 0 < y → HasDerivAt u (du y) y) (hdc : ContinuousOn du (Ioi 0)) :
    RI2 du g = RI1 (fun y => u y * g y) - A.coeff 0 * RI1 g := by
  have hug : IsLetter (fun y => u y * g y) := (hg.mul ⟨A, B, hu⟩).congr (fun y _ => mul_comm _ _)
  obtain ⟨Ag, Bg, hgp, hg0, hg1⟩ := hg
  have hrg := hgp.isPP_rp hg0 hg1
  have hprod := hu.mul hrg
  have hout : ∀ y, 0 < y → rp (fun y => du y * rp g y) y = rp (fun y => u y * g y) y + -1 * (u y * rp g y) := by
    intro y hy
    rw [rp_ibp hu hd hdc ⟨Ag, Bg, hgp, hg0, hg1⟩ hy]
    ring
  obtain ⟨c1, hc1⟩ := hug.hasPP_rp.hasCTzero
  have hc2 := hprod.hasCTzero
  have e2 : CTzero (fun y => u y * rp g y) = A.coeff 0 * CTzero (rp g) := by
    rw [CTzero_eq hc2, CTzero_eq hrg.hasCTzero, Polynomial.mul_coeff_zero]
  unfold RI2 RI1
  beta_reduce
  rw [CTzero_congr hout, CTzero_add' ⟨_, hc1⟩ ⟨_, hc2.const_mul (-1)⟩, CTzero_const_mul' ⟨_, hc2⟩, e2]
  ring

end Tower.C6
