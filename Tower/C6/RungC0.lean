import Mathlib
import Tower.C6.MellinG
import Tower.C6.CuspBounds
import Tower.C6.LimQQ

/-!
# `RungC0`: `C₀* = 4ζ(3)/π³`

The Mellin transform of `ĝ` (`mellin_ghC_eq`, valid for `Re s > 5`) is continued to `s = 3`.

* Near the origin, the Fricke form `g₄E(y) = 1/(9y⁴) + ĝ(i/(6y))/(6y)⁴` gives `ĝ(iu) = u⁻⁴ g₄(i/(6u)) - 144`, so `ĝ` is
  bounded on `(0, 1/6]` (`ghatE_small`); with the exponential decay at infinity, `mellin ĝ` is complex-differentiable on
  `Re s > 0` (`differentiableAt_mellin_ghC`).
* The right side `Rg(s) = Γ(s)(2π)^{-s}(288 - 4608·2^{-s} - 2592·3^{-s} + 41472·6^{-s}) ζ(s) ζ(s - 3)` is differentiable
  on the convex open region `Om = {Re s > 1, Im s - Re s > -4}`, which contains `3` and `6 + 3i` and avoids the poles
  `s = 1` and `s = 4` (`differentiableAt_Rg`).
* The identity theorem gives `mellin ĝ = Rg` on `Om` (`mellin_ghC_eqOn`), and at `s = 3`
  (`Γ(3) = 2`, `ζ(0) = -1/2`, bracket `-192`): `∫₀^∞ u² ĝ(iu) du = 24ζ(3)/π³`.

**`rungC0 : RungC0`**, hence `limQQ : LimQQ` and **`c6_of_R2_QQa_Gram`**: the target follows from `RungR2`, `RungQQa` and
`RungGram`.
-/

namespace Tower.C6

open Real MeasureTheory Filter Asymptotics Topology
open Tower.RV6 (g4 g4E ghatE g4E_fricke g4_eq_g4E abs_g4_le S3c)

/-! ## `ĝ` near the origin -/

theorem S3c_nonneg : 0 ≤ S3c := by
  unfold S3c
  exact tsum_nonneg (fun n => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)

/-- The bound for `ĝ` on `(0, 1/6]`. -/
noncomputable def KG0 : ℝ :=
  144 + 640 * S3c * Real.exp (2 * π) * (6 ^ 4 * (((Nat.factorial 4 : ℕ) : ℝ) / (2 * π) ^ 4))

/-- `ĝ(iu) = u⁻⁴ g₄(i/(6u)) - 144` is bounded on `(0, 1/6]`. -/
theorem ghatE_small {u : ℝ} (hu : 0 < u) (hu6 : u ≤ 1 / 6) : |ghatE u| ≤ KG0 := by
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = 1 / (6 * u) := ⟨_, rfl⟩
  have hy0 : 0 < y := by
    rw [hy]
    positivity
  have hy1 : 1 ≤ y := by
    rw [hy, le_div_iff₀ (by positivity : (0 : ℝ) < 6 * u)]
    linarith
  have e : 1 / (6 * y) = u := by
    rw [hy, mul_one_div, one_div_div]
    ring
  have hfr := g4E_fricke hy0
  rw [e] at hfr
  have hw : (6 * y) ^ 4 * ((6 * y) ^ 4)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  have h9 : (9 * y ^ 4) * (9 * y ^ 4)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  have key : ghatE u = (6 * y) ^ 4 * g4 y - 144 := by
    rw [g4_eq_g4E hy0]
    linear_combination (-(6 * y) ^ 4) * hfr + (-ghatE u) * hw + (-144) * h9
  have hg := abs_g4_le hy1
  have hS : 0 ≤ S3c := S3c_nonneg
  have hpe := pow_exp_le 4 (by positivity : (0 : ℝ) < 2 * π) hy0.le
  have hexp : Real.exp (-(2 * π * 1 * (y - 1))) = Real.exp (2 * π) * Real.exp (-(2 * π * y)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [key]
  calc |(6 * y) ^ 4 * g4 y - 144|
      ≤ |(6 * y) ^ 4 * g4 y| + |(144 : ℝ)| := abs_sub _ _
    _ = (6 * y) ^ 4 * |g4 y| + 144 := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (6 * y) ^ 4),
          abs_of_pos (by norm_num : (0 : ℝ) < 144)]
    _ ≤ (6 * y) ^ 4 * (640 * S3c * Real.exp (-(2 * π * 1 * (y - 1)))) + 144 := by gcongr
    _ = 640 * S3c * Real.exp (2 * π) * (6 ^ 4 * (y ^ 4 * Real.exp (-(2 * π * y)))) + 144 := by
        rw [hexp]
        ring
    _ ≤ 640 * S3c * Real.exp (2 * π) * (6 ^ 4 * (((Nat.factorial 4 : ℕ) : ℝ) / (2 * π) ^ 4)) + 144 := by
        gcongr
    _ = KG0 := by
        unfold KG0
        ring

/-! ## `mellin ĝ` is holomorphic on `Re s > 0` -/

theorem ghC_isBigO_top : ghC =O[atTop] fun t : ℝ => Real.exp (-(2 * π) * t) := by
  refine IsBigO.of_bound (48960 * Sg 1 * Real.exp (2 * π)) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have h := ghatE_tail (u0 := 1) one_pos ht
  have hexp : Real.exp (-(2 * π * 1 * (t - 1))) = Real.exp (2 * π) * Real.exp (-(2 * π) * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp] at h
  unfold ghC
  rw [Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact h.trans_eq (by ring)

theorem ghC_isBigO_bot : ghC =O[𝓝[>] (0 : ℝ)] fun t : ℝ => t ^ (-(0 : ℝ)) := by
  refine IsBigO.of_bound KG0 ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 6)] with t ht
  unfold ghC
  rw [Complex.norm_real, Real.norm_eq_abs, neg_zero, Real.rpow_zero, norm_one, mul_one]
  exact ghatE_small ht.1 ht.2.le

theorem continuousOn_ghC : ContinuousOn ghC (Set.Ioi 0) := fun _ ht =>
  (Complex.continuous_ofReal.continuousAt.comp (continuousAt_ghatE ht)).continuousWithinAt

theorem locallyIntegrableOn_ghC : LocallyIntegrableOn ghC (Set.Ioi 0) :=
  continuousOn_ghC.locallyIntegrableOn measurableSet_Ioi

theorem differentiableAt_mellin_ghC {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ (mellin ghC) s :=
  mellin_differentiableAt_of_isBigO_rpow_exp (a := 2 * π) (b := 0) (by positivity)
    locallyIntegrableOn_ghC ghC_isBigO_top ghC_isBigO_bot hs

/-! ## The right side -/

/-- `Γ(s)(2π)^{-s}(288 - 4608·2^{-s} - 2592·3^{-s} + 41472·6^{-s}) ζ(s) ζ(s - 3)`. -/
noncomputable def Rg (s : ℂ) : ℂ :=
  Complex.Gamma s * ((2 * π : ℝ) : ℂ) ^ (-s)
    * ((288 - 4608 * (2 : ℂ) ^ (-s) - 2592 * (3 : ℂ) ^ (-s) + 41472 * (6 : ℂ) ^ (-s))
      * (riemannZeta s * riemannZeta (s - 3)))

theorem differentiableAt_cpow_neg {c : ℂ} (hc : c ≠ 0) (s : ℂ) :
    DifferentiableAt ℂ (fun s : ℂ => c ^ (-s)) s :=
  differentiableAt_id.fun_neg.const_cpow (Or.inl hc)

theorem differentiableAt_Rg {s : ℂ} (hs : 1 < s.re) (h4 : s ≠ 4) : DifferentiableAt ℂ Rg s := by
  have hΓ : DifferentiableAt ℂ Complex.Gamma s := by
    refine Complex.differentiableAt_Gamma s (fun m hm => ?_)
    have h := congrArg Complex.re hm
    rw [Complex.neg_re, Complex.natCast_re] at h
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have h2π : ((2 * π : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hP : DifferentiableAt ℂ (fun s : ℂ => ((2 * π : ℝ) : ℂ) ^ (-s)) s := differentiableAt_cpow_neg h2π s
  have hB : DifferentiableAt ℂ (fun s : ℂ => 288 - 4608 * (2 : ℂ) ^ (-s) - 2592 * (3 : ℂ) ^ (-s)
      + 41472 * (6 : ℂ) ^ (-s)) s := by
    have a2 := differentiableAt_cpow_neg (c := (2 : ℂ)) two_ne_zero s
    have a3 := differentiableAt_cpow_neg (c := (3 : ℂ)) three_ne_zero s
    have a6 := differentiableAt_cpow_neg (c := (6 : ℂ)) (by norm_num) s
    exact (((differentiableAt_const (288 : ℂ)).fun_sub (a2.const_mul (4608 : ℂ))).fun_sub
      (a3.const_mul (2592 : ℂ))).fun_add (a6.const_mul (41472 : ℂ))
  have hz1 : DifferentiableAt ℂ riemannZeta s := by
    refine differentiableAt_riemannZeta (fun h => ?_)
    rw [h, Complex.one_re] at hs
    exact lt_irrefl _ hs
  have hz2 : DifferentiableAt ℂ (fun s : ℂ => riemannZeta (s - 3)) s := by
    have h' : s - 3 ≠ 1 := fun h => h4 (by linear_combination h)
    exact (differentiableAt_riemannZeta h').comp s (differentiableAt_id.sub_const 3)
  exact (hΓ.fun_mul hP).fun_mul (hB.fun_mul (hz1.fun_mul hz2))

/-! ## The identity theorem on `Om` -/

/-- `Re s > 1` and `Im s - Re s > -4`: convex, open, contains `3` and `6 + 3i`, avoids `1` and `4`. -/
def Om : Set ℂ := {s : ℂ | 1 < s.re} ∩ {s : ℂ | -4 < s.im - s.re}

theorem isOpen_Om : IsOpen Om :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_const (Complex.continuous_im.sub Complex.continuous_re))

theorem convex_Om : Convex ℝ Om :=
  (convex_halfSpace_re_gt 1).inter (convex_halfSpace_gt (f := fun s : ℂ => s.im - s.re)
    ⟨fun x y => by simp only [Complex.add_im, Complex.add_re]; ring,
     fun c x => by simp only [Complex.smul_im, Complex.smul_re, smul_eq_mul]; ring⟩ (-4))

theorem three_mem_Om : (3 : ℂ) ∈ Om := by
  show 1 < (3 : ℂ).re ∧ -4 < (3 : ℂ).im - (3 : ℂ).re
  norm_num

theorem z0_mem_Om : (⟨6, 3⟩ : ℂ) ∈ Om := by
  show 1 < (6 : ℝ) ∧ -4 < (3 : ℝ) - 6
  norm_num

/-- **`mellin ĝ = Rg` on `Om`.** -/
theorem mellin_ghC_eqOn : Set.EqOn (mellin ghC) Rg Om := by
  have hF : AnalyticOnNhd ℂ (mellin ghC) Om := by
    refine DifferentiableOn.analyticOnNhd (fun s hs => ?_) isOpen_Om
    have h1 : 1 < s.re := hs.1
    exact (differentiableAt_mellin_ghC (by linarith)).differentiableWithinAt
  have hR : AnalyticOnNhd ℂ Rg Om := by
    refine DifferentiableOn.analyticOnNhd (fun s hs => ?_) isOpen_Om
    refine (differentiableAt_Rg hs.1 (fun h4 => ?_)).differentiableWithinAt
    have h : -4 < s.im - s.re := hs.2
    rw [h4] at h
    norm_num at h
  have hev : mellin ghC =ᶠ[𝓝 (⟨6, 3⟩ : ℂ)] Rg := by
    have hO : IsOpen {s : ℂ | 5 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have h6 : (⟨6, 3⟩ : ℂ) ∈ {s : ℂ | 5 < s.re} := by
      show (5 : ℝ) < 6
      norm_num
    filter_upwards [hO.mem_nhds h6] with s hs
    exact mellin_ghC_eq hs
  exact hF.eqOn_of_preconnected_of_eventuallyEq hR convex_Om.isPreconnected z0_mem_Om hev

/-! ## The value at `s = 3` -/

theorem mellin_ghC_three : mellin ghC 3 = ((∫ u in Set.Ioi (0 : ℝ), hU u : ℝ) : ℂ) := by
  unfold mellin
  rw [← integral_complex_ofReal]
  congr 1
  funext t
  rw [show (3 : ℂ) - 1 = 2 by norm_num, Complex.cpow_two, smul_eq_mul]
  unfold ghC hU
  rw [Complex.ofReal_mul, Complex.ofReal_pow]

theorem Rg_three : Rg 3 = ((24 / π ^ 3 : ℝ) : ℂ) * riemannZeta 3 := by
  have hG : Complex.Gamma 3 = 2 := by
    rw [show (3 : ℂ) = ((2 : ℕ) : ℂ) + 1 by norm_num, Complex.Gamma_nat_eq_factorial]
    simp [Nat.factorial]
  have hz : riemannZeta ((3 : ℂ) - 3) = -1 / 2 := by
    rw [sub_self, riemannZeta_zero]
  unfold Rg
  rw [hG, hz]
  simp only [Complex.cpow_neg, Complex.cpow_ofNat]
  push_cast
  ring

/-- **`RungC0`: `C₀* = 4ζ(3)/π³`.** -/
theorem rungC0 : RungC0 := by
  have h1 := mellin_ghC_eqOn three_mem_Om
  rw [mellin_ghC_three, Rg_three] at h1
  have h2 := congrArg Complex.re h1
  rw [Complex.ofReal_re, Complex.re_ofReal_mul] at h2
  unfold RungC0 C0f C0 zeta3
  rw [h2]
  ring

/-- **Lemma QQ's limit, unconditionally.** -/
theorem limQQ : LimQQ := limQQ_of_C0 rungC0

theorem rungQQb : RungQQb := rungQQb_of_C0 rungC0

/-- **Conjecture 6 from `RungR2`, the Bessel side of Lemma QQ and the Gram rung.** -/
theorem c6_of_R2_QQa_Gram (h2 : RungR2) (ha : RungQQa) (hG : RungGram) :
    Lf7 = 128 * π ^ 2 / 6075 * detM2 :=
  c6_of_R2_QQa_C0_Gram h2 ha rungC0 hG

end Tower.C6
