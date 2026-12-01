import Mathlib
import Tower.RV6.Defs
import Tower.RV6.BesselI
import Tower.RV6.BesselK
import Tower.RV6.BesselW
import Tower.RV6.BesselR
import Tower.RV6.KZero
import Tower.C6.TwBessel

/-!
# The Casoratian route to `RungR2`: Mellin transforms of admissible functions

`twM g s = mellin (fun t => (g t : ℂ)) s` is Mathlib's Mellin transform `∫₀^∞ t^{s-1} g(t) dt` of a real
function, at a complex `s`.  A function is *admissible of order `β`* (`TwAdm β g`) if it is continuous on
`(0, ∞)`, is `O(e^{-t})` at `∞` and is `O(t^{-b})` at `0` for every `b > β`.  For such a function:

* `twM g` converges and is complex differentiable on `Re s > β` (`TwAdm.mellinConvergent`,
  `TwAdm.differentiableAt`: Mathlib's `mellin_differentiableAt_of_isBigO_rpow_exp`);
* it is bounded on closed vertical strips in `Re s > 0` when `β = 0` (`TwAdm.bdd_strip`);
* **integration by parts** (`twM_ibp`): if `g' = g₁/t` on `(0, ∞)` then `twM g₁ s = -s · twM g s` for `Re s > 0`
  (the boundary terms `t^s g(t)` vanish at both ends), and `twM (t² g) s = twM g (s+2)` (`twM_sq_mul`);
* its derivative is the transform of `log · g` (`hasDerivAt_twM`).

Admissibility is proved from pointwise bounds `|g| ≤ C t^k λ(t)^m` on `(0, 1]` and `|g| ≤ C e^{-t}` on
`[1, ∞)` (`TwAdm.of_bounds`), which is how `TwBessel.lean` states them.

**The pole.**  For the truncated logarithm `twLg t = max (a₀ - log t) 0` and `Re s > 0`,

`twM (twLg^{n+1}) s = (n+1)! e^{a₀ s} / s^{n+2}`  (`twM_twLg_pow`).

Proof: Mathlib has the transform `1/s` of the indicator of `(0, 1]`; differentiating `n+1` times in `s`
multiplies the function by `log` each time (`twM_twLgk_zero_pow`, by uniqueness of derivatives), and the
substitution `t ↦ e^{-a₀} t` gives the factor `e^{a₀ s}` (`mellin_comp_mul_left`).
-/

namespace Tower.C6

open Real MeasureTheory Filter Asymptotics Topology
open Tower.RV6 (besselI0 besselI1 besselK0 besselK1 eulerW)

/-! ## Admissible functions -/

/-- `g` is continuous on `(0, ∞)`, `O(e^{-t})` at `∞`, and `O(t^{-b})` at `0` for every `b > β`. -/
structure TwAdm (β : ℝ) (g : ℝ → ℝ) : Prop where
  cont : ContinuousOn g (Set.Ioi 0)
  top : g =O[atTop] fun t : ℝ => Real.exp (-(1 : ℝ) * t)
  bot : ∀ b : ℝ, β < b → g =O[𝓝[>] 0] fun t : ℝ => t ^ (-b)

theorem isBigO_atTop_of_bound {g : ℝ → ℝ} {C : ℝ}
    (h : ∀ t : ℝ, 1 ≤ t → |g t| ≤ C * Real.exp (-t)) :
    g =O[atTop] fun t : ℝ => Real.exp (-(1 : ℝ) * t) := by
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), neg_one_mul]
  exact h t ht

theorem isBigO_nhdsGT_of_bound {g : ℝ → ℝ} {C : ℝ} {k m : ℕ}
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → |g t| ≤ C * (t ^ k * twLam t ^ m)) {b : ℝ} (hb : -(k : ℝ) < b) :
    g =O[𝓝[>] 0] fun t : ℝ => t ^ (-b) := by
  obtain ⟨C', hC', hL⟩ := twLam_pow_le m (δ := b + k) (by linarith)
  refine IsBigO.of_bound (|C| * C') ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  have ht0 : 0 < t := ht.1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
  have h1 := h t ht0 ht.2
  have h2 := hL t ht0 ht.2
  have hk : t ^ k * t ^ (-(b + k)) = t ^ (-b) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add ht0]
    congr 1
    ring
  have h3 : 0 ≤ t ^ k := pow_nonneg ht0.le k
  have h4 : 0 ≤ twLam t ^ m := by
    have h5 := one_le_twLam ht0 ht.2
    exact pow_nonneg (by linarith) m
  calc |g t| ≤ C * (t ^ k * twLam t ^ m) := h1
    _ ≤ |C| * (t ^ k * twLam t ^ m) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (mul_nonneg h3 h4)
    _ ≤ |C| * (t ^ k * (C' * t ^ (-(b + k)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 h3) (abs_nonneg C)
    _ = |C| * C' * t ^ (-b) := by
        rw [← hk]
        ring

/-- Admissibility from pointwise bounds. -/
theorem TwAdm.of_bounds {g : ℝ → ℝ} (hc : ContinuousOn g (Set.Ioi 0)) {C C' β : ℝ} {k m : ℕ}
    (hk : -(k : ℝ) ≤ β)
    (h0 : ∀ t : ℝ, 0 < t → t ≤ 1 → |g t| ≤ C * (t ^ k * twLam t ^ m))
    (h1 : ∀ t : ℝ, 1 ≤ t → |g t| ≤ C' * Real.exp (-t)) : TwAdm β g :=
  ⟨hc, isBigO_atTop_of_bound h1, fun _ hb => isBigO_nhdsGT_of_bound h0 (lt_of_le_of_lt hk hb)⟩

theorem TwAdm.add {β : ℝ} {f g : ℝ → ℝ} (hf : TwAdm β f) (hg : TwAdm β g) :
    TwAdm β (fun t => f t + g t) :=
  ⟨hf.cont.add hg.cont, hf.top.add hg.top, fun b hb => (hf.bot b hb).add (hg.bot b hb)⟩

theorem TwAdm.sub {β : ℝ} {f g : ℝ → ℝ} (hf : TwAdm β f) (hg : TwAdm β g) :
    TwAdm β (fun t => f t - g t) :=
  ⟨hf.cont.sub hg.cont, hf.top.sub hg.top, fun b hb => (hf.bot b hb).sub (hg.bot b hb)⟩

theorem TwAdm.const_mul {β : ℝ} {g : ℝ → ℝ} (c : ℝ) (hg : TwAdm β g) :
    TwAdm β (fun t => c * g t) :=
  ⟨continuousOn_const.mul hg.cont, hg.top.const_mul_left c,
    fun b hb => (hg.bot b hb).const_mul_left c⟩

theorem TwAdm.mono {β β' : ℝ} {g : ℝ → ℝ} (h : β ≤ β') (hg : TwAdm β g) : TwAdm β' g :=
  ⟨hg.cont, hg.top, fun b hb => hg.bot b (lt_of_le_of_lt h hb)⟩

/-! ## The Mellin transform -/

/-- The Mellin transform `∫₀^∞ t^{s-1} g(t) dt` of a real function, at a complex `s`. -/
noncomputable def twM (g : ℝ → ℝ) (s : ℂ) : ℂ := mellin (fun t : ℝ => ((g t : ℝ) : ℂ)) s

theorem TwAdm.locInt {β : ℝ} {g : ℝ → ℝ} (hg : TwAdm β g) :
    LocallyIntegrableOn (fun t : ℝ => ((g t : ℝ) : ℂ)) (Set.Ioi 0) :=
  (Complex.continuous_ofReal.comp_continuousOn hg.cont).locallyIntegrableOn measurableSet_Ioi

theorem TwAdm.mellinConvergent {β : ℝ} {g : ℝ → ℝ} (hg : TwAdm β g) {s : ℂ} (hs : β < s.re) :
    MellinConvergent (fun t : ℝ => ((g t : ℝ) : ℂ)) s := by
  obtain ⟨b, hb1, hb2⟩ := exists_between hs
  exact mellinConvergent_of_isBigO_rpow_exp one_pos hg.locInt
    (Complex.isBigO_ofReal_left.mpr hg.top) (Complex.isBigO_ofReal_left.mpr (hg.bot b hb1)) hb2

theorem TwAdm.differentiableAt {β : ℝ} {g : ℝ → ℝ} (hg : TwAdm β g) {s : ℂ} (hs : β < s.re) :
    DifferentiableAt ℂ (twM g) s := by
  obtain ⟨b, hb1, hb2⟩ := exists_between hs
  exact mellin_differentiableAt_of_isBigO_rpow_exp one_pos hg.locInt
    (Complex.isBigO_ofReal_left.mpr hg.top) (Complex.isBigO_ofReal_left.mpr (hg.bot b hb1)) hb2

theorem TwAdm.differentiableOn {β : ℝ} {g : ℝ → ℝ} (hg : TwAdm β g) :
    DifferentiableOn ℂ (twM g) {s : ℂ | β < s.re} :=
  fun _ hs => (hg.differentiableAt hs).differentiableWithinAt

/-- The derivative of the Mellin transform is the transform of `log · g`. -/
theorem hasDerivAt_twM {β : ℝ} {g : ℝ → ℝ} (hg : TwAdm β g) {s : ℂ} (hs : β < s.re) :
    HasDerivAt (twM g) (twM (fun t => Real.log t * g t) s) s := by
  obtain ⟨b, hb1, hb2⟩ := exists_between hs
  have h := (mellin_hasDerivAt_of_isBigO_rpow (a := s.re + 1) hg.locInt
    ((Complex.isBigO_ofReal_left.mpr hg.top).trans
      (isLittleO_exp_neg_mul_rpow_atTop one_pos _).isBigO) (lt_add_one _)
    (Complex.isBigO_ofReal_left.mpr (hg.bot b hb1)) hb2).2
  have e : (fun t : ℝ => ((Real.log t * g t : ℝ) : ℂ))
      = fun t : ℝ => Real.log t • ((g t : ℝ) : ℂ) := by
    funext t
    rw [Complex.real_smul, Complex.ofReal_mul]
  show HasDerivAt (mellin fun t : ℝ => ((g t : ℝ) : ℂ))
    (mellin (fun t : ℝ => ((Real.log t * g t : ℝ) : ℂ)) s) s
  rw [e]
  exact h

theorem twM_add {β : ℝ} {f g : ℝ → ℝ} (hf : TwAdm β f) (hg : TwAdm β g) {s : ℂ} (hs : β < s.re) :
    twM (fun t => f t + g t) s = twM f s + twM g s := by
  have e : (fun t : ℝ => ((f t + g t : ℝ) : ℂ)) = fun t : ℝ => (f t : ℂ) + (g t : ℂ) := by
    funext t
    exact Complex.ofReal_add _ _
  show mellin (fun t : ℝ => ((f t + g t : ℝ) : ℂ)) s = _
  rw [e]
  exact (hasMellin_add (hf.mellinConvergent hs) (hg.mellinConvergent hs)).2

theorem twM_sub {β : ℝ} {f g : ℝ → ℝ} (hf : TwAdm β f) (hg : TwAdm β g) {s : ℂ} (hs : β < s.re) :
    twM (fun t => f t - g t) s = twM f s - twM g s := by
  have e : (fun t : ℝ => ((f t - g t : ℝ) : ℂ)) = fun t : ℝ => (f t : ℂ) - (g t : ℂ) := by
    funext t
    exact Complex.ofReal_sub _ _
  show mellin (fun t : ℝ => ((f t - g t : ℝ) : ℂ)) s = _
  rw [e]
  exact (hasMellin_sub (hf.mellinConvergent hs) (hg.mellinConvergent hs)).2

theorem twM_const_mul (c : ℝ) (g : ℝ → ℝ) (s : ℂ) :
    twM (fun t => c * g t) s = (c : ℂ) * twM g s := by
  have e : (fun t : ℝ => ((c * g t : ℝ) : ℂ)) = fun t : ℝ => (c : ℂ) • ((g t : ℝ) : ℂ) := by
    funext t
    rw [smul_eq_mul]
    exact Complex.ofReal_mul _ _
  show mellin (fun t : ℝ => ((c * g t : ℝ) : ℂ)) s = (c : ℂ) * mellin (fun t : ℝ => ((g t : ℝ) : ℂ)) s
  rw [e, mellin_const_smul, smul_eq_mul]

/-- `∫ t^{s-1} · t² g(t) dt = ∫ t^{(s+2)-1} g(t) dt`. -/
theorem twM_sq_mul (g : ℝ → ℝ) (s : ℂ) : twM (fun t => t ^ 2 * g t) s = twM g (s + 2) := by
  have e : (fun t : ℝ => ((t ^ 2 * g t : ℝ) : ℂ))
      = fun t : ℝ => (t : ℂ) ^ (2 : ℂ) • ((g t : ℝ) : ℂ) := by
    funext t
    rw [smul_eq_mul, Complex.cpow_two, Complex.ofReal_mul, Complex.ofReal_pow]
  show mellin (fun t : ℝ => ((t ^ 2 * g t : ℝ) : ℂ)) s = mellin (fun t : ℝ => ((g t : ℝ) : ℂ)) (s + 2)
  rw [e, mellin_cpow_smul]

/-- Two functions that agree on `(0, ∞)` have the same Mellin transform. -/
theorem twM_congr {f g : ℝ → ℝ} (h : ∀ t : ℝ, 0 < t → f t = g t) (s : ℂ) : twM f s = twM g s := by
  unfold twM mellin
  refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
  show (t : ℂ) ^ (s - 1) • ((f t : ℝ) : ℂ) = (t : ℂ) ^ (s - 1) • ((g t : ℝ) : ℂ)
  rw [h t ht]

/-- The ladder combination `c₁ f + c₂ t² g`: its transform converges and is
`c₁ · twM f s + c₂ · twM g (s+2)`. -/
theorem twM_lad {f g : ℝ → ℝ} (hf : TwAdm 0 f) (hg : TwAdm 0 g) (c1 c2 : ℝ) {s : ℂ}
    (hs : 0 < s.re) :
    MellinConvergent (fun t : ℝ => ((c1 * f t + c2 * t ^ 2 * g t : ℝ) : ℂ)) s ∧
      twM (fun t => c1 * f t + c2 * t ^ 2 * g t) s = c1 * twM f s + c2 * twM g (s + 2) := by
  have hs2 : (0 : ℝ) < (s + 2).re := by
    have e2 : (s + 2).re = s.re + 2 := by simp
    rw [e2]
    linarith
  have h1 : MellinConvergent (fun t : ℝ => (c1 : ℂ) • ((f t : ℝ) : ℂ)) s :=
    (hf.mellinConvergent hs).const_smul (c1 : ℂ)
  have h2 : MellinConvergent (fun t : ℝ => (c2 : ℂ) • ((t : ℂ) ^ (2 : ℂ) • ((g t : ℝ) : ℂ))) s :=
    (MellinConvergent.cpow_smul.mpr (hg.mellinConvergent hs2)).const_smul (c2 : ℂ)
  have h := hasMellin_add h1 h2
  have e : (fun t : ℝ => ((c1 * f t + c2 * t ^ 2 * g t : ℝ) : ℂ))
      = fun t : ℝ => (c1 : ℂ) • ((f t : ℝ) : ℂ)
          + (c2 : ℂ) • ((t : ℂ) ^ (2 : ℂ) • ((g t : ℝ) : ℂ)) := by
    funext t
    rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, Complex.cpow_two]
    push_cast
    ring
  have v1 : mellin (fun t : ℝ => (c1 : ℂ) • ((f t : ℝ) : ℂ)) s = c1 * twM f s := by
    rw [mellin_const_smul, smul_eq_mul]
    rfl
  have v2 : mellin (fun t : ℝ => (c2 : ℂ) • ((t : ℂ) ^ (2 : ℂ) • ((g t : ℝ) : ℂ))) s
      = c2 * twM g (s + 2) := by
    rw [mellin_const_smul, mellin_cpow_smul, smul_eq_mul]
    rfl
  constructor
  · rw [e]
    exact h.1
  · show mellin (fun t : ℝ => ((c1 * f t + c2 * t ^ 2 * g t : ℝ) : ℂ)) s = _
    rw [e, h.2, v1, v2]

/-- `twM g (k+1) = ∫₀^∞ g(t) t^k dt`. -/
theorem twM_nat (g : ℝ → ℝ) (k : ℕ) :
    twM g ((k : ℂ) + 1) = ((∫ t in Set.Ioi (0 : ℝ), g t * t ^ k : ℝ) : ℂ) := by
  unfold twM mellin
  rw [← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
  show (t : ℂ) ^ ((k : ℂ) + 1 - 1) • ((g t : ℝ) : ℂ) = ((g t * t ^ k : ℝ) : ℂ)
  rw [add_sub_cancel_right, Complex.cpow_natCast, smul_eq_mul]
  push_cast
  ring

/-- `twM g 0 = ∫₀^∞ g(t) dt/t`. -/
theorem twM_zero (g : ℝ → ℝ) :
    twM g 0 = ((∫ t in Set.Ioi (0 : ℝ), g t / t : ℝ) : ℂ) := by
  unfold twM mellin
  rw [← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
  show (t : ℂ) ^ ((0 : ℂ) - 1) • ((g t : ℝ) : ℂ) = ((g t / t : ℝ) : ℂ)
  rw [zero_sub, Complex.cpow_neg_one, smul_eq_mul]
  push_cast
  rw [div_eq_mul_inv]
  ring

/-! ## Bounds on vertical strips -/

theorem norm_mellin_integrand {g : ℝ → ℝ} {t : ℝ} (ht : 0 < t) (s : ℂ) :
    ‖(t : ℂ) ^ (s - 1) • ((g t : ℝ) : ℂ)‖ = t ^ (s.re - 1) * |g t| := by
  rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_real, Real.norm_eq_abs,
    Complex.sub_re, Complex.one_re]

/-- The Mellin transform of an admissible function is bounded on `σ₁ ≤ Re s ≤ σ₂`, `σ₁ > 0`. -/
theorem TwAdm.bdd_strip {g : ℝ → ℝ} (hg : TwAdm 0 g) (σ₁ σ₂ : ℝ) (h1 : 0 < σ₁) :
    ∃ C : ℝ, ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ → ‖twM g s‖ ≤ C := by
  by_cases h12 : σ₁ ≤ σ₂
  · have c1 : MellinConvergent (fun t : ℝ => ((g t : ℝ) : ℂ)) (σ₁ : ℂ) :=
      hg.mellinConvergent (by rw [Complex.ofReal_re]; exact h1)
    have c2 : MellinConvergent (fun t : ℝ => ((g t : ℝ) : ℂ)) (σ₂ : ℂ) :=
      hg.mellinConvergent (by rw [Complex.ofReal_re]; linarith)
    refine ⟨(∫ t in Set.Ioi (0 : ℝ), ‖(t : ℂ) ^ ((σ₁ : ℂ) - 1) • ((g t : ℝ) : ℂ)‖)
      + ∫ t in Set.Ioi (0 : ℝ), ‖(t : ℂ) ^ ((σ₂ : ℂ) - 1) • ((g t : ℝ) : ℂ)‖, fun s hs1 hs2 => ?_⟩
    have cs : MellinConvergent (fun t : ℝ => ((g t : ℝ) : ℂ)) s :=
      hg.mellinConvergent (lt_of_lt_of_le h1 hs1)
    have hle : ∫ t in Set.Ioi (0 : ℝ), ‖(t : ℂ) ^ (s - 1) • ((g t : ℝ) : ℂ)‖
        ≤ ∫ t in Set.Ioi (0 : ℝ), (‖(t : ℂ) ^ ((σ₁ : ℂ) - 1) • ((g t : ℝ) : ℂ)‖
            + ‖(t : ℂ) ^ ((σ₂ : ℂ) - 1) • ((g t : ℝ) : ℂ)‖) := by
      refine setIntegral_mono_on cs.norm (c1.norm.add c2.norm) measurableSet_Ioi (fun t ht => ?_)
      have ht0 : 0 < t := ht
      rw [norm_mellin_integrand ht0, norm_mellin_integrand ht0, norm_mellin_integrand ht0,
        Complex.ofReal_re, Complex.ofReal_re, ← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have p1 : 0 ≤ t ^ (σ₁ - 1) := Real.rpow_nonneg ht0.le _
      have p2 : 0 ≤ t ^ (σ₂ - 1) := Real.rpow_nonneg ht0.le _
      rcases le_total t 1 with ht1 | ht1
      · have h := Real.rpow_le_rpow_of_exponent_ge ht0 ht1
          (show σ₁ - 1 ≤ s.re - 1 by linarith)
        linarith
      · have h := Real.rpow_le_rpow_of_exponent_le ht1 (show s.re - 1 ≤ σ₂ - 1 by linarith)
        linarith
    calc ‖twM g s‖ ≤ ∫ t in Set.Ioi (0 : ℝ), ‖(t : ℂ) ^ (s - 1) • ((g t : ℝ) : ℂ)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t in Set.Ioi (0 : ℝ), (‖(t : ℂ) ^ ((σ₁ : ℂ) - 1) • ((g t : ℝ) : ℂ)‖
            + ‖(t : ℂ) ^ ((σ₂ : ℂ) - 1) • ((g t : ℝ) : ℂ)‖) := hle
      _ = _ := integral_add c1.norm c2.norm
  · exact ⟨0, fun s hs1 hs2 => absurd (hs1.trans hs2) h12⟩

/-! ## Integration by parts -/

theorem TwAdm.tendsto_atTop {β : ℝ} {g : ℝ → ℝ} (hg : TwAdm β g) (s : ℂ) :
    Tendsto (fun t : ℝ => (t : ℂ) ^ s * ((g t : ℝ) : ℂ)) atTop (𝓝 0) := by
  obtain ⟨c, hc⟩ := hg.top.bound
  refine squeeze_zero_norm' (a := fun t : ℝ => c * (t ^ s.re * Real.exp (-(1 : ℝ) * t))) ?_ ?_
  · filter_upwards [hc, eventually_gt_atTop (0 : ℝ)] with t ht ht0
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_real]
    rw [Real.norm_eq_abs (Real.exp _), abs_of_pos (Real.exp_pos _)] at ht
    calc t ^ s.re * ‖g t‖ ≤ t ^ s.re * (c * Real.exp (-(1 : ℝ) * t)) :=
          mul_le_mul_of_nonneg_left ht (Real.rpow_nonneg ht0.le _)
      _ = c * (t ^ s.re * Real.exp (-(1 : ℝ) * t)) := by ring
  · have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s.re 1 one_pos).const_mul c
    rwa [mul_zero] at h

theorem TwAdm.tendsto_zero {g : ℝ → ℝ} (hg : TwAdm 0 g) {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun t : ℝ => (t : ℂ) ^ s * ((g t : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
  have hb : (0 : ℝ) < s.re / 2 := by positivity
  obtain ⟨c, hc⟩ := (hg.bot (s.re / 2) hb).bound
  refine squeeze_zero_norm' (a := fun t : ℝ => c * t ^ (s.re / 2)) ?_ ?_
  · filter_upwards [hc, eventually_mem_nhdsWithin] with t ht ht0
    have ht0' : 0 < t := ht0
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0', Complex.norm_real]
    rw [Real.norm_eq_abs (t ^ (-(s.re / 2))), abs_of_pos (Real.rpow_pos_of_pos ht0' _)] at ht
    have e : t ^ s.re * t ^ (-(s.re / 2)) = t ^ (s.re / 2) := by
      rw [← Real.rpow_add ht0']
      congr 1
      ring
    calc t ^ s.re * ‖g t‖ ≤ t ^ s.re * (c * t ^ (-(s.re / 2))) :=
          mul_le_mul_of_nonneg_left ht (Real.rpow_nonneg ht0'.le _)
      _ = c * (t ^ s.re * t ^ (-(s.re / 2))) := by ring
      _ = c * t ^ (s.re / 2) := by rw [e]
  · have h0 : Tendsto (fun t : ℝ => t ^ (s.re / 2)) (𝓝 0) (𝓝 0) := by
      have h := (Real.continuousAt_rpow_const 0 (s.re / 2) (Or.inr hb.le)).tendsto
      rwa [Real.zero_rpow hb.ne'] at h
    have h := (tendsto_nhdsWithin_of_tendsto_nhds h0 (s := Set.Ioi 0)).const_mul c
    rwa [mul_zero] at h

/-- **Integration by parts.**  If `g' = g₁/t` on `(0, ∞)` and `g` is admissible, then
`∫ t^{s-1} g₁ dt = -s ∫ t^{s-1} g dt` for `Re s > 0`. -/
theorem twM_ibp {g g1 : ℝ → ℝ} (hg : TwAdm 0 g)
    (hd : ∀ t : ℝ, 0 < t → HasDerivAt g (g1 t / t) t) {s : ℂ} (hs : 0 < s.re)
    (h1 : MellinConvergent (fun t : ℝ => ((g1 t : ℝ) : ℂ)) s) :
    twM g1 s = -s * twM g s := by
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hs
    exact lt_irrefl _ hs
  have hI0 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) * ((g t : ℝ) : ℂ)) (Set.Ioi 0) :=
    hg.mellinConvergent hs
  have hI1 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) * ((g1 t : ℝ) : ℂ)) (Set.Ioi 0) := h1
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun x : ℝ => (x : ℂ) ^ s * ((g x : ℝ) : ℂ))
      (s * ((t : ℂ) ^ (s - 1) * ((g t : ℝ) : ℂ)) + (t : ℂ) ^ (s - 1) * ((g1 t : ℝ) : ℂ)) t := by
    intro t ht
    have ht0 : 0 < t := ht
    have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
    have hp := hasDerivAt_ofReal_cpow_const ht0.ne' hs0
    have hgc := (hd t ht0).ofReal_comp
    refine (hp.mul hgc).congr_deriv ?_
    have e : (t : ℂ) ^ s = (t : ℂ) ^ (s - 1) * (t : ℂ) := by
      have h := Complex.cpow_add (s - 1) 1 htc
      rw [sub_add_cancel, Complex.cpow_one] at h
      exact h
    rw [e]
    push_cast
    field_simp
  have hcont : ContinuousWithinAt (fun x : ℝ => (x : ℂ) ^ s * ((g x : ℝ) : ℂ)) (Set.Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici]
    have h0 : (fun x : ℝ => (x : ℂ) ^ s * ((g x : ℝ) : ℂ)) 0 = 0 := by
      show ((0 : ℝ) : ℂ) ^ s * ((g 0 : ℝ) : ℂ) = 0
      rw [Complex.ofReal_zero, Complex.zero_cpow hs0, zero_mul]
    show Tendsto (fun x : ℝ => (x : ℂ) ^ s * ((g x : ℝ) : ℂ)) (𝓝[>] 0)
      (𝓝 ((fun x : ℝ => (x : ℂ) ^ s * ((g x : ℝ) : ℂ)) 0))
    rw [h0]
    exact hg.tendsto_zero hs
  have hint := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv
    ((hI0.const_mul s).add hI1) (hg.tendsto_atTop s)
  have hv : ((0 : ℝ) : ℂ) ^ s * ((g 0 : ℝ) : ℂ) = 0 := by
    rw [Complex.ofReal_zero, Complex.zero_cpow hs0, zero_mul]
  have hsum : ∫ t in Set.Ioi (0 : ℝ), (s * ((t : ℂ) ^ (s - 1) * ((g t : ℝ) : ℂ))
      + (t : ℂ) ^ (s - 1) * ((g1 t : ℝ) : ℂ)) = s * twM g s + twM g1 s := by
    rw [integral_add (hI0.const_mul s) hI1, integral_const_mul]
    rfl
  rw [hsum] at hint
  simp only [hv, sub_zero] at hint
  linear_combination hint

/-! ## The pole: the Mellin transform of the truncated logarithm -/

/-- `max (κ - log t) 0`: `twLg = twLgk twKap`. -/
noncomputable def twLgk (κ t : ℝ) : ℝ := max (κ - Real.log t) 0

theorem twLgk_nonneg (κ t : ℝ) : 0 ≤ twLgk κ t := le_max_right _ _

/-- Powers of the truncated logarithm are admissible. -/
theorem twAdm_twLgk_pow (κ : ℝ) (n : ℕ) : TwAdm 0 (fun t => twLgk κ t ^ (n + 1)) := by
  refine ⟨?_, ?_, fun b hb => ?_⟩
  · have h1 : ContinuousOn (fun t : ℝ => κ - Real.log t) (Set.Ioi 0) :=
      continuousOn_const.sub (Real.continuousOn_log.mono (fun t ht => ne_of_gt ht))
    exact (h1.sup continuousOn_const).pow (n + 1)
  · refine IsBigO.of_bound 0 ?_
    filter_upwards [eventually_gt_atTop (Real.exp κ)] with t ht
    have ht0 : 0 < t := (Real.exp_pos κ).trans ht
    have h1 : κ < Real.log t := (Real.lt_log_iff_exp_lt ht0).mpr ht
    have h2 : twLgk κ t = 0 := max_eq_right (by linarith)
    rw [h2, zero_pow (Nat.succ_ne_zero n), norm_zero, zero_mul]
  · refine isBigO_nhdsGT_of_bound (C := (|κ| + 1) ^ (n + 1)) (k := 0) (m := n + 1)
      (fun t ht ht1 => ?_) (by rw [Nat.cast_zero, neg_zero]; exact hb)
    have h3 := log_two_sub_log_nonneg ht ht1
    have hlog : Real.log t ≤ 0 := Real.log_nonpos ht.le ht1
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h0 : 0 ≤ twLgk κ t := twLgk_nonneg κ t
    have hK : 0 ≤ |κ| + 1 := by positivity
    have hL : 1 ≤ twLam t := one_le_twLam ht ht1
    have h1 : twLgk κ t ≤ (|κ| + 1) * twLam t := by
      refine max_le ?_ (mul_nonneg hK (by linarith))
      have h4 := twLam_eq ht
      nlinarith [le_abs_self κ, mul_nonneg (abs_nonneg κ) (sub_nonneg.mpr hL)]
    rw [abs_of_nonneg (pow_nonneg h0 _), pow_zero, one_mul, ← mul_pow]
    exact pow_le_pow_left₀ h0 h1 _

theorem hasDerivAt_const_div_pow (c : ℂ) (m : ℕ) {s : ℂ} (hs : s ≠ 0) :
    HasDerivAt (fun z : ℂ => c / z ^ (m + 1)) (-(((m : ℂ) + 1) * c) / s ^ (m + 2)) s := by
  have h1 : HasDerivAt (fun z : ℂ => z ^ (m + 1)) (((m : ℂ) + 1) * s ^ m) s :=
    (hasDerivAt_pow (m + 1) s).congr_deriv
      (by rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one])
  have h2 := (h1.inv (pow_ne_zero (m + 1) hs)).const_mul c
  have h3 : HasDerivAt (fun z : ℂ => c * (z ^ (m + 1))⁻¹)
      (c * (-(((m : ℂ) + 1) * s ^ m) / (s ^ (m + 1)) ^ 2)) s := h2
  have e : (fun z : ℂ => c / z ^ (m + 1)) = fun z : ℂ => c * (z ^ (m + 1))⁻¹ := by
    funext z
    rw [div_eq_mul_inv]
  rw [e]
  refine h3.congr_deriv ?_
  field_simp
  ring

/-- For `t > 0`: `log t · max(-log t, 0)^{n+1} = -max(-log t, 0)^{n+2}`. -/
theorem log_mul_twLgk_zero_pow (n : ℕ) (t : ℝ) :
    Real.log t * twLgk 0 t ^ (n + 1) = -1 * twLgk 0 t ^ (n + 1 + 1) := by
  unfold twLgk
  rcases le_total (0 - Real.log t) 0 with h | h
  · rw [max_eq_right h, zero_pow (Nat.succ_ne_zero n), zero_pow (Nat.succ_ne_zero (n + 1))]
    ring
  · rw [max_eq_left h]
    ring

/-- The unit-scale pole: `∫₀^1 t^{s-1} (-log t)^{n+1} dt = (n+1)!/s^{n+2}` for `Re s > 0`. -/
theorem twM_twLgk_zero_pow (n : ℕ) :
    ∀ s : ℂ, 0 < s.re → twM (fun t => twLgk 0 t ^ (n + 1)) s
      = ((n + 1).factorial : ℂ) / s ^ (n + 2) := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  induction n with
  | zero =>
    intro s hs
    have hs0 : s ≠ 0 := by
      intro h
      rw [h, Complex.zero_re] at hs
      exact lt_irrefl _ hs
    have hb : (0 : ℝ) < s.re / 2 := by positivity
    have hloc : LocallyIntegrableOn (Set.indicator (Set.Ioc (0 : ℝ) 1) (fun _ => (1 : ℂ)))
        (Set.Ioi 0) :=
      ((locallyIntegrable_const (1 : ℂ)).indicator measurableSet_Ioc).locallyIntegrableOn _
    have htop : (Set.indicator (Set.Ioc (0 : ℝ) 1) (fun _ => (1 : ℂ)))
        =O[atTop] fun t : ℝ => t ^ (-(s.re + 1)) := by
      refine IsBigO.of_bound 0 ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
      rw [Set.indicator_of_notMem (fun h : t ∈ Set.Ioc (0 : ℝ) 1 => absurd h.2 (not_le.mpr ht)),
        norm_zero, zero_mul]
    have hbot : (Set.indicator (Set.Ioc (0 : ℝ) 1) (fun _ => (1 : ℂ)))
        =O[𝓝[>] 0] fun t : ℝ => t ^ (-(s.re / 2)) := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
      rw [Set.indicator_of_mem ht, norm_one, one_mul, Real.norm_eq_abs,
        abs_of_pos (Real.rpow_pos_of_pos ht.1 _)]
      exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht.1 ht.2 (by linarith)
    have G1 := (mellin_hasDerivAt_of_isBigO_rpow hloc htop (lt_add_one _) hbot
      (by linarith)).2
    have G3 : (fun z : ℂ => (1 : ℂ) / z ^ (0 + 1))
        =ᶠ[𝓝 s] mellin (Set.indicator (Set.Ioc (0 : ℝ) 1) (fun _ => (1 : ℂ))) := by
      filter_upwards [hopen.mem_nhds hs] with z hz
      rw [zero_add, pow_one]
      exact ((hasMellin_one_Ioc hz).2).symm
    have G2 := hasDerivAt_const_div_pow (1 : ℂ) 0 hs0
    have hu := (G1.congr_of_eventuallyEq G3).unique G2
    have e : twM (fun t => twLgk 0 t ^ (0 + 1)) s
        = -mellin (fun t : ℝ => Real.log t •
            Set.indicator (Set.Ioc (0 : ℝ) 1) (fun _ => (1 : ℂ)) t) s := by
      unfold twM mellin
      rw [← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
      have ht0 : 0 < t := ht
      show (t : ℂ) ^ (s - 1) • ((twLgk 0 t ^ (0 + 1) : ℝ) : ℂ)
        = -((t : ℂ) ^ (s - 1) • (Real.log t •
            Set.indicator (Set.Ioc (0 : ℝ) 1) (fun _ => (1 : ℂ)) t))
      rw [zero_add, pow_one]
      unfold twLgk
      rcases le_or_gt t 1 with ht1 | ht1
      · have hl : Real.log t ≤ 0 := Real.log_nonpos ht0.le ht1
        rw [Set.indicator_of_mem (show t ∈ Set.Ioc (0 : ℝ) 1 from ⟨ht0, ht1⟩),
          max_eq_left (by linarith), Complex.real_smul, smul_eq_mul]
        push_cast
        ring
      · have hl : 0 < Real.log t := Real.log_pos ht1
        rw [Set.indicator_of_notMem (fun h : t ∈ Set.Ioc (0 : ℝ) 1 => absurd h.2 (not_le.mpr ht1)),
          max_eq_right (by linarith), Complex.ofReal_zero, smul_zero, smul_zero, smul_zero,
          neg_zero]
    rw [e, hu]
    simp only [Nat.cast_zero, zero_add, mul_one, Nat.factorial_one, Nat.cast_one]
    ring
  | succ n ih =>
    intro s hs
    have hs0 : s ≠ 0 := by
      intro h
      rw [h, Complex.zero_re] at hs
      exact lt_irrefl _ hs
    have H1 := hasDerivAt_twM (twAdm_twLgk_pow 0 n) hs
    have H3 : (fun z : ℂ => ((n + 1).factorial : ℂ) / z ^ (n + 1 + 1))
        =ᶠ[𝓝 s] twM (fun t => twLgk 0 t ^ (n + 1)) := by
      filter_upwards [hopen.mem_nhds hs] with z hz
      exact (ih z hz).symm
    have H2 := hasDerivAt_const_div_pow ((n + 1).factorial : ℂ) (n + 1) hs0
    have hu := (H1.congr_of_eventuallyEq H3).unique H2
    have e : twM (fun t => Real.log t * twLgk 0 t ^ (n + 1)) s
        = -twM (fun t => twLgk 0 t ^ (n + 1 + 1)) s := by
      have e1 : (fun t : ℝ => Real.log t * twLgk 0 t ^ (n + 1))
          = fun t : ℝ => -1 * twLgk 0 t ^ (n + 1 + 1) := by
        funext t
        exact log_mul_twLgk_zero_pow n t
      rw [e1, twM_const_mul]
      push_cast
      ring
    rw [e] at hu
    have hf : ((n + 1 + 1).factorial : ℂ) = ((n : ℂ) + 1 + 1) * ((n + 1).factorial : ℂ) := by
      rw [Nat.factorial_succ (n + 1)]
      push_cast
      ring
    rw [hf]
    have h5 : twM (fun t => twLgk 0 t ^ (n + 1 + 1)) s
        = (((n + 1 : ℕ) : ℂ) + 1) * ((n + 1).factorial : ℂ) / s ^ (n + 1 + 2) := by
      linear_combination (-1 : ℂ) * hu
    rw [h5]
    push_cast
    ring

/-- **The pole.**  For `Re s > 0`: `∫₀^∞ t^{s-1} twLg(t)^{n+1} dt = (n+1)! e^{a₀ s}/s^{n+2}`. -/
theorem twM_twLg_pow (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    twM (fun t => twLg t ^ (n + 1)) s
      = ((n + 1).factorial : ℂ) * Complex.exp (twKap * s) / s ^ (n + 2) := by
  have ha : 0 < Real.exp (-twKap) := Real.exp_pos _
  have e1 : twM (fun t => twLg t ^ (n + 1)) s
      = mellin (fun t : ℝ => ((twLgk 0 (Real.exp (-twKap) * t) ^ (n + 1) : ℝ) : ℂ)) s := by
    unfold twM mellin
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have ht0 : 0 < t := ht
    have h : twLg t = twLgk 0 (Real.exp (-twKap) * t) := by
      unfold twLg twLgk
      rw [Real.log_mul ha.ne' ht0.ne', Real.log_exp]
      congr 1
      ring
    show (t : ℂ) ^ (s - 1) • ((twLg t ^ (n + 1) : ℝ) : ℂ)
      = (t : ℂ) ^ (s - 1) • ((twLgk 0 (Real.exp (-twKap) * t) ^ (n + 1) : ℝ) : ℂ)
    rw [h]
  have e2 := mellin_comp_mul_left (fun u : ℝ => ((twLgk 0 u ^ (n + 1) : ℝ) : ℂ)) s ha
  have e3 : ((Real.exp (-twKap) : ℝ) : ℂ) ^ (-s) = Complex.exp (twKap * s) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne'),
      ← Complex.ofReal_log ha.le, Real.log_exp]
    congr 1
    push_cast
    ring
  have e4 : mellin (fun u : ℝ => ((twLgk 0 u ^ (n + 1) : ℝ) : ℂ)) s
      = ((n + 1).factorial : ℂ) / s ^ (n + 2) := twM_twLgk_zero_pow n s hs
  rw [e1, e2, e3, e4, smul_eq_mul]
  ring

/-- Powers of `twLg` are admissible. -/
theorem twAdm_twLg_pow (n : ℕ) : TwAdm 0 (fun t => twLg t ^ (n + 1)) :=
  twAdm_twLgk_pow twKap n

end Tower.C6
