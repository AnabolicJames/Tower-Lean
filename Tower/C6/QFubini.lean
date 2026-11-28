import Mathlib
import Tower.C6.QQLadder
import Tower.C6.ZhouA
import Tower.RV6.BPFubini
import Tower.RV6.BPIbp
import Tower.RV6.BPMin
import Tower.RV6.HankelDomF
import Tower.RV6.BesselL5

/-!
# RungQQa, steps Q1–Q2: the kernel form of `X(s)`

With `G = -F' = -θF/t` (`gF`, `F = I₀K₀³`), two integrations by parts give
`A(x) = AJ[F](x) = ∫₀^∞ G(t)(1 - J₀(xt)) dt` (`ajF_eq_one_sub`).  Tonelli with the kernel of part 1,
`∫₀^∞ (1 - J₀(xτ))(1 - J₀(xt)) x^{-1-s} dx = j(s)(min(τ,t)^s - k_H(s,τ,t))` (`kerS_eq_kerH`), gives

**`XF_eq_fubini`**: `X(s) = j(s) ∫∫ G(τ) G(t) (min(τ,t)^s - k_H(s,τ,t)) dτ dt` for `0 < s ≤ 1`,

the proof of `pairS_eq_fubini` with `G` on both sides.
-/

namespace Tower.C6

open Real MeasureTheory Filter Set
open Tower.RV6 (AJ fB thF0 thF1 thF0_eq_fB hasDerivAt_thF0 hdom_thF0 hdom_thF1 AJ_eq_one_sub
  abs_thF1_le_log integrableOn_Eb_pow_rpow one_le_Eb Eb jS kerS kerH kerS_eq_kerH kerS_nonneg
  kerS_le_rpow integrableOn_kerS_integrand one_sub_besselJ0_nonneg besselJ0 continuous_besselJ0)

/-- `G = -F'` for `F = I₀K₀³`. -/
noncomputable def gF (t : ℝ) : ℝ := -thF1 t / t

/-- **`A(x) = ∫₀^∞ G(t)(1 - J₀(xt)) dt`** for `x > 0`. -/
theorem ajF_eq_one_sub {x : ℝ} (hx : 0 < x) :
    ajF x = ∫ t in Ioi (0 : ℝ), gF t * (1 - besselJ0 (x * t)) := by
  have h := AJ_eq_one_sub (pdom_of_hdom hdom_thF0) (pdom_of_hdom hdom_thF1)
    (fun t ht => hasDerivAt_thF0 ht) hx
  rw [thF0_eq_fB] at h
  exact h

theorem continuousOn_gF : ContinuousOn gF (Ioi 0) :=
  hdom_thF1.1.neg.div continuousOn_id (fun τ hτ => (show (0 : ℝ) < τ from hτ).ne')

/-- `∫₀^∞ |G(τ)| τ^{s/2} dτ < ∞` for `s > 0`. -/
theorem integrableOn_gF_rpow {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun τ : ℝ => |gF τ| * τ ^ (s / 2)) (Ioi 0) := by
  have hc : ContinuousOn (fun τ : ℝ => |gF τ| * τ ^ (s / 2)) (Ioi 0) :=
    (continuousOn_gF.abs).mul
      (ContinuousOn.rpow_const (continuousOn_id (s := Ioi (0 : ℝ)))
        (fun τ hτ => Or.inl (show (0 : ℝ) < τ from hτ).ne'))
  obtain ⟨C1, hC1⟩ := abs_thF1_le_log
  obtain ⟨_, C2, _, N, _, hN⟩ := hdom_thF1
  have i1 : IntegrableOn (fun τ : ℝ => |gF τ| * τ ^ (s / 2)) (Ioc 0 1) := by
    refine Integrable.mono' ((integrableOn_Eb_pow_rpow (k := 3) (a := s / 2 - 1)
      (by linarith)).const_mul |C1|) ((hc.mono Ioc_subset_Ioi_self).aestronglyMeasurable
      measurableSet_Ioc) (ae_restrict_of_forall_mem measurableSet_Ioc (fun τ hτ => ?_))
    have hτ0 : (0 : ℝ) < τ := hτ.1
    have hE1 := one_le_Eb hτ0 hτ.2
    have h1 := hC1 τ hτ0 hτ.2
    have hp : 0 < τ ^ (s / 2 - 1) := Real.rpow_pos_of_pos hτ0 _
    have e : |gF τ| * τ ^ (s / 2) = |thF1 τ| * τ ^ (s / 2 - 1) := by
      unfold gF
      rw [abs_div, abs_neg, abs_of_pos hτ0, Real.rpow_sub hτ0, Real.rpow_one]
      ring
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hτ0.le _)), e]
    have hC : C1 * Eb τ ^ 3 ≤ |C1| * Eb τ ^ 3 :=
      mul_le_mul_of_nonneg_right (le_abs_self C1) (pow_nonneg (by linarith) 3)
    calc |thF1 τ| * τ ^ (s / 2 - 1) ≤ |C1| * Eb τ ^ 3 * τ ^ (s / 2 - 1) :=
          mul_le_mul_of_nonneg_right (h1.trans hC) hp.le
      _ = |C1| * (Eb τ ^ 3 * τ ^ (s / 2 - 1)) := by ring
  have i2 : IntegrableOn (fun τ : ℝ => |gF τ| * τ ^ (s / 2)) (Ioi 1) := by
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hg := (Real.GammaIntegral_convergent (by linarith : (0 : ℝ) < (N : ℝ) + s / 2)).mono_set
      (Ioi_subset_Ioi zero_le_one)
    refine Integrable.mono' (hg.const_mul C2) ((hc.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable
      measurableSet_Ioi) (ae_restrict_of_forall_mem measurableSet_Ioi (fun τ hτ => ?_))
    have hτ1 : (1 : ℝ) < τ := hτ
    have hτ0 : (0 : ℝ) < τ := by linarith
    have h1 := hN τ hτ1.le
    have e : |gF τ| * τ ^ (s / 2) = |thF1 τ| * τ ^ (s / 2 - 1) := by
      unfold gF
      rw [abs_div, abs_neg, abs_of_pos hτ0, Real.rpow_sub hτ0, Real.rpow_one]
      ring
    have e2 : τ ^ N * τ ^ (s / 2 - 1) = τ ^ ((N : ℝ) + s / 2 - 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hτ0]
      congr 1
      ring
    have hp : 0 < τ ^ (s / 2 - 1) := Real.rpow_pos_of_pos hτ0 _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hτ0.le _)), e]
    calc |thF1 τ| * τ ^ (s / 2 - 1) ≤ C2 * τ ^ N * Real.exp (-τ) * τ ^ (s / 2 - 1) :=
          mul_le_mul_of_nonneg_right h1 hp.le
      _ = C2 * (Real.exp (-τ) * τ ^ ((N : ℝ) + s / 2 - 1)) := by
          rw [← e2]
          ring
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  exact i1.union i2

/-- The integrand of `X(s)` on `(0, ∞) × (0, ∞)²`. -/
noncomputable def fubX (s x : ℝ) (p : ℝ × ℝ) : ℝ :=
  gF p.1 * (1 - besselJ0 (x * p.1)) * (gF p.2 * (1 - besselJ0 (x * p.2))) * x ^ (-1 - s)

/-- **Fubini for `X`**: `X(s) = j(s) ∫_τ ∫_t G(τ) G(t) (min(τ,t)^s - k_H(s,τ,t))`, `0 < s ≤ 1`. -/
theorem XF_eq_fubini {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    XF s = jS s * ∫ τ in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ),
      gF τ * gF t * (min τ t ^ s - kerH s τ t) := by
  have hs2 : s < 2 := by linarith
  have hν : ((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).prod
      ((volume : Measure ℝ).restrict (Ioi (0 : ℝ)))
      = ((volume : Measure ℝ).prod volume).restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) :=
    Measure.prod_restrict _ _
  have hS : ∀ᵐ p ∂(((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).prod
      ((volume : Measure ℝ).restrict (Ioi (0 : ℝ)))), p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
    rw [hν]
    exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)
  -- the product majorant
  have hP : Integrable (fun p : ℝ × ℝ => (|gF p.1| * p.1 ^ (s / 2)) * (|gF p.2| * p.2 ^ (s / 2)))
      (((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).prod
        ((volume : Measure ℝ).restrict (Ioi (0 : ℝ)))) :=
    Integrable.mul_prod (integrableOn_gF_rpow hs0) (integrableOn_gF_rpow hs0)
  -- step 1: the x-integrand as a product integral
  have h1 : ∀ x ∈ Ioi (0 : ℝ), ajF x ^ 2 * x ^ (-s - 1)
      = ∫ p, fubX s x p ∂(((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).prod
          ((volume : Measure ℝ).restrict (Ioi (0 : ℝ)))) := by
    intro x hx
    have hx0 : (0 : ℝ) < x := hx
    rw [show -s - 1 = -1 - s by ring, sq, ajF_eq_one_sub hx0, ← integral_prod_mul,
      ← integral_mul_const]
    rfl
  -- step 2: measurability on the triple product
  have hmeas : AEStronglyMeasurable (Function.uncurry (fubX s))
      (((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).prod
        (((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).prod
          ((volume : Measure ℝ).restrict (Ioi (0 : ℝ))))) := by
    rw [hν, Measure.prod_restrict]
    refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioi.prod (measurableSet_Ioi.prod measurableSet_Ioi))
    have m1 : MapsTo (fun q : ℝ × (ℝ × ℝ) => q.2.1) (Ioi (0 : ℝ) ×ˢ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)))
        (Ioi 0) := fun q hq => hq.2.1
    have m2 : MapsTo (fun q : ℝ × (ℝ × ℝ) => q.2.2) (Ioi (0 : ℝ) ×ˢ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)))
        (Ioi 0) := fun q hq => hq.2.2
    have cF' := continuousOn_gF.comp (continuous_snd.fst).continuousOn m1
    have cG' := continuousOn_gF.comp (continuous_snd.snd).continuousOn m2
    have cJ1 : Continuous (fun q : ℝ × (ℝ × ℝ) => 1 - besselJ0 (q.1 * q.2.1)) :=
      continuous_const.sub (continuous_besselJ0.comp (continuous_fst.mul continuous_snd.fst))
    have cJ2 : Continuous (fun q : ℝ × (ℝ × ℝ) => 1 - besselJ0 (q.1 * q.2.2)) :=
      continuous_const.sub (continuous_besselJ0.comp (continuous_fst.mul continuous_snd.snd))
    have cR : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => q.1 ^ (-1 - s))
        (Ioi (0 : ℝ) ×ˢ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))) :=
      ContinuousOn.rpow_const continuous_fst.continuousOn
        (fun q hq => Or.inl (show (0 : ℝ) < q.1 from hq.1).ne')
    exact ((cF'.mul cJ1.continuousOn).mul (cG'.mul cJ2.continuousOn)).mul cR
  -- step 3: integrability on the triple product
  have hnorm : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
      ∫ x in Ioi (0 : ℝ), ‖fubX s x p‖ = |gF p.1| * |gF p.2| * kerS s p.1 p.2 := by
    intro p hp
    have hp1 : (0 : ℝ) < p.1 := hp.1
    have hp2 : (0 : ℝ) < p.2 := hp.2
    rw [kerS, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    have hx0 : (0 : ℝ) < x := hx
    have a1 := one_sub_besselJ0_nonneg (mul_nonneg hx0.le hp1.le)
    have a2 := one_sub_besselJ0_nonneg (mul_nonneg hx0.le hp2.le)
    have hr := Real.rpow_pos_of_pos hx0 (-1 - s)
    simp only [fubX, Real.norm_eq_abs, abs_mul, abs_of_nonneg a1, abs_of_nonneg a2,
      abs_of_pos hr]
    ring
  have hint : Integrable (Function.uncurry (fubX s))
      (((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).prod
        (((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).prod
          ((volume : Measure ℝ).restrict (Ioi (0 : ℝ))))) := by
    rw [integrable_prod_iff' hmeas]
    constructor
    · filter_upwards [hS] with p hp
      have hp1 : (0 : ℝ) < p.1 := hp.1
      have hp2 : (0 : ℝ) < p.2 := hp.2
      have h := (integrableOn_kerS_integrand hs0 hs2 hp1.le hp2.le).const_mul
        (gF p.1 * gF p.2)
      refine Integrable.congr h (Eventually.of_forall fun x => ?_)
      simp only [Function.uncurry_apply_pair, fubX]
      ring
    · refine Integrable.mono' (hP.const_mul (jS s)) hmeas.prod_swap.norm.integral_prod_right' ?_
      filter_upwards [hS] with p hp
      have hp1 : (0 : ℝ) < p.1 := hp.1
      have hp2 : (0 : ℝ) < p.2 := hp.2
      simp only [Function.uncurry_apply_pair]
      rw [hnorm p hp, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          (kerS_nonneg hp1.le hp2.le))]
      have hk := kerS_le_rpow hs0 hs2 hp1 hp2
      have hF := abs_nonneg (gF p.1)
      have hG := abs_nonneg (gF p.2)
      calc |gF p.1| * |gF p.2| * kerS s p.1 p.2
          ≤ |gF p.1| * |gF p.2| * (jS s * (p.1 ^ (s / 2) * p.2 ^ (s / 2))) :=
            mul_le_mul_of_nonneg_left hk (mul_nonneg hF hG)
        _ = jS s * ((|gF p.1| * p.1 ^ (s / 2)) * (|gF p.2| * p.2 ^ (s / 2))) := by
            ring
  -- step 4: the inner integral
  have h4 : ∀ᵐ p ∂(((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).prod
      ((volume : Measure ℝ).restrict (Ioi (0 : ℝ)))),
      ∫ x in Ioi (0 : ℝ), fubX s x p
        = jS s * (gF p.1 * gF p.2 * (min p.1 p.2 ^ s - kerH s p.1 p.2)) := by
    filter_upwards [hS] with p hp
    have hp1 : (0 : ℝ) < p.1 := hp.1
    have hp2 : (0 : ℝ) < p.2 := hp.2
    have e : ∀ x : ℝ, fubX s x p = (gF p.1 * gF p.2)
        * ((1 - besselJ0 (x * p.1)) * (1 - besselJ0 (x * p.2)) * x ^ (-1 - s)) := fun x => by
      simp only [fubX]
      ring
    simp only [e]
    rw [integral_const_mul, ← kerS, kerS_eq_kerH hs0 hs2 hp1.le hp2.le]
    ring
  have hint2 : Integrable (fun p : ℝ × ℝ =>
      jS s * (gF p.1 * gF p.2 * (min p.1 p.2 ^ s - kerH s p.1 p.2)))
      (((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).prod
        ((volume : Measure ℝ).restrict (Ioi (0 : ℝ)))) :=
    hint.integral_prod_right.congr h4
  calc XF s = ∫ x in Ioi (0 : ℝ), ajF x ^ 2 * x ^ (-s - 1) := rfl
    _ = ∫ x in Ioi (0 : ℝ), ∫ p, fubX s x p ∂(((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).prod
          ((volume : Measure ℝ).restrict (Ioi (0 : ℝ)))) :=
        setIntegral_congr_fun measurableSet_Ioi h1
    _ = ∫ p, (∫ x in Ioi (0 : ℝ), fubX s x p) ∂(((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).prod
          ((volume : Measure ℝ).restrict (Ioi (0 : ℝ)))) := integral_integral_swap hint
    _ = ∫ p, jS s * (gF p.1 * gF p.2 * (min p.1 p.2 ^ s - kerH s p.1 p.2))
          ∂(((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).prod
            ((volume : Measure ℝ).restrict (Ioi (0 : ℝ)))) := integral_congr_ae h4
    _ = ∫ τ in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ),
          jS s * (gF τ * gF t * (min τ t ^ s - kerH s τ t)) :=
        integral_prod _ hint2
    _ = jS s * ∫ τ in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ),
          gF τ * gF t * (min τ t ^ s - kerH s τ t) := by
        simp only [integral_const_mul]

end Tower.C6
