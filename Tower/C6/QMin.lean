import Mathlib
import Tower.C6.QFubini

/-!
# RungQQa, step Q2 continued: the `min^s` part

The `F`-side copies of part 1's `BPMin`.  With `Γ(s, τ) = ∫₀^τ F(y) y^{s-1} dy` (`gamF`),

* `∫₀^∞ G(t) min(τ,t)^s dt = s Γ(s, τ)` for `τ > 0` (`inner_min_integralF`),
* `∫₀^∞ G(τ) Γ(s, τ) dτ = T(s) := ∫₀^∞ F(t)² t^{s-1} dt` (`outer_min_integralF`, one integration by parts),

so **`fubini_minF`**: `∫∫ G(τ) G(t) min(τ,t)^s dτ dt = s T(s)` for `0 < s ≤ 1`.
-/

namespace Tower.C6

open Real MeasureTheory Filter Set Topology
open Tower.RV6 (fB thF0 thF1 thF0_eq_fB hasDerivAt_thF0 hdom_thF0 hdom_thF1 abs_thF1_le_log Eb one_le_Eb
  besselI0 besselK0 ity_besselI0 kty_besselK0 abs_mul_le_of pdom_far_le integrableOn_Ioi0_split
  continuousOn_rpow_Ioi Eb_pow_le_rpow integral_Ioi_deriv_eq_zero)

theorem abs_thF0_le_log {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    |thF0 t| ≤ Real.exp 1 * Eb t ^ 3 := by
  have hK : |besselK0 t| ≤ Eb t := kty_besselK0.2.1 t ht ht1
  have hI := ity_besselI0.2.1 t ht ht1
  have hK3 : |besselK0 t ^ 3| ≤ Eb t ^ 3 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hK 3
  rw [thF0_eq_fB]
  exact abs_mul_le_of hI hK3

theorem integrableOn_thF0_rpow {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) :
    IntegrableOn (fun y : ℝ => thF0 y * y ^ (s - 1)) (Ioi 0) := by
  obtain ⟨C, _, hfar⟩ := pdom_far_le (pdom_of_hdom hdom_thF0)
  refine integrableOn_Ioi0_split (k := 3) (a := s - 1) (C1 := Real.exp 1)
    (hdom_thF0.1.mul (continuousOn_rpow_Ioi _)) (by linarith)
    (fun t ht ht1 => ?_) ((integrableOn_Ioi_rpow_of_lt (by linarith : s - 3 < -1) one_pos).const_mul C)
    (fun t ht => ?_)
  · have hp : 0 < t ^ (s - 1) := Real.rpow_pos_of_pos ht _
    rw [abs_mul, abs_of_pos hp]
    calc |thF0 t| * t ^ (s - 1) ≤ Real.exp 1 * Eb t ^ 3 * t ^ (s - 1) :=
          mul_le_mul_of_nonneg_right (abs_thF0_le_log ht ht1) hp.le
      _ = Real.exp 1 * (Eb t ^ 3 * t ^ (s - 1)) := by ring
  · have ht0 : (0 : ℝ) < t := by linarith
    have hp : 0 < t ^ (s - 1) := Real.rpow_pos_of_pos ht0 _
    rw [abs_mul, abs_of_pos hp]
    have e : t ^ (-2 : ℝ) * t ^ (s - 1) = t ^ (s - 3) := by
      rw [← Real.rpow_add ht0]
      congr 1
      ring
    calc |thF0 t| * t ^ (s - 1) ≤ C * t ^ (-2 : ℝ) * t ^ (s - 1) :=
          mul_le_mul_of_nonneg_right (hfar t ht) hp.le
      _ = C * t ^ (s - 3) := by rw [mul_assoc, e]

theorem integrableOn_thF1_rpow {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) :
    IntegrableOn (fun y : ℝ => thF1 y * y ^ (s - 1)) (Ioi 0) := by
  obtain ⟨C1, hC1⟩ := abs_thF1_le_log
  obtain ⟨C, _, hfar⟩ := pdom_far_le (pdom_of_hdom hdom_thF1)
  refine integrableOn_Ioi0_split (k := 3) (a := s - 1) (C1 := |C1|)
    (hdom_thF1.1.mul (continuousOn_rpow_Ioi _)) (by linarith)
    (fun t ht ht1 => ?_) ((integrableOn_Ioi_rpow_of_lt (by linarith : s - 3 < -1) one_pos).const_mul C)
    (fun t ht => ?_)
  · have hp : 0 < t ^ (s - 1) := Real.rpow_pos_of_pos ht _
    rw [abs_mul, abs_of_pos hp]
    have hE1 := one_le_Eb ht ht1
    have hC : C1 * Eb t ^ 3 ≤ |C1| * Eb t ^ 3 :=
      mul_le_mul_of_nonneg_right (le_abs_self C1) (pow_nonneg (by linarith) 3)
    calc |thF1 t| * t ^ (s - 1) ≤ |C1| * Eb t ^ 3 * t ^ (s - 1) :=
          mul_le_mul_of_nonneg_right ((hC1 t ht ht1).trans hC) hp.le
      _ = |C1| * (Eb t ^ 3 * t ^ (s - 1)) := by ring
  · have ht0 : (0 : ℝ) < t := by linarith
    have hp : 0 < t ^ (s - 1) := Real.rpow_pos_of_pos ht0 _
    rw [abs_mul, abs_of_pos hp]
    have e : t ^ (-2 : ℝ) * t ^ (s - 1) = t ^ (s - 3) := by
      rw [← Real.rpow_add ht0]
      congr 1
      ring
    calc |thF1 t| * t ^ (s - 1) ≤ C * t ^ (-2 : ℝ) * t ^ (s - 1) :=
          mul_le_mul_of_nonneg_right (hfar t ht) hp.le
      _ = C * t ^ (s - 3) := by rw [mul_assoc, e]

theorem integrableOn_thF0_sq_rpow {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) :
    IntegrableOn (fun y : ℝ => thF0 y * (thF0 y * y ^ (s - 1))) (Ioi 0) := by
  obtain ⟨C, hC, hfar⟩ := pdom_far_le (pdom_of_hdom hdom_thF0)
  refine integrableOn_Ioi0_split (k := 6) (a := s - 1) (C1 := Real.exp 1 * Real.exp 1)
    (hdom_thF0.1.mul (hdom_thF0.1.mul (continuousOn_rpow_Ioi _))) (by linarith)
    (fun t ht ht1 => ?_) ((integrableOn_Ioi_rpow_of_lt (by linarith : s - 5 < -1) one_pos).const_mul (C * C))
    (fun t ht => ?_)
  · have hp : 0 < t ^ (s - 1) := Real.rpow_pos_of_pos ht _
    have h1 := abs_thF0_le_log ht ht1
    have hE1 := one_le_Eb ht ht1
    have hE : 0 ≤ Real.exp 1 * Eb t ^ 3 := by positivity
    rw [abs_mul, abs_mul, abs_of_pos hp]
    calc |thF0 t| * (|thF0 t| * t ^ (s - 1))
        ≤ (Real.exp 1 * Eb t ^ 3) * ((Real.exp 1 * Eb t ^ 3) * t ^ (s - 1)) :=
          mul_le_mul h1 (mul_le_mul_of_nonneg_right h1 hp.le)
            (mul_nonneg (abs_nonneg _) hp.le) hE
      _ = Real.exp 1 * Real.exp 1 * (Eb t ^ 6 * t ^ (s - 1)) := by ring
  · have ht0 : (0 : ℝ) < t := by linarith
    have hp : 0 < t ^ (s - 1) := Real.rpow_pos_of_pos ht0 _
    have h1 := hfar t ht
    have hq : 0 ≤ C * t ^ (-2 : ℝ) := mul_nonneg hC (Real.rpow_nonneg ht0.le _)
    rw [abs_mul, abs_mul, abs_of_pos hp]
    have e : t ^ (-2 : ℝ) * (t ^ (-2 : ℝ) * t ^ (s - 1)) = t ^ (s - 5) := by
      rw [← Real.rpow_add ht0, ← Real.rpow_add ht0]
      congr 1
      ring
    calc |thF0 t| * (|thF0 t| * t ^ (s - 1))
        ≤ (C * t ^ (-2 : ℝ)) * ((C * t ^ (-2 : ℝ)) * t ^ (s - 1)) :=
          mul_le_mul h1 (mul_le_mul_of_nonneg_right h1 hp.le)
            (mul_nonneg (abs_nonneg _) hp.le) hq
      _ = C * C * t ^ (s - 5) := by rw [← e]; ring

theorem tendsto_thF0_atTop : Tendsto thF0 atTop (𝓝 0) := by
  obtain ⟨C, _, hfar⟩ := pdom_far_le (pdom_of_hdom hdom_thF0)
  have hlim : Tendsto (fun t : ℝ => C * t ^ (-2 : ℝ)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).const_mul C
    rw [mul_zero] at h
    exact h
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  rw [Real.norm_eq_abs]
  exact hfar t ht

/-- `Γ(s, τ) = ∫₀^τ F(y) y^{s-1} dy`. -/
noncomputable def gamF (s τ : ℝ) : ℝ := ∫ y in (0 : ℝ)..τ, thF0 y * y ^ (s - 1)

theorem hasDerivAt_gamF {s τ : ℝ} (hs0 : 0 < s) (hs2 : s < 2) (hτ : 0 < τ) :
    HasDerivAt (gamF s) (thF0 τ * τ ^ (s - 1)) τ := by
  have iF0 := integrableOn_thF0_rpow hs0 hs2
  have hc : ContinuousOn (fun y : ℝ => thF0 y * y ^ (s - 1)) (Ioi 0) :=
    hdom_thF0.1.mul (continuousOn_rpow_Ioi _)
  have hi : IntervalIntegrable (fun y : ℝ => thF0 y * y ^ (s - 1)) volume 0 τ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hτ.le]
    exact iF0.mono_set Ioc_subset_Ioi_self
  exact intervalIntegral.integral_hasDerivAt_right hi
    (hc.stronglyMeasurableAtFilter isOpen_Ioi τ hτ) (hc.continuousAt (Ioi_mem_nhds hτ))

theorem abs_gamF_le_tot {s τ : ℝ} (hs0 : 0 < s) (hs2 : s < 2) (hτ : 0 ≤ τ) :
    |gamF s τ| ≤ ∫ y in Ioi (0 : ℝ), |thF0 y * y ^ (s - 1)| := by
  have iF0 := integrableOn_thF0_rpow hs0 hs2
  rw [gamF, intervalIntegral.integral_of_le hτ]
  calc |∫ y in Ioc (0 : ℝ) τ, thF0 y * y ^ (s - 1)|
      ≤ ∫ y in Ioc (0 : ℝ) τ, |thF0 y * y ^ (s - 1)| := abs_integral_le_integral_abs
    _ ≤ ∫ y in Ioi (0 : ℝ), |thF0 y * y ^ (s - 1)| :=
        setIntegral_mono_set iF0.abs (Eventually.of_forall fun y => abs_nonneg _)
          Ioc_subset_Ioi_self.eventuallySubset

theorem abs_gamF_le_small {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ τ : ℝ, 0 < τ → τ ≤ 1 → |gamF s τ| ≤ K * τ ^ (s / 2) := by
  obtain ⟨C, hC, hCb⟩ := Eb_pow_le_rpow 3 (by linarith : (0 : ℝ) < s / 2)
  refine ⟨Real.exp 1 * C * (2 / s), mul_nonneg (mul_nonneg (by positivity) hC)
    (div_nonneg zero_le_two hs0.le), fun τ hτ hτ1 => ?_⟩
  have iF0 := integrableOn_thF0_rpow hs0 hs2
  have hr : IntervalIntegrable (fun y : ℝ => Real.exp 1 * C * y ^ (s / 2 - 1)) volume 0 τ :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < s / 2 - 1)).const_mul _
  have hval : ∫ y in (0 : ℝ)..τ, Real.exp 1 * C * y ^ (s / 2 - 1)
      = Real.exp 1 * C * (2 / s) * τ ^ (s / 2) := by
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
      Real.zero_rpow (by linarith : s / 2 - 1 + 1 ≠ 0), sub_zero,
      show s / 2 - 1 + 1 = s / 2 by ring]
    ring
  rw [← hval, gamF, intervalIntegral.integral_of_le hτ.le, intervalIntegral.integral_of_le hτ.le]
  refine (abs_integral_le_integral_abs).trans (setIntegral_mono_on (iF0.mono_set Ioc_subset_Ioi_self).abs
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hτ.le).1 hr) measurableSet_Ioc (fun y hy => ?_))
  have hy0 : (0 : ℝ) < y := hy.1
  have hp : 0 < y ^ (s - 1) := Real.rpow_pos_of_pos hy0 _
  have hy1 : y ≤ 1 := le_trans hy.2 hτ1
  rw [abs_mul, abs_of_pos hp]
  have h1 := abs_thF0_le_log hy0 hy1
  have h2 := hCb y hy0 hy1
  have e : y ^ (-(s / 2)) * y ^ (s - 1) = y ^ (s / 2 - 1) := by
    rw [← Real.rpow_add hy0]
    congr 1
    ring
  calc |thF0 y| * y ^ (s - 1) ≤ Real.exp 1 * Eb y ^ 3 * y ^ (s - 1) :=
        mul_le_mul_of_nonneg_right h1 hp.le
    _ ≤ Real.exp 1 * (C * y ^ (-(s / 2))) * y ^ (s - 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) hp.le
    _ = Real.exp 1 * C * y ^ (s / 2 - 1) := by rw [← e]; ring

theorem continuousOn_gamF {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) : ContinuousOn (gamF s) (Ioi 0) :=
  fun τ hτ => (hasDerivAt_gamF hs0 hs2 hτ).continuousAt.continuousWithinAt

theorem abs_gamF_le_const {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ τ : ℝ, 0 ≤ τ → |gamF s τ| ≤ T :=
  ⟨_, setIntegral_nonneg measurableSet_Ioi (fun y _ => abs_nonneg (thF0 y * y ^ (s - 1))),
    fun τ hτ => abs_gamF_le_tot hs0 hs2 hτ⟩

theorem abs_gamF_le_rpow {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ τ : ℝ, 0 < τ → |gamF s τ| ≤ M * τ ^ (s / 2) := by
  obtain ⟨K, hK, hKb⟩ := abs_gamF_le_small hs0 hs2
  obtain ⟨T, hT0, hTb⟩ := abs_gamF_le_const hs0 hs2
  refine ⟨K + T, add_nonneg hK hT0, fun τ hτ => ?_⟩
  have hp : 0 < τ ^ (s / 2) := Real.rpow_pos_of_pos hτ _
  rcases le_or_gt τ 1 with hτ1 | hτ1
  · have h := hKb τ hτ hτ1
    nlinarith
  · have h := hTb τ hτ.le
    have h1 : 1 ≤ τ ^ (s / 2) := Real.one_le_rpow hτ1.le (by linarith)
    nlinarith

/-- **The inner integral**: `∫₀^∞ G(t) min(τ,t)^s dt = s Γ(s, τ)` for `0 < s ≤ 1`, `τ > 0`. -/
theorem inner_min_integralF {s τ : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (hτ : 0 < τ) :
    ∫ t in Ioi (0 : ℝ), gF t * min τ t ^ s = s * gamF s τ := by
  show ∫ t in Ioi (0 : ℝ), (-thF1 t / t) * min τ t ^ s = s * gamF s τ
  have hs2 : s < 2 := by linarith
  have iF1 := integrableOn_thF1_rpow hs0 hs2
  have iF0 := integrableOn_thF0_rpow hs0 hs2
  -- the two pieces
  have hA : EqOn (fun t : ℝ => (-thF1 t / t) * min τ t ^ s) (fun t : ℝ => -(thF1 t * t ^ (s - 1)))
      (Ioc 0 τ) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht.1
    show (-thF1 t / t) * min τ t ^ s = -(thF1 t * t ^ (s - 1))
    rw [min_eq_right ht.2, Real.rpow_sub_one ht0.ne']
    field_simp
    all_goals ring
  have hB : EqOn (fun t : ℝ => (-thF1 t / t) * min τ t ^ s) (fun t : ℝ => τ ^ s * (-(thF1 t / t)))
      (Ioi τ) := by
    intro t ht
    show (-thF1 t / t) * min τ t ^ s = τ ^ s * (-(thF1 t / t))
    rw [min_eq_left (le_of_lt ht)]
    ring
  have iA : IntegrableOn (fun t : ℝ => -(thF1 t * t ^ (s - 1))) (Ioc 0 τ) :=
    (iF1.mono_set Ioc_subset_Ioi_self).neg
  have iB0 : IntegrableOn (fun t : ℝ => thF1 t / t) (Ioi τ) := by
    refine Integrable.mono' ((iF1.mono_set (Ioi_subset_Ioi hτ.le)).norm.const_mul (τ ^ (-s)))
      ((hdom_thF1.1.div continuousOn_id (fun t ht => (show (0 : ℝ) < t from ht).ne')).mono
        (Ioi_subset_Ioi hτ.le) |>.aestronglyMeasurable measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => ?_))
    have ht0 : (0 : ℝ) < t := lt_trans hτ ht
    have e : thF1 t / t = thF1 t * t ^ (s - 1) * t ^ (-s) := by
      rw [mul_assoc, ← Real.rpow_add ht0, show s - 1 + -s = -1 by ring, Real.rpow_neg_one,
        div_eq_mul_inv]
    have h3 : t ^ (-s) ≤ τ ^ (-s) :=
      Real.rpow_le_rpow_of_nonpos hτ (le_of_lt ht) (by linarith)
    simp only [Real.norm_eq_abs]
    rw [e, abs_mul (thF1 t * t ^ (s - 1)) (t ^ (-s)), abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
    calc |thF1 t * t ^ (s - 1)| * t ^ (-s) ≤ |thF1 t * t ^ (s - 1)| * τ ^ (-s) :=
          mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
      _ = τ ^ (-s) * |thF1 t * t ^ (s - 1)| := by ring
  have iB : IntegrableOn (fun t : ℝ => τ ^ s * (-(thF1 t / t))) (Ioi τ) := iB0.neg.const_mul _
  have iAA := IntegrableOn.congr_fun iA hA.symm measurableSet_Ioc
  have iBB := IntegrableOn.congr_fun iB hB.symm measurableSet_Ioi
  -- the integral on (0, τ]
  have hftc : ∫ t in (0 : ℝ)..τ, (thF1 t * t ^ (s - 1) + s * (thF0 t * t ^ (s - 1)))
      = thF0 τ * τ ^ s := by
    have hderiv : ∀ x ∈ Ioo (0 : ℝ) τ, HasDerivAt (fun t : ℝ => thF0 t * t ^ s)
        (thF1 x * x ^ (s - 1) + s * (thF0 x * x ^ (s - 1))) x := by
      intro x hx
      have hx0 : (0 : ℝ) < x := hx.1
      have h := (hasDerivAt_thF0 hx0).mul (Real.hasDerivAt_rpow_const (p := s) (Or.inl hx0.ne'))
      convert h using 1
      rw [Real.rpow_sub_one hx0.ne']
      field_simp
      all_goals ring
    have hint : IntervalIntegrable (fun t : ℝ => thF1 t * t ^ (s - 1) + s * (thF0 t * t ^ (s - 1)))
        volume 0 τ := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hτ.le]
      exact (iF1.mono_set Ioc_subset_Ioi_self).add ((iF0.mono_set Ioc_subset_Ioi_self).const_mul s)
    have ha : Tendsto (fun t : ℝ => thF0 t * t ^ s) (𝓝[>] 0) (𝓝 0) := by
      obtain ⟨C, _, hCb⟩ := Eb_pow_le_rpow 3 (by linarith : (0 : ℝ) < s / 2)
      have hlim : Tendsto (fun t : ℝ => Real.exp 1 * C * t ^ (s / 2)) (𝓝[>] 0) (𝓝 0) := by
        have h := ((Real.continuousAt_rpow_const 0 (s / 2) (Or.inr (by linarith))).tendsto).mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        rw [Real.zero_rpow (by linarith : s / 2 ≠ 0)] at h
        have h2 := h.const_mul (Real.exp 1 * C)
        rw [mul_zero] at h2
        exact h2
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
      have ht0 : (0 : ℝ) < t := ht.1
      have hp : 0 < t ^ s := Real.rpow_pos_of_pos ht0 _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hp]
      have h1 := abs_thF0_le_log ht0 ht.2.le
      have h2 := hCb t ht0 ht.2.le
      have e : t ^ (-(s / 2)) * t ^ s = t ^ (s / 2) := by
        rw [← Real.rpow_add ht0]
        congr 1
        ring
      calc |thF0 t| * t ^ s ≤ Real.exp 1 * Eb t ^ 3 * t ^ s :=
            mul_le_mul_of_nonneg_right h1 hp.le
        _ ≤ Real.exp 1 * (C * t ^ (-(s / 2))) * t ^ s :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) hp.le
        _ = Real.exp 1 * C * t ^ (s / 2) := by rw [← e]; ring
    have hb : Tendsto (fun t : ℝ => thF0 t * t ^ s) (𝓝[<] τ) (𝓝 (thF0 τ * τ ^ s)) := by
      have hc : ContinuousAt (fun t : ℝ => thF0 t * t ^ s) τ :=
        (hdom_thF0.1.continuousAt (Ioi_mem_nhds hτ)).mul
          (Real.continuousAt_rpow_const τ s (Or.inl hτ.ne'))
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hτ hderiv hint ha hb
    rw [h, sub_zero]
  have hA_val : ∫ t in Ioc (0 : ℝ) τ, -(thF1 t * t ^ (s - 1)) = s * gamF s τ - thF0 τ * τ ^ s := by
    have hi1 : IntervalIntegrable (fun t : ℝ => thF1 t * t ^ (s - 1)) volume 0 τ := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hτ.le]
      exact iF1.mono_set Ioc_subset_Ioi_self
    have hi2 : IntervalIntegrable (fun t : ℝ => s * (thF0 t * t ^ (s - 1))) volume 0 τ := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hτ.le]
      exact (iF0.mono_set Ioc_subset_Ioi_self).const_mul s
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul] at hftc
    rw [integral_neg, ← intervalIntegral.integral_of_le hτ.le, gamF]
    linarith
  -- the integral on (τ, ∞)
  have hB_val : ∫ t in Ioi τ, τ ^ s * (-(thF1 t / t)) = τ ^ s * thF0 τ := by
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' (f := thF0) (f' := fun t => thF1 t / t)
      (a := τ) (fun x hx => hasDerivAt_thF0 (lt_of_lt_of_le hτ hx)) iB0 tendsto_thF0_atTop
    rw [integral_const_mul, integral_neg, h]
    ring
  rw [← Set.Ioc_union_Ioi_eq_Ioi hτ.le, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
    iAA iBB, setIntegral_congr_fun measurableSet_Ioc hA, setIntegral_congr_fun measurableSet_Ioi hB,
    hA_val, hB_val]
  ring

/-- `T(s) = ∫₀^∞ F(t)² t^{s-1} dt`. -/
noncomputable def TS (s : ℝ) : ℝ := ∫ t in Ioi (0 : ℝ), fB t ^ 2 * t ^ (s - 1)

/-- **The outer integral**: `∫₀^∞ G(τ) Γ(s, τ) dτ = T(s)` for `0 < s ≤ 1`. -/
theorem outer_min_integralF {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ∫ τ in Ioi (0 : ℝ), gF τ * gamF s τ = TS s := by
  have hs2 : s < 2 := by linarith
  obtain ⟨M, hM, hMb⟩ := abs_gamF_le_rpow hs0 hs2
  have i1 : IntegrableOn (fun τ : ℝ => thF1 τ / τ * gamF s τ) (Ioi 0) := by
    refine Integrable.mono' ((integrableOn_gF_rpow hs0).const_mul M)
      (((hdom_thF1.1.div continuousOn_id (fun τ hτ => (show (0 : ℝ) < τ from hτ).ne')).mul
        (continuousOn_gamF hs0 hs2)).aestronglyMeasurable measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi (fun τ hτ => ?_))
    have hτ0 : (0 : ℝ) < τ := hτ
    have e : |thF1 τ / τ| = |gF τ| := by
      unfold gF
      rw [neg_div, abs_neg]
    rw [Real.norm_eq_abs, abs_mul, e]
    calc |gF τ| * |gamF s τ| ≤ |gF τ| * (M * τ ^ (s / 2)) :=
          mul_le_mul_of_nonneg_left (hMb τ hτ0) (abs_nonneg _)
      _ = M * (|gF τ| * τ ^ (s / 2)) := by ring
  have i2 := integrableOn_thF0_sq_rpow hs0 hs2
  have hF0 : thF0 0 * gamF s 0 = 0 := by
    rw [gamF, intervalIntegral.integral_same, mul_zero]
  have hd : ∀ τ : ℝ, 0 < τ → HasDerivAt (fun x : ℝ => thF0 x * gamF s x)
      (thF1 τ / τ * gamF s τ + thF0 τ * (thF0 τ * τ ^ (s - 1))) τ := by
    intro τ hτ
    exact (hasDerivAt_thF0 hτ).mul (hasDerivAt_gamF hs0 hs2 hτ)
  -- `F Γ → 0` at `0+`
  have h0 : Tendsto (fun x : ℝ => thF0 x * gamF s x) (𝓝[>] 0) (𝓝 0) := by
    obtain ⟨C, hC, hCb⟩ := Eb_pow_le_rpow 3 (by linarith : (0 : ℝ) < s / 4)
    have hlim : Tendsto (fun x : ℝ => Real.exp 1 * C * M * x ^ (s / 4)) (𝓝[>] 0) (𝓝 0) := by
      have h := ((Real.continuousAt_rpow_const 0 (s / 4) (Or.inr (by linarith))).tendsto).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rw [Real.zero_rpow (by linarith : s / 4 ≠ 0)] at h
      have h2 := h.const_mul (Real.exp 1 * C * M)
      rw [mul_zero] at h2
      exact h2
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with x hx
    have hx0 : (0 : ℝ) < x := hx.1
    have hx1 : x ≤ 1 := hx.2.le
    have hE := one_le_Eb hx0 hx1
    rw [Real.norm_eq_abs, abs_mul]
    have a1 := abs_thF0_le_log hx0 hx1
    have a2 := hMb x hx0
    have a3 := hCb x hx0 hx1
    have e : x ^ (-(s / 4)) * x ^ (s / 2) = x ^ (s / 4) := by
      rw [← Real.rpow_add hx0]
      congr 1
      ring
    calc |thF0 x| * |gamF s x| ≤ (Real.exp 1 * Eb x ^ 3) * (M * x ^ (s / 2)) :=
          mul_le_mul a1 a2 (abs_nonneg _) (mul_nonneg (by positivity) (pow_nonneg (by linarith) 3))
      _ ≤ (Real.exp 1 * (C * x ^ (-(s / 4)))) * (M * x ^ (s / 2)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a3 (by positivity))
            (mul_nonneg hM (Real.rpow_pos_of_pos hx0 _).le)
      _ = Real.exp 1 * C * M * x ^ (s / 4) := by rw [← e]; ring
  -- `F Γ → 0` at `∞`
  have hinf : Tendsto (fun x : ℝ => thF0 x * gamF s x) atTop (𝓝 0) := by
    obtain ⟨_, CF, _, N, _, hN⟩ := hdom_thF0
    obtain ⟨T, _, hTb⟩ := abs_gamF_le_const hs0 hs2
    have hlim : Tendsto (fun x : ℝ => CF * T * (x ^ N * Real.exp (-x))) atTop (𝓝 0) := by
      have h := (tendsto_pow_mul_exp_neg_atTop_nhds_zero N).const_mul (CF * T)
      rw [mul_zero] at h
      exact h
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 : (0 : ℝ) < x := by linarith
    rw [Real.norm_eq_abs, abs_mul]
    have a1 := hN x hx
    have a2 : |gamF s x| ≤ T := hTb x hx0.le
    calc |thF0 x| * |gamF s x| ≤ (CF * x ^ N * Real.exp (-x)) * T :=
          mul_le_mul a1 a2 (abs_nonneg _) ((abs_nonneg _).trans a1)
      _ = CF * T * (x ^ N * Real.exp (-x)) := by ring
  have hz := integral_Ioi_deriv_eq_zero (F := fun x : ℝ => thF0 x * gamF s x)
    (F' := fun τ : ℝ => thF1 τ / τ * gamF s τ + thF0 τ * (thF0 τ * τ ^ (s - 1))) hF0 hd h0 hinf
    (i1.add i2)
  rw [integral_add i1 i2] at hz
  have hTS : TS s = ∫ τ in Ioi (0 : ℝ), thF0 τ * (thF0 τ * τ ^ (s - 1)) := by
    unfold TS
    refine setIntegral_congr_fun measurableSet_Ioi (fun τ _ => ?_)
    show fB τ ^ 2 * τ ^ (s - 1) = thF0 τ * (thF0 τ * τ ^ (s - 1))
    rw [thF0_eq_fB]
    ring
  have hG : ∫ τ in Ioi (0 : ℝ), gF τ * gamF s τ = -∫ τ in Ioi (0 : ℝ), thF1 τ / τ * gamF s τ := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi (fun τ _ => ?_)
    show (-thF1 τ / τ) * gamF s τ = -(thF1 τ / τ * gamF s τ)
    ring
  rw [hG, hTS]
  linarith

/-- **The `min^s` part**: `∫_τ ∫_t G(τ) G(t) min(τ,t)^s = s T(s)` for `0 < s ≤ 1`. -/
theorem fubini_minF {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ∫ τ in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), gF τ * gF t * min τ t ^ s = s * TS s := by
  have hin : EqOn (fun τ : ℝ => ∫ t in Ioi (0 : ℝ), gF τ * gF t * min τ t ^ s)
      (fun τ : ℝ => s * (gF τ * gamF s τ)) (Ioi 0) := by
    intro τ hτ
    have hτ0 : (0 : ℝ) < τ := hτ
    have e : (fun t : ℝ => gF τ * gF t * min τ t ^ s) = fun t : ℝ => gF τ * (gF t * min τ t ^ s) := by
      funext t
      ring
    show ∫ t in Ioi (0 : ℝ), gF τ * gF t * min τ t ^ s = s * (gF τ * gamF s τ)
    rw [e, integral_const_mul, inner_min_integralF hs0 hs1 hτ0]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hin, integral_const_mul, outer_min_integralF hs0 hs1]

end Tower.C6
