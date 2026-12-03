import Mathlib
import Tower.C6.HSmall

/-!
# The Gram rung, step 10 (part 4): Lemma D′, the derivative of the completed products along rays

On `(0, 1)` the completed letters obey `∂ₓ H̃_K = sK K · 2π · H̃_{K+1}` (`hasDerivAt_Ht`), so along the ray
`(x, y) = (a t, b t)` the integrand of `Π̃(A, at; B, bt)` has the `t`-derivative
`2π (a sK A · [A+1, B] + b sK B · [A, B+1])` (`hasDerivAt_PiF_t`; the `κκ` subtraction obeys the same rule).
The majorant of `abs_PiF_le` is uniform for `t` near `t₀`, so the derivative passes under the integral
(**`hasDerivAt_PiT`**, by `hasDerivAt_integral_of_dominated_loc_of_deriv_le`).
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

theorem abs_sK (K : ℕ) : |sK K| = 1 := by
  rcases mul_self_eq_one_iff.mp (sK_mul_self K) with h | h
  · rw [h, abs_one]
  · rw [h, abs_neg, abs_one]

/-- `∂ₓ H̃_{j+1} = sK (j+1) · 2π · H̃_{j+2}` on `(0, 1)`. -/
theorem hasDerivAt_Ht (j : ℕ) {x Z : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hZ : 0 < Z) :
    HasDerivAt (fun x => Ht (j + 1) x Z) (sK (j + 1) * (2 * π) * Ht (j + 1 + 1) x Z) x := by
  have h := ((hasDerivAt_Hq_x j hZ x).const_mul 2).fun_add (hasDerivAt_kap j hx0 hx1)
  refine h.congr_deriv ?_
  unfold Ht
  ring

/-- The derivative integrand of Lemma D′. -/
noncomputable def PiFd (i j : ℕ) (a b : ℝ) (m : ℕ) (t Z : ℝ) : ℝ :=
  2 * π * (a * sK (i + 1) * PiF (i + 1 + 1) (j + 1) (a * t) (b * t) (m + 2) Z
    + b * sK (j + 1) * PiF (i + 1) (j + 1 + 1) (a * t) (b * t) (m + 2) Z)

/-- The `t`-derivative of the integrand along the ray `(a t, b t)`. -/
theorem hasDerivAt_PiF_t (i j m : ℕ) {a b t Z : ℝ} (ha0 : 0 < a * t) (ha1 : a * t < 1) (hb0 : 0 < b * t)
    (hb1 : b * t < 1) (hZ : 0 < Z) :
    HasDerivAt (fun t => PiF (i + 1) (j + 1) (a * t) (b * t) (m + 2) Z) (PiFd i j a b m t Z) t := by
  have hA : HasDerivAt (fun t => Ht (i + 1) (a * t) Z)
      (sK (i + 1) * (2 * π) * Ht (i + 1 + 1) (a * t) Z * (a * 1)) t :=
    (hasDerivAt_Ht i ha0 ha1 hZ).comp t ((hasDerivAt_id' t).const_mul a)
  have hB : HasDerivAt (fun t => Ht (j + 1) (b * t) Z)
      (sK (j + 1) * (2 * π) * Ht (j + 1 + 1) (b * t) Z * (b * 1)) t :=
    (hasDerivAt_Ht j hb0 hb1 hZ).comp t ((hasDerivAt_id' t).const_mul b)
  have hkA : HasDerivAt (fun t => kap (i + 1) (a * t))
      (sK (i + 1) * (2 * π) * kap (i + 1 + 1) (a * t) * (a * 1)) t :=
    (hasDerivAt_kap i ha0 ha1).comp t ((hasDerivAt_id' t).const_mul a)
  have hkB : HasDerivAt (fun t => kap (j + 1) (b * t))
      (sK (j + 1) * (2 * π) * kap (j + 1 + 1) (b * t) * (b * 1)) t :=
    (hasDerivAt_kap j hb0 hb1).comp t ((hasDerivAt_id' t).const_mul b)
  have h := ((hA.fun_mul hB).fun_sub (hkA.fun_mul hkB)).const_mul (Z ^ (m + 2))
  have h' : HasDerivAt (fun t => PiF (i + 1) (j + 1) (a * t) (b * t) (m + 2) Z)
      (Z ^ (m + 2) * (sK (i + 1) * (2 * π) * Ht (i + 1 + 1) (a * t) Z * (a * 1) * Ht (j + 1) (b * t) Z
        + Ht (i + 1) (a * t) Z * (sK (j + 1) * (2 * π) * Ht (j + 1 + 1) (b * t) Z * (b * 1))
        - (sK (i + 1) * (2 * π) * kap (i + 1 + 1) (a * t) * (a * 1) * kap (j + 1) (b * t)
          + kap (i + 1) (a * t) * (sK (j + 1) * (2 * π) * kap (j + 1 + 1) (b * t) * (b * 1))))) t := h
  refine h'.congr_deriv ?_
  unfold PiFd PiF
  ring

/-- **Lemma D′**: for `a, b > 0` and `0 < a t₀, b t₀ < 1`,
`d/dt Π̃(i+1, a t; j+1, b t) = 2π (a sK (i+1) Π̃(i+2, a t; j+1, b t) + b sK (j+1) Π̃(i+1, a t; j+2, b t))`. -/
theorem hasDerivAt_PiT (i j m : ℕ) {a b t0 : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ha0 : 0 < a * t0) (ha1 : a * t0 < 1) (hb0 : 0 < b * t0) (hb1 : b * t0 < 1) :
    HasDerivAt (fun t => PiT (i + 1) (j + 1) (a * t) (b * t) (m + 2))
      (2 * π * (a * sK (i + 1) * PiT (i + 1 + 1) (j + 1) (a * t0) (b * t0) (m + 2)
        + b * sK (j + 1) * PiT (i + 1) (j + 1 + 1) (a * t0) (b * t0) (m + 2))) t0 := by
  -- the neighbourhood: a t, b t stay in (c/2, 1 - c/2)
  obtain ⟨c, hc, hc1, hc2, hc3, hc4⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ a * t0 ∧ c ≤ 1 - a * t0 ∧ c ≤ b * t0 ∧ c ≤ 1 - b * t0 :=
    ⟨min (min (a * t0) (1 - a * t0)) (min (b * t0) (1 - b * t0)),
      lt_min (lt_min ha0 (by linarith)) (lt_min hb0 (by linarith)),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hat1 : c / 2 < a * t0 := by linarith
  have hat2 : a * t0 < 1 - c / 2 := by linarith
  have hbt1 : c / 2 < b * t0 := by linarith
  have hbt2 : b * t0 < 1 - c / 2 := by linarith
  set s : Set ℝ := (fun t => a * t) ⁻¹' Ioo (c / 2) (1 - c / 2) ∩ (fun t => b * t) ⁻¹' Ioo (c / 2) (1 - c / 2)
    with hs_def
  have hs : s ∈ 𝓝 t0 :=
    inter_mem ((continuous_mul_left a).continuousAt.preimage_mem_nhds (Ioo_mem_nhds hat1 hat2))
      ((continuous_mul_left b).continuousAt.preimage_mem_nhds (Ioo_mem_nhds hbt1 hbt2))
  have hmem : ∀ t ∈ s, c / 2 < a * t ∧ a * t < 1 - c / 2 ∧ c / 2 < b * t ∧ b * t < 1 - c / 2 := by
    intro t ht
    rw [hs_def] at ht
    exact ⟨ht.1.1, ht.1.2, ht.2.1, ht.2.2⟩
  have hx0 : 0 < c / 2 := by linarith
  -- the majorant
  set M : ℝ := 2 * π * (a * PM (i + 1) j (c / 2) + b * PM i (j + 1) (c / 2)) with hM
  have hbound_int := integrableOn_PiB M (m + 2)
  have hF_meas : ∀ᶠ t in 𝓝 t0, AEStronglyMeasurable
      (fun Z => PiF (i + 1) (j + 1) (a * t) (b * t) (m + 2) Z) (volume.restrict (Ioi 0)) :=
    Eventually.of_forall (fun t => (continuousOn_PiF _ _ _ _ _).aestronglyMeasurable measurableSet_Ioi)
  have hF_int : Integrable (fun Z => PiF (i + 1) (j + 1) (a * t0) (b * t0) (m + 2) Z) (volume.restrict (Ioi 0)) :=
    integrableOn_PiF i j m ha0 ha1 hb0 hb1
  have hcd : ContinuousOn (fun Z => PiFd i j a b m t0 Z) (Ioi 0) := by
    unfold PiFd
    exact continuousOn_const.mul ((continuousOn_const.mul (continuousOn_PiF _ _ _ _ _)).add
      (continuousOn_const.mul (continuousOn_PiF _ _ _ _ _)))
  have hF'_meas : AEStronglyMeasurable (fun Z => PiFd i j a b m t0 Z) (volume.restrict (Ioi 0)) :=
    hcd.aestronglyMeasurable measurableSet_Ioi
  have h_bound : ∀ᵐ Z ∂(volume.restrict (Ioi (0 : ℝ))), ∀ t ∈ s,
      ‖PiFd i j a b m t Z‖ ≤ M * (Z ^ (m + 2) * Real.exp (-(π * Z)) + Real.exp π * Real.exp (-(π * Z))) := by
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall (fun Z hZ t ht => ?_))
    have hZ0 : 0 < Z := hZ
    obtain ⟨h1, h2, h3, h4⟩ := hmem t ht
    have e1 := abs_PiF_le (i + 1) j hx0 h1.le (by linarith) h3.le (by linarith) m hZ0
    have e2 := abs_PiF_le i (j + 1) hx0 h1.le (by linarith) h3.le (by linarith) m hZ0
    have hS0 : 0 ≤ Z ^ (m + 2) * Real.exp (-(π * Z)) + Real.exp π * Real.exp (-(π * Z)) :=
      add_nonneg (mul_nonneg (pow_nonneg hZ0.le _) (Real.exp_pos _).le)
        (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    have hpi : 0 < 2 * π := by positivity
    rw [Real.norm_eq_abs]
    unfold PiFd
    rw [abs_mul, abs_of_pos hpi]
    have t1 : |a * sK (i + 1) * PiF (i + 1 + 1) (j + 1) (a * t) (b * t) (m + 2) Z|
        = a * |PiF (i + 1 + 1) (j + 1) (a * t) (b * t) (m + 2) Z| := by
      rw [abs_mul, abs_mul, abs_sK, abs_of_pos ha, mul_one]
    have t2 : |b * sK (j + 1) * PiF (i + 1) (j + 1 + 1) (a * t) (b * t) (m + 2) Z|
        = b * |PiF (i + 1) (j + 1 + 1) (a * t) (b * t) (m + 2) Z| := by
      rw [abs_mul, abs_mul, abs_sK, abs_of_pos hb, mul_one]
    have t3 := abs_add_le (a * sK (i + 1) * PiF (i + 1 + 1) (j + 1) (a * t) (b * t) (m + 2) Z)
      (b * sK (j + 1) * PiF (i + 1) (j + 1 + 1) (a * t) (b * t) (m + 2) Z)
    rw [t1, t2] at t3
    have t4 := mul_le_mul_of_nonneg_left e1 ha.le
    have t5 := mul_le_mul_of_nonneg_left e2 hb.le
    have t6 : |a * sK (i + 1) * PiF (i + 1 + 1) (j + 1) (a * t) (b * t) (m + 2) Z
        + b * sK (j + 1) * PiF (i + 1) (j + 1 + 1) (a * t) (b * t) (m + 2) Z|
        ≤ (a * PM (i + 1) j (c / 2) + b * PM i (j + 1) (c / 2))
          * (Z ^ (m + 2) * Real.exp (-(π * Z)) + Real.exp π * Real.exp (-(π * Z))) := by
      nlinarith [t3, t4, t5]
    have t7 := mul_le_mul_of_nonneg_left t6 hpi.le
    rw [hM]
    linarith [t7]
  have h_diff : ∀ᵐ Z ∂(volume.restrict (Ioi (0 : ℝ))), ∀ t ∈ s,
      HasDerivAt (fun t => PiF (i + 1) (j + 1) (a * t) (b * t) (m + 2) Z) (PiFd i j a b m t Z) t := by
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall (fun Z hZ t ht => ?_))
    obtain ⟨h1, h2, h3, h4⟩ := hmem t ht
    exact hasDerivAt_PiF_t i j m (by linarith) (by linarith) (by linarith) (by linarith) hZ
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t Z => PiF (i + 1) (j + 1) (a * t) (b * t) (m + 2) Z) (F' := fun t Z => PiFd i j a b m t Z)
    (μ := volume.restrict (Ioi 0)) (x₀ := t0)
    (bound := fun Z => M * (Z ^ (m + 2) * Real.exp (-(π * Z)) + Real.exp π * Real.exp (-(π * Z))))
    hs hF_meas hF_int hF'_meas h_bound hbound_int h_diff
  have hI1 := integrableOn_PiF (i + 1) j m ha0 ha1 hb0 hb1
  have hI2 := integrableOn_PiF i (j + 1) m ha0 ha1 hb0 hb1
  have hval : ∫ Z in Ioi (0 : ℝ), PiFd i j a b m t0 Z
      = 2 * π * (a * sK (i + 1) * PiT (i + 1 + 1) (j + 1) (a * t0) (b * t0) (m + 2)
        + b * sK (j + 1) * PiT (i + 1) (j + 1 + 1) (a * t0) (b * t0) (m + 2)) := by
    unfold PiFd
    rw [integral_const_mul, integral_add (Integrable.const_mul hI1 (a * sK (i + 1)))
      (Integrable.const_mul hI2 (b * sK (j + 1))), integral_const_mul, integral_const_mul]
    rfl
  exact key.2.congr_deriv hval

end Tower.C6
