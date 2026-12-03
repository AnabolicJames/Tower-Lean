import Mathlib
import Tower.C6.DFay

/-!
# The Gram rung, step 13 (part 2): symmetry of `Π̃` and Lemma D′ at level 1

`PiT_comm`: `Π̃(A, x; B, y) = Π̃(B, y; A, x)`.  For a level-1 first factor (`H̃⁰_A = 2 H_A(0, ·) + κ⁰_A`) only the second factor
moves along the ray `y = b t`: `∂ₜ PiF0 (i+1) (j+1) (b t) n Z = 2π b sK (j+1) PiF0 (i+1) (j+2) (b t) n Z` (`hasDerivAt_PiF0_t`), and
for `x ∈ [x₀, 1 - x₀]`, `n ≥ i + 3`, `|PiF0 (i+1) (j+1) x n Z| ≤ (2 P0 + 2 |κ⁰| MH) (Z^n e^{-πZ} + e^π e^{-πZ})` (`abs_PiF0_le`, from
`abs_prod0_le` and `abs_powHq_le`), so the derivative passes under the integral (**`hasDerivAt_PiT0`**).
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

/-- `Π̃` is symmetric in its two factors. -/
theorem PiT_comm (A B : ℕ) (x y : ℝ) (n : ℕ) : PiT A B x y n = PiT B A y x n := by
  unfold PiT PiF
  congr 1
  ext Z
  ring

theorem PiF0_eq (A B : ℕ) (x : ℝ) (n : ℕ) (Z : ℝ) :
    PiF0 A B x n Z = 2 * (Z ^ n * Hq A 0 Z * Ht B x Z) + 2 * kap0 A * (Z ^ n * Hq B x Z) := by
  unfold PiF0 Ht0 Ht
  ring

/-- The uniform majorant of the level-1 completed product. -/
theorem abs_PiF0_le (i j n : ℕ) (hn : i + 3 ≤ n) {x0 x : ℝ} (hx0 : 0 < x0) (hxl : x0 ≤ x) (hxu : x ≤ 1 - x0)
    {Z : ℝ} (hZ : 0 < Z) :
    |PiF0 (i + 1) (j + 1) x n Z|
      ≤ (2 * P0 i j x0 + 2 * |kap0 (i + 1)| * MH j x0)
        * (Z ^ n * Real.exp (-(π * Z)) + Real.exp π * Real.exp (-(π * Z))) := by
  have h1 := abs_prod0_le i j n hn hx0 hxl hxu hZ
  have h2 := abs_powHq_le j n (by omega) hx0 hxl hxu hZ
  have e2 : |2 * (Z ^ n * Hq (i + 1) 0 Z * Ht (j + 1) x Z)| = 2 * |Z ^ n * Hq (i + 1) 0 Z * Ht (j + 1) x Z| := by
    rw [abs_mul, abs_two]
  have e3 : |2 * kap0 (i + 1) * (Z ^ n * Hq (j + 1) x Z)|
      = 2 * |kap0 (i + 1)| * |Z ^ n * Hq (j + 1) x Z| := by
    rw [abs_mul, abs_mul, abs_two]
  have h3 := abs_add_le (2 * (Z ^ n * Hq (i + 1) 0 Z * Ht (j + 1) x Z)) (2 * kap0 (i + 1) * (Z ^ n * Hq (j + 1) x Z))
  rw [e2, e3] at h3
  have hk : (0 : ℝ) ≤ 2 * |kap0 (i + 1)| := by positivity
  have h4 := mul_le_mul_of_nonneg_left h2 hk
  rw [PiF0_eq]
  linarith [h1, h3, h4]

theorem continuousOn_PiF0 (A B : ℕ) (y : ℝ) (n : ℕ) : ContinuousOn (PiF0 A B y n) (Ioi 0) := by
  have hA : ContinuousOn (fun Z => 2 * Hq A 0 Z + kap0 A) (Ioi 0) :=
    (continuousOn_const.mul (continuousOn_Hq A 0)).add continuousOn_const
  have hB : ContinuousOn (fun Z => 2 * Hq B y Z + kap B y) (Ioi 0) :=
    (continuousOn_const.mul (continuousOn_Hq B y)).add continuousOn_const
  show ContinuousOn (fun Z => Z ^ n * ((2 * Hq A 0 Z + kap0 A) * (2 * Hq B y Z + kap B y) - kap0 A * kap B y))
    (Ioi 0)
  exact (continuous_pow n).continuousOn.mul ((hA.mul hB).sub continuousOn_const)

/-- The `t`-derivative of the level-1 integrand along the ray `y = b t`. -/
theorem hasDerivAt_PiF0_t (i j n : ℕ) {b t Z : ℝ} (hb0 : 0 < b * t) (hb1 : b * t < 1) (hZ : 0 < Z) :
    HasDerivAt (fun t => PiF0 (i + 1) (j + 1) (b * t) n Z)
      (2 * π * (b * sK (j + 1) * PiF0 (i + 1) (j + 1 + 1) (b * t) n Z)) t := by
  have hB : HasDerivAt (fun t => Ht (j + 1) (b * t) Z)
      (sK (j + 1) * (2 * π) * Ht (j + 1 + 1) (b * t) Z * (b * 1)) t :=
    (hasDerivAt_Ht j hb0 hb1 hZ).comp t ((hasDerivAt_id' t).const_mul b)
  have hkB : HasDerivAt (fun t => kap (j + 1) (b * t))
      (sK (j + 1) * (2 * π) * kap (j + 1 + 1) (b * t) * (b * 1)) t :=
    (hasDerivAt_kap j hb0 hb1).comp t ((hasDerivAt_id' t).const_mul b)
  have h := ((hB.const_mul (Ht0 (i + 1) Z)).fun_sub (hkB.const_mul (kap0 (i + 1)))).const_mul (Z ^ n)
  have h' : HasDerivAt (fun t => PiF0 (i + 1) (j + 1) (b * t) n Z)
      (Z ^ n * (Ht0 (i + 1) Z * (sK (j + 1) * (2 * π) * Ht (j + 1 + 1) (b * t) Z * (b * 1))
        - kap0 (i + 1) * (sK (j + 1) * (2 * π) * kap (j + 1 + 1) (b * t) * (b * 1)))) t := h
  refine h'.congr_deriv ?_
  unfold PiF0
  ring

/-- **Lemma D′ at level 1**: for `b > 0`, `0 < b t₀ < 1`, `n ≥ i + 3`,
`d/dt Π̃₀(i+1; j+1, b t) = 2π b sK (j+1) Π̃₀(i+1; j+2, b t₀)`. -/
theorem hasDerivAt_PiT0 (i j n : ℕ) (hn : i + 3 ≤ n) {b t0 : ℝ} (hb : 0 < b) (hb0 : 0 < b * t0) (hb1 : b * t0 < 1) :
    HasDerivAt (fun t => PiT0 (i + 1) (j + 1) (b * t) n)
      (2 * π * (b * sK (j + 1) * PiT0 (i + 1) (j + 1 + 1) (b * t0) n)) t0 := by
  obtain ⟨c, hc, hc1, hc2⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ b * t0 ∧ c ≤ 1 - b * t0 :=
    ⟨min (b * t0) (1 - b * t0), lt_min hb0 (by linarith), min_le_left _ _, min_le_right _ _⟩
  have hbt1 : c / 2 < b * t0 := by linarith
  have hbt2 : b * t0 < 1 - c / 2 := by linarith
  have hx0 : 0 < c / 2 := by linarith
  obtain ⟨s, hs_def⟩ : ∃ s : Set ℝ, s = (fun t => b * t) ⁻¹' Ioo (c / 2) (1 - c / 2) := ⟨_, rfl⟩
  have hcb : Continuous fun t : ℝ => b * t := continuous_const.mul continuous_id'
  have hs : s ∈ 𝓝 t0 := by
    rw [hs_def]
    exact hcb.continuousAt.preimage_mem_nhds (Ioo_mem_nhds hbt1 hbt2)
  have hmem : ∀ t ∈ s, c / 2 < b * t ∧ b * t < 1 - c / 2 := by
    intro t ht
    rw [hs_def] at ht
    exact ⟨ht.1, ht.2⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 2 * π * (b * (2 * P0 i (j + 1) (c / 2) + 2 * |kap0 (i + 1)| * MH (j + 1) (c / 2))) :=
    ⟨_, rfl⟩
  have hbound_int := integrableOn_PiB M n
  have hF_meas : ∀ᶠ t in 𝓝 t0, AEStronglyMeasurable
      (fun Z => PiF0 (i + 1) (j + 1) (b * t) n Z) (volume.restrict (Ioi 0)) :=
    Eventually.of_forall (fun t =>
      (continuousOn_PiF0 (i + 1) (j + 1) (b * t) n).aestronglyMeasurable measurableSet_Ioi)
  have hF_int : Integrable (fun Z => PiF0 (i + 1) (j + 1) (b * t0) n Z) (volume.restrict (Ioi 0)) :=
    integrableOn_PiF0 i j n hn hb0 hb1
  have hF'_meas : AEStronglyMeasurable (fun Z => 2 * π * (b * sK (j + 1) * PiF0 (i + 1) (j + 1 + 1) (b * t0) n Z))
      (volume.restrict (Ioi 0)) := by
    have c3 := (continuousOn_const : ContinuousOn (fun _ : ℝ => b * sK (j + 1)) (Ioi 0)).mul
      (continuousOn_PiF0 (i + 1) (j + 1 + 1) (b * t0) n)
    have c5 := (continuousOn_const : ContinuousOn (fun _ : ℝ => 2 * π) (Ioi 0)).mul c3
    exact c5.aestronglyMeasurable measurableSet_Ioi
  have h_bound : ∀ᵐ Z ∂(volume.restrict (Ioi (0 : ℝ))), ∀ t ∈ s,
      ‖2 * π * (b * sK (j + 1) * PiF0 (i + 1) (j + 1 + 1) (b * t) n Z)‖
        ≤ M * (Z ^ n * Real.exp (-(π * Z)) + Real.exp π * Real.exp (-(π * Z))) := by
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall (fun Z hZ t ht => ?_))
    obtain ⟨h1, h2⟩ := hmem t ht
    have hB := abs_PiF0_le i (j + 1) n hn hx0 h1.le (by linarith) hZ
    have hpi : 0 < 2 * π := by positivity
    rw [Real.norm_eq_abs, hM, abs_mul, abs_of_pos hpi, abs_mul, abs_mul, abs_sK, abs_of_pos hb, mul_one]
    have hB' := mul_le_mul_of_nonneg_left hB hb.le
    have hB'' := mul_le_mul_of_nonneg_left hB' hpi.le
    calc 2 * π * (b * |PiF0 (i + 1) (j + 1 + 1) (b * t) n Z|)
        ≤ 2 * π * (b * ((2 * P0 i (j + 1) (c / 2) + 2 * |kap0 (i + 1)| * MH (j + 1) (c / 2))
          * (Z ^ n * Real.exp (-(π * Z)) + Real.exp π * Real.exp (-(π * Z))))) := hB''
      _ = 2 * π * (b * (2 * P0 i (j + 1) (c / 2) + 2 * |kap0 (i + 1)| * MH (j + 1) (c / 2)))
          * (Z ^ n * Real.exp (-(π * Z)) + Real.exp π * Real.exp (-(π * Z))) := by ring
  have h_diff : ∀ᵐ Z ∂(volume.restrict (Ioi (0 : ℝ))), ∀ t ∈ s,
      HasDerivAt (fun t => PiF0 (i + 1) (j + 1) (b * t) n Z)
        (2 * π * (b * sK (j + 1) * PiF0 (i + 1) (j + 1 + 1) (b * t) n Z)) t := by
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall (fun Z hZ t ht => ?_))
    obtain ⟨h1, h2⟩ := hmem t ht
    exact hasDerivAt_PiF0_t i j n (by linarith) (by linarith) hZ
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t Z => PiF0 (i + 1) (j + 1) (b * t) n Z)
    (F' := fun t Z => 2 * π * (b * sK (j + 1) * PiF0 (i + 1) (j + 1 + 1) (b * t) n Z))
    (μ := volume.restrict (Ioi 0)) (x₀ := t0)
    (bound := fun Z => M * (Z ^ n * Real.exp (-(π * Z)) + Real.exp π * Real.exp (-(π * Z))))
    hs hF_meas hF_int hF'_meas h_bound hbound_int h_diff
  refine key.2.congr_deriv ?_
  rw [integral_const_mul, integral_const_mul]
  rfl

end Tower.C6
