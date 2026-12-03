import Mathlib
import Tower.C6.RhoClosed

/-!
# The Gram rung, step 17: the log-type Mellin integrals as `x`-derivatives

`Mlg2 x = ∫₀^∞ Z H_2(x, Z) dZ` and `Mlg4 x = ∫₀^∞ Z³ H_4(x, Z) dZ` (`RhoClosed.lean`) are conditionally convergent as double series
(`Σ cos(2πmx)/m`), so they are reached through absolutely convergent ones: differentiation under the integral
(`hasDerivAt_mellinHq`, dominated by the single-letter majorant `abs_powHq_le` of `QTsplit.lean`) gives
`d/dx ∫ Z^n H_{j+1}(x) = sK (j+1) 2π ∫ Z^n H_{j+2}(x)`, and with `∫ Z H_1 = fS(2, ·)/24`, `∫ Z³ H_3 = fS(2, ·)/240`:

  **`hasDerivAt_fS_two`**: `d/dx fS(2, x) = 48π Mlg2 x`,  **`hasDerivAt_fS_two'`**: `d/dx fS(2, x) = 480π Mlg4 x`  on `(0, 1)`,

so **`Mlg4_eq`**: `Mlg4 x = Mlg2 x / 10`, and **`rhoT_closed2`**: on `(0, 1/3)`,
`ρ̃(t) = (13824/(5π)) (6t − 3/2) Mlg2(3t) + (50688/35) fS(2, 2t)/π² + (42624/35) fS(2, 3t)/π²`.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

/-- **Differentiation under the integral**: for `0 < x < 1` and `n ≥ 1`,
`d/dx ∫₀^∞ Z^n H_{j+1}(x, Z) dZ = sK (j+1) · 2π · ∫₀^∞ Z^n H_{j+2}(x, Z) dZ`. -/
theorem hasDerivAt_mellinHq (j n : ℕ) (hn : 1 ≤ n) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (fun x => ∫ Z in Ioi (0 : ℝ), Z ^ n * Hq (j + 1) x Z)
      (sK (j + 1) * (2 * π) * ∫ Z in Ioi (0 : ℝ), Z ^ n * Hq (j + 1 + 1) x Z) x := by
  obtain ⟨c, hc, hc1, hc2⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ x ∧ c ≤ 1 - x :=
    ⟨min x (1 - x), lt_min hx0 (by linarith), min_le_left _ _, min_le_right _ _⟩
  have hl : c / 2 < x := by linarith
  have hu : x < 1 - c / 2 := by linarith
  have hc2' : 0 < c / 2 := by linarith
  have hs : Ioo (c / 2) (1 - c / 2) ∈ 𝓝 x := Ioo_mem_nhds hl hu
  have hpi : 0 < 2 * π := by positivity
  have hF_meas : ∀ᶠ t in 𝓝 x, AEStronglyMeasurable (fun Z => Z ^ n * Hq (j + 1) t Z) (volume.restrict (Ioi 0)) :=
    Eventually.of_forall (fun t =>
      ((continuous_pow n).continuousOn.mul (continuousOn_Hq (j + 1) t)).aestronglyMeasurable measurableSet_Ioi)
  have hF_int : Integrable (fun Z => Z ^ n * Hq (j + 1) x Z) (volume.restrict (Ioi 0)) :=
    integrableOn_powHq j n hn hx0 hx1
  have hF'_meas : AEStronglyMeasurable (fun Z => sK (j + 1) * (2 * π) * (Z ^ n * Hq (j + 1 + 1) x Z))
      (volume.restrict (Ioi 0)) :=
    ((continuousOn_const (c := sK (j + 1) * (2 * π))).mul
      ((continuous_pow n).continuousOn.mul (continuousOn_Hq (j + 1 + 1) x))).aestronglyMeasurable measurableSet_Ioi
  have h_bound : ∀ᵐ Z ∂(volume.restrict (Ioi (0 : ℝ))), ∀ t ∈ Ioo (c / 2) (1 - c / 2),
      ‖sK (j + 1) * (2 * π) * (Z ^ n * Hq (j + 1 + 1) t Z)‖
        ≤ 2 * π * MH (j + 1) (c / 2) * (Z ^ n * Real.exp (-(π * Z)) + Real.exp π * Real.exp (-(π * Z))) := by
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall (fun Z hZ t ht => ?_))
    have hb := abs_powHq_le (j + 1) n hn hc2' ht.1.le ht.2.le (Z := Z) hZ
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_sK, one_mul, abs_of_pos hpi, mul_assoc (2 * π) (MH (j + 1) (c / 2))]
    exact mul_le_mul_of_nonneg_left hb hpi.le
  have hbound_int := integrableOn_PiB (2 * π * MH (j + 1) (c / 2)) n
  have h_diff : ∀ᵐ Z ∂(volume.restrict (Ioi (0 : ℝ))), ∀ t ∈ Ioo (c / 2) (1 - c / 2),
      HasDerivAt (fun t => Z ^ n * Hq (j + 1) t Z) (sK (j + 1) * (2 * π) * (Z ^ n * Hq (j + 1 + 1) t Z)) t := by
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall (fun Z hZ t _ => ?_))
    have hd := (hasDerivAt_Hq_x j hZ t).const_mul (Z ^ n)
    refine hd.congr_deriv ?_
    ring
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t Z => Z ^ n * Hq (j + 1) t Z) (F' := fun t Z => sK (j + 1) * (2 * π) * (Z ^ n * Hq (j + 1 + 1) t Z))
    (μ := volume.restrict (Ioi 0)) (x₀ := x)
    (bound := fun Z => 2 * π * MH (j + 1) (c / 2) * (Z ^ n * Real.exp (-(π * Z)) + Real.exp π * Real.exp (-(π * Z))))
    hs hF_meas hF_int hF'_meas h_bound hbound_int h_diff
  refine key.2.congr_deriv ?_
  exact integral_const_mul (sK (j + 1) * (2 * π)) (fun Z => Z ^ n * Hq (j + 1 + 1) x Z)

/-- `∫₀^∞ Z³ H_3(x, Z) dZ = fS(2, x)/240`. -/
theorem IH_3_3 {x : ℝ} : ∫ Z in Ioi (0 : ℝ), Z ^ 3 * Hq 3 x Z = fS 2 x / 240 := by
  rw [mellin_Hq_odd (L := 3) (n := 3) (k := 2) (by decide) (by norm_num) (by norm_num) (by norm_num),
    show (3 + 1 : ℕ) = 4 from rfl, zr_four]
  have hf : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [hf]
  first | (field_simp; done) | (field_simp; ring1)

/-- **`d/dx fS(2, x) = 48π Mlg2 x`** on `(0, 1)`. -/
theorem hasDerivAt_fS_two {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : HasDerivAt (fS 2) (48 * π * Mlg2 x) x := by
  have h : HasDerivAt (fun x => ∫ Z in Ioi (0 : ℝ), Z ^ 1 * Hq 1 x Z)
      (sK 1 * (2 * π) * ∫ Z in Ioi (0 : ℝ), Z ^ 1 * Hq 2 x Z) x :=
    hasDerivAt_mellinHq 0 1 le_rfl hx0 hx1
  rw [sK_of_odd (K := 1) (by decide)] at h
  have h2 := h.const_mul 24
  refine (h2.congr_of_eventuallyEq (Eventually.of_forall (fun y => ?_))).congr_deriv ?_
  · show fS 2 y = 24 * ∫ Z in Ioi (0 : ℝ), Z ^ 1 * Hq 1 y Z
    rw [IH_1_1]
    ring
  · unfold Mlg2
    ring

/-- **`d/dx fS(2, x) = 480π Mlg4 x`** on `(0, 1)`. -/
theorem hasDerivAt_fS_two' {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : HasDerivAt (fS 2) (480 * π * Mlg4 x) x := by
  have h : HasDerivAt (fun x => ∫ Z in Ioi (0 : ℝ), Z ^ 3 * Hq 3 x Z)
      (sK 3 * (2 * π) * ∫ Z in Ioi (0 : ℝ), Z ^ 3 * Hq 4 x Z) x :=
    hasDerivAt_mellinHq 2 3 (by norm_num) hx0 hx1
  rw [sK_of_odd (K := 3) (by decide)] at h
  have h2 := h.const_mul 240
  refine (h2.congr_of_eventuallyEq (Eventually.of_forall (fun y => ?_))).congr_deriv ?_
  · show fS 2 y = 240 * ∫ Z in Ioi (0 : ℝ), Z ^ 3 * Hq 3 y Z
    rw [IH_3_3]
    ring
  · unfold Mlg4
    ring

/-- **`Mlg4 = Mlg2/10`** on `(0, 1)`. -/
theorem Mlg4_eq {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : Mlg4 x = Mlg2 x / 10 := by
  have h := (hasDerivAt_fS_two hx0 hx1).unique (hasDerivAt_fS_two' hx0 hx1)
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have h' : π * (480 * Mlg4 x - 48 * Mlg2 x) = 0 := by linarith [h]
  rcases mul_eq_zero.mp h' with h0 | h0
  · exact absurd h0 hpi
  · linarith

/-- **`ρ̃` in closed form** on `(0, 1/3)`, with the single log-type integral `Mlg2`. -/
theorem rhoT_closed2 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    rhoT t = 13824 / (5 * π) * (6 * t - 3 / 2) * Mlg2 (3 * t) + 50688 / 35 * fS 2 (2 * t) / π ^ 2
      + 42624 / 35 * fS 2 (3 * t) / π ^ 2 := by
  rw [rhoT_closed ht0 ht1, Mlg4_eq (x := 3 * t) (by linarith) (by linarith)]
  ring

end Tower.C6
