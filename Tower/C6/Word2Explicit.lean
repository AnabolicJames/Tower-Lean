import Mathlib
import Tower.C6.Word2Pieces

/-!
# Wave C6-L122: word 2, part 6 — the explicit Bose part

The fL side of the anchor, word 2 (design v3, A5).  The `Z`-integral of `Mstar_w2` splits into five integrable pieces; the two
Bose pieces become, after `V = εZ` (**`integral_q1`**, **`integral_q3`**), `ε⁻³∫_ε^∞ V²F̃₃` and `ε⁻¹∫_ε^∞ g₃` with
`g₃ = V²S(c₅ + a₅V⁴/(4ε⁴) - F̃₃)`; `∫₀^∞ g₃ = c₅M₃ + a₅ε⁻⁴M₇/4 - J(2,3)` (**`integral_g3w`**); the `∫₀^ε` parts are
`O(ε³)` and `O(ε²)` (**`abs_small1`**, **`abs_small3`**).  `Mexp2` is the explicit part of `M*(lO₃·rp lO₅, 0)`.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

/-- The explicit part of `M*(lO₃·rp lO₅, 0)` at `x = 1 - ε`. -/
noncomputable def Mexp2 (ε : ℝ) : ℝ :=
  -a3w (1 - ε) * ε⁻¹ ^ 3 * (Fbt 6 0 / 3)
    - ε⁻¹ * (cz5 (1 - ε) * Fbt 2 0 + a5w (1 - ε) / 4 * ε⁻¹ ^ 4 * Fbt 6 0 - Jb 2 3)
    + a3w (1 - ε) * (a5w (1 - ε) / 4 / (-7) + cz5 (1 - ε) / (-3))

/-- The Bose integrand of the third piece. -/
noncomputable def g3w (ε V : ℝ) : ℝ :=
  V ^ 2 * Sb V * (cz5 (1 - ε) + a5w (1 - ε) / 4 * ε⁻¹ ^ 4 * V ^ 4 - Fbt 3 V)

theorem integrableOn_g3w (ε : ℝ) : IntegrableOn (g3w ε) (Ioi 0) := by
  have h2 := integrableOn_pow_mul_Sb 2 (by norm_num)
  have h6 := integrableOn_pow_mul_Sb 6 (by norm_num)
  have hJ := integrableOn_Jb 2 3 (by norm_num) (by norm_num)
  have h : IntegrableOn (fun V => cz5 (1 - ε) * (V ^ 2 * Sb V) + a5w (1 - ε) / 4 * ε⁻¹ ^ 4 * (V ^ 6 * Sb V)
      - V ^ 2 * Sb V * Fbt 3 V) (Ioi 0) :=
    ((h2.const_mul (cz5 (1 - ε))).add (h6.const_mul (a5w (1 - ε) / 4 * ε⁻¹ ^ 4))).sub hJ
  refine h.congr_fun (fun V _ => ?_) measurableSet_Ioi
  show cz5 (1 - ε) * (V ^ 2 * Sb V) + a5w (1 - ε) / 4 * ε⁻¹ ^ 4 * (V ^ 6 * Sb V) - V ^ 2 * Sb V * Fbt 3 V
    = g3w ε V
  unfold g3w
  ring

theorem integral_g3w (ε : ℝ) :
    ∫ V in Ioi (0 : ℝ), g3w ε V = cz5 (1 - ε) * Fbt 2 0 + a5w (1 - ε) / 4 * ε⁻¹ ^ 4 * Fbt 6 0 - Jb 2 3 := by
  have h2 := integrableOn_pow_mul_Sb 2 (by norm_num)
  have h6 := integrableOn_pow_mul_Sb 6 (by norm_num)
  have hJ := integrableOn_Jb 2 3 (by norm_num) (by norm_num)
  have h2c : IntegrableOn (fun V => cz5 (1 - ε) * (V ^ 2 * Sb V)) (Ioi 0) := h2.const_mul _
  have h6c : IntegrableOn (fun V => a5w (1 - ε) / 4 * ε⁻¹ ^ 4 * (V ^ 6 * Sb V)) (Ioi 0) := h6.const_mul _
  have h26 : IntegrableOn (fun V => cz5 (1 - ε) * (V ^ 2 * Sb V) + a5w (1 - ε) / 4 * ε⁻¹ ^ 4 * (V ^ 6 * Sb V))
      (Ioi 0) := h2c.add h6c
  have e : ∫ V in Ioi (0 : ℝ), g3w ε V = ∫ V in Ioi (0 : ℝ), (cz5 (1 - ε) * (V ^ 2 * Sb V)
      + a5w (1 - ε) / 4 * ε⁻¹ ^ 4 * (V ^ 6 * Sb V) - V ^ 2 * Sb V * Fbt 3 V) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun V _ => ?_)
    unfold g3w
    ring
  rw [e, integral_sub h26 hJ, integral_add h2c h6c, integral_const_mul, integral_const_mul]
  rfl

/-- `∫₀^ε V²F̃₃ = O(ε³)`. -/
theorem abs_small1 {ε : ℝ} (hε : 0 < ε) :
    |∫ V in Ioc (0 : ℝ) ε, V ^ 2 * Fbt 3 V| ≤ Fbt 3 0 * (ε ^ 3 / 3) := by
  have hg : IntegrableOn (fun V : ℝ => Fbt 3 0 * V ^ 2) (Ioc 0 ε) :=
    (by fun_prop : Continuous (fun V : ℝ => Fbt 3 0 * V ^ 2)).integrableOn_Ioc
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hg (ae_restrict_of_forall_mem measurableSet_Ioc (fun V hV => ?_))).trans
    (le_of_eq ?_)
  · have hV0 : 0 < V := hV.1
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hV0.le 2), abs_of_nonneg (Fbt_nonneg 3 hV0.le)]
    calc V ^ 2 * Fbt 3 V ≤ V ^ 2 * Fbt 3 0 := mul_le_mul_of_nonneg_left (Fbt_le 3 (by norm_num) hV0.le)
          (pow_nonneg hV0.le 2)
      _ = Fbt 3 0 * V ^ 2 := by ring
  · rw [integral_const_mul, ← intervalIntegral.integral_of_le hε.le, integral_pow]
    push_cast
    ring

/-- `∫₀^ε g₃ = O(ε²)`. -/
theorem abs_small3 {ε : ℝ} (hε : 0 < ε) :
    |∫ V in Ioc (0 : ℝ) ε, g3w ε V|
      ≤ (|cz5 (1 - ε)| + Fbt 3 0) * (ε ^ 2 / (4 * π)) + |a5w (1 - ε) / 4 * ε⁻¹ ^ 4| * (ε ^ 6 / (12 * π)) := by
  have hpi := Real.pi_pos
  obtain ⟨A, hA⟩ : ∃ A, A = |cz5 (1 - ε)| + Fbt 3 0 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = |a5w (1 - ε) / 4 * ε⁻¹ ^ 4| := ⟨_, rfl⟩
  rw [← hA, ← hB]
  have hA0 : 0 ≤ A := by rw [hA]; have := Fbt_nonneg 3 (le_refl (0 : ℝ)); positivity
  have hB0 : 0 ≤ B := by rw [hB]; exact abs_nonneg _
  have hg : IntegrableOn (fun V : ℝ => A / (2 * π) * V ^ 1 + B / (2 * π) * V ^ 5) (Ioc 0 ε) :=
    (by fun_prop : Continuous (fun V : ℝ => A / (2 * π) * V ^ 1 + B / (2 * π) * V ^ 5)).integrableOn_Ioc
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hg (ae_restrict_of_forall_mem measurableSet_Ioc (fun V hV => ?_))).trans
    (le_of_eq ?_)
  · have hV0 : 0 < V := hV.1
    have hS := Sb_le hV0
    have hS0 := (Sb_pos hV0).le
    have hF0 := Fbt_nonneg 3 hV0.le
    have hF1 := Fbt_le 3 (by norm_num) hV0.le
    have hbr : |cz5 (1 - ε) + a5w (1 - ε) / 4 * ε⁻¹ ^ 4 * V ^ 4 - Fbt 3 V| ≤ A + B * V ^ 4 := by
      have h1 := abs_sub (cz5 (1 - ε) + a5w (1 - ε) / 4 * ε⁻¹ ^ 4 * V ^ 4) (Fbt 3 V)
      have h2 := abs_add_le (cz5 (1 - ε)) (a5w (1 - ε) / 4 * ε⁻¹ ^ 4 * V ^ 4)
      have h3 : |a5w (1 - ε) / 4 * ε⁻¹ ^ 4 * V ^ 4| = B * V ^ 4 := by
        rw [hB, abs_mul, abs_of_nonneg (pow_nonneg hV0.le 4)]
      have h4 : |Fbt 3 V| = Fbt 3 V := abs_of_nonneg hF0
      rw [hA]
      linarith [h1, h2, h3, h4, hF1]
    have hV2S : V ^ 2 * Sb V ≤ V / (2 * π) := by
      calc V ^ 2 * Sb V ≤ V ^ 2 * (1 / (2 * π * V)) := mul_le_mul_of_nonneg_left hS (pow_nonneg hV0.le 2)
        _ = V / (2 * π) := by
            have hVinv : V * V⁻¹ = 1 := mul_inv_cancel₀ hV0.ne'
            linear_combination (V * (2 * π)⁻¹) * hVinv
    unfold g3w
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (pow_nonneg hV0.le 2) hS0)]
    calc V ^ 2 * Sb V * |cz5 (1 - ε) + a5w (1 - ε) / 4 * ε⁻¹ ^ 4 * V ^ 4 - Fbt 3 V|
        ≤ V / (2 * π) * (A + B * V ^ 4) :=
          mul_le_mul hV2S hbr (abs_nonneg _) (by positivity)
      _ = A / (2 * π) * V ^ 1 + B / (2 * π) * V ^ 5 := by ring
  · have i1 : IntervalIntegrable (fun V : ℝ => A / (2 * π) * V ^ 1) volume 0 ε :=
      ((continuous_pow 1).const_mul _).intervalIntegrable _ _
    have i5 : IntervalIntegrable (fun V : ℝ => B / (2 * π) * V ^ 5) volume 0 ε :=
      ((continuous_pow 5).const_mul _).intervalIntegrable _ _
    rw [← intervalIntegral.integral_of_le hε.le, intervalIntegral.integral_add i1 i5,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow, integral_pow]
    push_cast
    ring

/-- `∫₁^∞ Z² F̃₃(εZ) dZ = ε⁻³ ∫_ε^∞ V² F̃₃`. -/
theorem integral_q1 {ε : ℝ} (hε : 0 < ε) :
    ∫ Z in Ioi (1 : ℝ), Z ^ 2 * Fbt 3 (ε * Z) = ε⁻¹ ^ 3 * ∫ V in Ioi ε, V ^ 2 * Fbt 3 V := by
  have h := integral_comp_mul_left_Ioi (fun V : ℝ => V ^ 2 * Fbt 3 V) 1 hε
  rw [mul_one, smul_eq_mul] at h
  have hinv : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε.ne'
  have e : ∀ Z : ℝ, Z ^ 2 * Fbt 3 (ε * Z) = ε⁻¹ ^ 2 * ((ε * Z) ^ 2 * Fbt 3 (ε * Z)) := fun Z => by
    linear_combination (-(Z ^ 2 * Fbt 3 (ε * Z) * (ε * ε⁻¹ + 1))) * hinv
  simp_rw [e]
  rw [integral_const_mul, h]
  ring

theorem integrableOn_q1 {ε : ℝ} (hε : 0 < ε) : IntegrableOn (fun Z => Z ^ 2 * Fbt 3 (ε * Z)) (Ioi 1) := by
  have h := (integrableOn_Ioi_comp_mul_left_iff (fun V : ℝ => V ^ 2 * Fbt 3 V) 1 hε).mpr
    ((integrableOn_pow_mul_Fbt 2 3 (by norm_num)).mono_set (Ioi_subset_Ioi (by positivity)))
  have hinv : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε.ne'
  have h2 : IntegrableOn (fun Z : ℝ => ε⁻¹ ^ 2 * ((ε * Z) ^ 2 * Fbt 3 (ε * Z))) (Ioi 1) := h.const_mul _
  refine h2.congr_fun (fun Z _ => ?_) measurableSet_Ioi
  show ε⁻¹ ^ 2 * ((ε * Z) ^ 2 * Fbt 3 (ε * Z)) = Z ^ 2 * Fbt 3 (ε * Z)
  linear_combination (Z ^ 2 * Fbt 3 (ε * Z) * (ε * ε⁻¹ + 1)) * hinv

/-- `∫₁^∞ Z²ε²S(εZ)(c₅ + a₅Z⁴/4 - F̃₃(εZ)) dZ = ε⁻¹ ∫_ε^∞ g₃`. -/
theorem integral_q3 {ε : ℝ} (hε : 0 < ε) :
    ∫ Z in Ioi (1 : ℝ), Z ^ 2 * (ε ^ 2 * Sb (ε * Z)) * (cz5 (1 - ε) + a5w (1 - ε) / 4 * Z ^ 4 - Fbt 3 (ε * Z))
      = ε⁻¹ * ∫ V in Ioi ε, g3w ε V := by
  have h := integral_comp_mul_left_Ioi (g3w ε) 1 hε
  rw [mul_one, smul_eq_mul] at h
  have hinv : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε.ne'
  have e : ∀ Z : ℝ, Z ^ 2 * (ε ^ 2 * Sb (ε * Z)) * (cz5 (1 - ε) + a5w (1 - ε) / 4 * Z ^ 4 - Fbt 3 (ε * Z))
      = g3w ε (ε * Z) := fun Z => by
    unfold g3w
    have e4 : ε⁻¹ ^ 4 * (ε * Z) ^ 4 = Z ^ 4 := by
      rw [mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hε.ne', one_pow, one_mul]
    rw [show a5w (1 - ε) / 4 * ε⁻¹ ^ 4 * (ε * Z) ^ 4 = a5w (1 - ε) / 4 * (ε⁻¹ ^ 4 * (ε * Z) ^ 4) by ring, e4]
    ring
  simp_rw [e]
  exact h

theorem integrableOn_q3 {ε : ℝ} (hε : 0 < ε) : IntegrableOn (fun Z => Z ^ 2 * (ε ^ 2 * Sb (ε * Z))
    * (cz5 (1 - ε) + a5w (1 - ε) / 4 * Z ^ 4 - Fbt 3 (ε * Z))) (Ioi 1) := by
  have h := (integrableOn_Ioi_comp_mul_left_iff (g3w ε) 1 hε).mpr
    ((integrableOn_g3w ε).mono_set (Ioi_subset_Ioi (by positivity)))
  refine h.congr_fun (fun Z _ => ?_) measurableSet_Ioi
  show g3w ε (ε * Z) = Z ^ 2 * (ε ^ 2 * Sb (ε * Z)) * (cz5 (1 - ε) + a5w (1 - ε) / 4 * Z ^ 4 - Fbt 3 (ε * Z))
  unfold g3w
  have e4 : ε⁻¹ ^ 4 * (ε * Z) ^ 4 = Z ^ 4 := by
    rw [mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hε.ne', one_pow, one_mul]
  rw [show a5w (1 - ε) / 4 * ε⁻¹ ^ 4 * (ε * Z) ^ 4 = a5w (1 - ε) / 4 * (ε⁻¹ ^ 4 * (ε * Z) ^ 4) by ring, e4]
  ring

/-- `∫_ε^∞ = ∫₀^∞ - ∫₀^ε`. -/
theorem integral_Ioi_eps {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) {ε : ℝ} (hε : 0 ≤ ε) :
    ∫ V in Ioi ε, f V = (∫ V in Ioi (0 : ℝ), f V) - ∫ V in Ioc (0 : ℝ) ε, f V := by
  rw [← Ioc_union_Ioi_eq_Ioi hε, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hf.mono_set Ioc_subset_Ioi_self) (hf.mono_set (Ioi_subset_Ioi hε))]
  ring

end Tower.C6
