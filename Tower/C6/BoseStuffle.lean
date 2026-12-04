import Mathlib
import Tower.C6.BoseShuffle

/-!
# Wave C6-L115: the raw stuffle relation

The fL side of the anchor, step 7 (design v3, A5).  For the Bose kernel `S(v) = 1/(e^{2πv} - 1)`:

* **`Sb_mul`**: `S(u) S(v) = S(u+v) (1 + S(u) + S(v))`, and `S(v+u) ≤ S(u) e^{-2πv}` (**`Sb_add_le`**);
* `G_b(u) = ∫₀^∞ v^b S(v+u) dv` (`Gb`) and `H_b(u) = ∫₀^∞ v^b S(v) S(v+u) dv` (`Hb`) satisfy
  `S(u) M(b+1) = G_b(u) + S(u) G_b(u) + H_b(u)` (**`Sb_mul_Fbt`**), with `G_b ≤ b!/(2π)^{b+1} S`, `G_b ≤ M(b+1)`,
  `H_b ≤ M(b+1) S`;
* Fubini: `∫₀^∞ u^a H_b = ∫₀^∞ u^b S G_a` (**`integral_pow_mul_Hb`**), `∫₀^∞ u^a G_b = ∫₀^∞ u^b G_a`
  (**`integral_pow_mul_Gb_swap`**);
* **`stuffle_raw`**: `M(a+1) M(b+1) = ∫ u^a G_b + ∫ u^a S G_b + ∫ u^b S G_a` (`a, b ≥ 1`).
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

theorem measurable_Sb : Measurable Sb := by
  unfold Sb
  fun_prop

theorem Sb_add_le {u v : ℝ} (hu : 0 < u) (hv : 0 ≤ v) : Sb (v + u) ≤ Sb u * Real.exp (-(2 * π * v)) := by
  unfold Sb
  have hp := Real.pi_pos
  have hEu : 1 < Real.exp (2 * π * u) := Real.one_lt_exp_iff.mpr (by positivity)
  have hEv : 1 ≤ Real.exp (2 * π * v) := by
    have := Real.add_one_le_exp (2 * π * v)
    have : 0 ≤ 2 * π * v := by positivity
    linarith
  have e1 : Real.exp (2 * π * (v + u)) = Real.exp (2 * π * v) * Real.exp (2 * π * u) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have e2 : Real.exp (-(2 * π * v)) = 1 / Real.exp (2 * π * v) := by rw [Real.exp_neg, one_div]
  rw [e1, e2]
  set x := Real.exp (2 * π * u)
  set y := Real.exp (2 * π * v)
  rw [div_mul_div_comm, one_mul]
  have hxy : (x - 1) * y ≤ y * x - 1 := by nlinarith
  exact one_div_le_one_div_of_le (by nlinarith) hxy

/-- **The Bose product identity** `S(u) S(v) = S(u+v)(1 + S(u) + S(v))`. -/
theorem Sb_mul {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : Sb u * Sb v = Sb (v + u) * (1 + Sb u + Sb v) := by
  unfold Sb
  have hp := Real.pi_pos
  have hEu : 1 < Real.exp (2 * π * u) := Real.one_lt_exp_iff.mpr (by positivity)
  have hEv : 1 < Real.exp (2 * π * v) := Real.one_lt_exp_iff.mpr (by positivity)
  have e1 : Real.exp (2 * π * (v + u)) = Real.exp (2 * π * v) * Real.exp (2 * π * u) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [e1]
  set x := Real.exp (2 * π * u)
  set y := Real.exp (2 * π * v)
  have hx : x - 1 ≠ 0 := (by linarith : (0 : ℝ) < x - 1).ne'
  have hy : y - 1 ≠ 0 := (by linarith : (0 : ℝ) < y - 1).ne'
  have hyx : y * x - 1 ≠ 0 := (by nlinarith : (0 : ℝ) < y * x - 1).ne'
  have hA : (x - 1) * (1 / (x - 1)) = 1 := mul_one_div_cancel hx
  have hB : (y - 1) * (1 / (y - 1)) = 1 := mul_one_div_cancel hy
  have hsum : 1 + 1 / (x - 1) + 1 / (y - 1) = (y * x - 1) * (1 / (x - 1) * (1 / (y - 1))) := by
    linear_combination (-((y - 1) * (1 / (y - 1)) + 1 / (y - 1))) * hA + (-(1 + 1 / (x - 1))) * hB
  rw [hsum, ← mul_assoc (1 / (y * x - 1)), one_div_mul_cancel hyx, one_mul]

/-- `G_b(u) = ∫₀^∞ v^b S(v+u) dv`. -/
noncomputable def Gb (b : ℕ) (u : ℝ) : ℝ := ∫ v in Ioi (0 : ℝ), v ^ b * Sb (v + u)

/-- `H_b(u) = ∫₀^∞ v^b S(v) S(v+u) dv`. -/
noncomputable def Hb (b : ℕ) (u : ℝ) : ℝ := ∫ v in Ioi (0 : ℝ), v ^ b * Sb v * Sb (v + u)

theorem integrableOn_Gb_integrand (b : ℕ) {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun v => v ^ b * Sb (v + u)) (Ioi 0) := by
  have hc : 0 < 2 * π := by have := Real.pi_pos; positivity
  have hg : IntegrableOn (fun v : ℝ => Sb u * (v ^ b * Real.exp (-(2 * π * v)))) (Ioi 0) :=
    (integrableOn_pow_mul_exp_neg hc b).const_mul _
  have hS := measurable_Sb
  refine Integrable.mono' hg (by fun_prop : Measurable (fun v : ℝ => v ^ b * Sb (v + u))).aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi (fun v hv => ?_)
  have hv0 : 0 < v := hv
  have hSp := Sb_pos (add_pos hv0 hu)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hv0.le b) hSp.le)]
  calc v ^ b * Sb (v + u) ≤ v ^ b * (Sb u * Real.exp (-(2 * π * v))) :=
        mul_le_mul_of_nonneg_left (Sb_add_le hu hv0.le) (pow_nonneg hv0.le b)
    _ = Sb u * (v ^ b * Real.exp (-(2 * π * v))) := by ring

theorem integrableOn_Hb_integrand (b : ℕ) (hb : 1 ≤ b) {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun v => v ^ b * Sb v * Sb (v + u)) (Ioi 0) := by
  have hg : IntegrableOn (fun v : ℝ => Sb u * (v ^ b * Sb v)) (Ioi 0) :=
    (integrableOn_pow_mul_Sb b hb).const_mul _
  have hS := measurable_Sb
  refine Integrable.mono' hg
    (by fun_prop : Measurable (fun v : ℝ => v ^ b * Sb v * Sb (v + u))).aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi (fun v hv => ?_)
  have hv0 : 0 < v := hv
  have h1 : 0 ≤ v ^ b * Sb v := mul_nonneg (pow_nonneg hv0.le b) (Sb_pos hv0).le
  have h2 : Sb (v + u) ≤ Sb u := Sb_anti hu (by linarith)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1 (Sb_pos (add_pos hv0 hu)).le)]
  calc v ^ b * Sb v * Sb (v + u) ≤ v ^ b * Sb v * Sb u := mul_le_mul_of_nonneg_left h2 h1
    _ = Sb u * (v ^ b * Sb v) := by ring

/-- `S(u) M(b+1) = G_b(u) + S(u) G_b(u) + H_b(u)`. -/
theorem Sb_mul_Fbt (b : ℕ) (hb : 1 ≤ b) {u : ℝ} (hu : 0 < u) :
    Sb u * Fbt b 0 = Gb b u + Sb u * Gb b u + Hb b u := by
  have hG := integrableOn_Gb_integrand b hu
  have hH := integrableOn_Hb_integrand b hb hu
  have hGc : IntegrableOn (fun v => Sb u * (v ^ b * Sb (v + u))) (Ioi 0) := hG.const_mul _
  have hGG : IntegrableOn (fun v => v ^ b * Sb (v + u) + Sb u * (v ^ b * Sb (v + u))) (Ioi 0) := hG.add hGc
  have e : ∫ v in Ioi (0 : ℝ), Sb u * (v ^ b * Sb v)
      = ∫ v in Ioi (0 : ℝ), (v ^ b * Sb (v + u) + Sb u * (v ^ b * Sb (v + u)) + v ^ b * Sb v * Sb (v + u)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun v hv => ?_)
    have hv0 : 0 < v := hv
    have h := Sb_mul hu hv0
    calc Sb u * (v ^ b * Sb v) = v ^ b * (Sb u * Sb v) := by ring
      _ = v ^ b * (Sb (v + u) * (1 + Sb u + Sb v)) := by rw [h]
      _ = _ := by ring
  rw [integral_const_mul, integral_add hGG hH, integral_add hG hGc, integral_const_mul] at e
  unfold Gb Hb Fbt
  exact e

theorem Gb_nonneg (b : ℕ) {u : ℝ} (hu : 0 < u) : 0 ≤ Gb b u := by
  unfold Gb
  refine setIntegral_nonneg measurableSet_Ioi (fun v hv => ?_)
  have hv0 : 0 < v := hv
  exact mul_nonneg (pow_nonneg hv0.le b) (Sb_pos (add_pos hv0 hu)).le

theorem Hb_nonneg (b : ℕ) {u : ℝ} (hu : 0 < u) : 0 ≤ Hb b u := by
  unfold Hb
  refine setIntegral_nonneg measurableSet_Ioi (fun v hv => ?_)
  have hv0 : 0 < v := hv
  exact mul_nonneg (mul_nonneg (pow_nonneg hv0.le b) (Sb_pos hv0).le) (Sb_pos (add_pos hv0 hu)).le

theorem Gb_le_Sb (b : ℕ) {u : ℝ} (hu : 0 < u) : Gb b u ≤ (b.factorial : ℝ) / (2 * π) ^ (b + 1) * Sb u := by
  have hc : 0 < 2 * π := by have := Real.pi_pos; positivity
  have hI := integral_pow_mul_exp_neg hc b
  have hg : IntegrableOn (fun v : ℝ => Sb u * (v ^ b * Real.exp (-(2 * π * v)))) (Ioi 0) :=
    (integrableOn_pow_mul_exp_neg hc b).const_mul _
  unfold Gb
  calc ∫ v in Ioi (0 : ℝ), v ^ b * Sb (v + u)
      ≤ ∫ v in Ioi (0 : ℝ), Sb u * (v ^ b * Real.exp (-(2 * π * v))) := by
        refine setIntegral_mono_on (integrableOn_Gb_integrand b hu) hg measurableSet_Ioi (fun v hv => ?_)
        have hv0 : 0 < v := hv
        calc v ^ b * Sb (v + u) ≤ v ^ b * (Sb u * Real.exp (-(2 * π * v))) :=
              mul_le_mul_of_nonneg_left (Sb_add_le hu hv0.le) (pow_nonneg hv0.le b)
          _ = Sb u * (v ^ b * Real.exp (-(2 * π * v))) := by ring
    _ = (b.factorial : ℝ) / (2 * π) ^ (b + 1) * Sb u := by rw [integral_const_mul, hI]; ring

theorem Gb_le (b : ℕ) (hb : 1 ≤ b) {u : ℝ} (hu : 0 < u) : Gb b u ≤ Fbt b 0 := by
  unfold Gb Fbt
  refine setIntegral_mono_on (integrableOn_Gb_integrand b hu) (integrableOn_pow_mul_Sb b hb)
    measurableSet_Ioi (fun v hv => ?_)
  have hv0 : 0 < v := hv
  exact mul_le_mul_of_nonneg_left (Sb_anti hv0 (by linarith)) (pow_nonneg hv0.le b)

theorem Hb_le (b : ℕ) (hb : 1 ≤ b) {u : ℝ} (hu : 0 < u) : Hb b u ≤ Fbt b 0 * Sb u := by
  have hg : IntegrableOn (fun v : ℝ => Sb u * (v ^ b * Sb v)) (Ioi 0) :=
    (integrableOn_pow_mul_Sb b hb).const_mul _
  have h : Hb b u ≤ ∫ v in Ioi (0 : ℝ), Sb u * (v ^ b * Sb v) := by
    unfold Hb
    refine setIntegral_mono_on (integrableOn_Hb_integrand b hb hu) hg measurableSet_Ioi (fun v hv => ?_)
    have hv0 : 0 < v := hv
    have h1 : 0 ≤ v ^ b * Sb v := mul_nonneg (pow_nonneg hv0.le b) (Sb_pos hv0).le
    calc v ^ b * Sb v * Sb (v + u) ≤ v ^ b * Sb v * Sb u :=
          mul_le_mul_of_nonneg_left (Sb_anti hu (by linarith)) h1
      _ = Sb u * (v ^ b * Sb v) := by ring
  rw [integral_const_mul] at h
  have e : Fbt b 0 = ∫ v in Ioi (0 : ℝ), v ^ b * Sb v := rfl
  rw [e]
  linarith

theorem stronglyMeasurable_Gb (b : ℕ) : StronglyMeasurable (Gb b) := by
  have hS := measurable_Sb
  have hm : Measurable (fun p : ℝ × ℝ => p.2 ^ b * Sb (p.2 + p.1)) := by fun_prop
  have hm' : StronglyMeasurable (Function.uncurry fun (u v : ℝ) => v ^ b * Sb (v + u)) := hm.stronglyMeasurable
  show StronglyMeasurable (fun u => ∫ v in Ioi (0 : ℝ), v ^ b * Sb (v + u))
  exact hm'.integral_prod_right

theorem stronglyMeasurable_Hb (b : ℕ) : StronglyMeasurable (Hb b) := by
  have hS := measurable_Sb
  have hm : Measurable (fun p : ℝ × ℝ => p.2 ^ b * Sb p.2 * Sb (p.2 + p.1)) := by fun_prop
  have hm' : StronglyMeasurable (Function.uncurry fun (u v : ℝ) => v ^ b * Sb v * Sb (v + u)) :=
    hm.stronglyMeasurable
  show StronglyMeasurable (fun u => ∫ v in Ioi (0 : ℝ), v ^ b * Sb v * Sb (v + u))
  exact hm'.integral_prod_right

theorem integrableOn_pow_mul_Gb (a b : ℕ) (ha : 1 ≤ a) :
    IntegrableOn (fun u => u ^ a * Gb b u) (Ioi 0) := by
  have hg : IntegrableOn (fun u : ℝ => (b.factorial : ℝ) / (2 * π) ^ (b + 1) * (u ^ a * Sb u)) (Ioi 0) :=
    (integrableOn_pow_mul_Sb a ha).const_mul _
  have hGm := (stronglyMeasurable_Gb b).measurable
  refine Integrable.mono' hg (by fun_prop : Measurable (fun u : ℝ => u ^ a * Gb b u)).aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi (fun u hu => ?_)
  have hu0 : 0 < u := hu
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hu0.le a) (Gb_nonneg b hu0))]
  calc u ^ a * Gb b u ≤ u ^ a * ((b.factorial : ℝ) / (2 * π) ^ (b + 1) * Sb u) :=
        mul_le_mul_of_nonneg_left (Gb_le_Sb b hu0) (pow_nonneg hu0.le a)
    _ = (b.factorial : ℝ) / (2 * π) ^ (b + 1) * (u ^ a * Sb u) := by ring

theorem integrableOn_pow_mul_Sb_mul_Gb (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    IntegrableOn (fun u => u ^ a * Sb u * Gb b u) (Ioi 0) := by
  have hg : IntegrableOn (fun u : ℝ => Fbt b 0 * (u ^ a * Sb u)) (Ioi 0) :=
    (integrableOn_pow_mul_Sb a ha).const_mul _
  have hGm := (stronglyMeasurable_Gb b).measurable
  have hS := measurable_Sb
  refine Integrable.mono' hg (by fun_prop : Measurable (fun u : ℝ => u ^ a * Sb u * Gb b u)).aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi (fun u hu => ?_)
  have hu0 : 0 < u := hu
  have h1 : 0 ≤ u ^ a * Sb u := mul_nonneg (pow_nonneg hu0.le a) (Sb_pos hu0).le
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1 (Gb_nonneg b hu0))]
  calc u ^ a * Sb u * Gb b u ≤ u ^ a * Sb u * Fbt b 0 := mul_le_mul_of_nonneg_left (Gb_le b hb hu0) h1
    _ = Fbt b 0 * (u ^ a * Sb u) := by ring

theorem integrableOn_pow_mul_Hb (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    IntegrableOn (fun u => u ^ a * Hb b u) (Ioi 0) := by
  have hg : IntegrableOn (fun u : ℝ => Fbt b 0 * (u ^ a * Sb u)) (Ioi 0) :=
    (integrableOn_pow_mul_Sb a ha).const_mul _
  have hHm := (stronglyMeasurable_Hb b).measurable
  refine Integrable.mono' hg (by fun_prop : Measurable (fun u : ℝ => u ^ a * Hb b u)).aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi (fun u hu => ?_)
  have hu0 : 0 < u := hu
  have h1 : 0 ≤ u ^ a := pow_nonneg hu0.le a
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1 (Hb_nonneg b hu0))]
  calc u ^ a * Hb b u ≤ u ^ a * (Fbt b 0 * Sb u) := mul_le_mul_of_nonneg_left (Hb_le b hb hu0) h1
    _ = Fbt b 0 * (u ^ a * Sb u) := by ring

/-- Fubini: `∫₀^∞ u^a H_b(u) du = ∫₀^∞ v^b S(v) G_a(v) dv`. -/
theorem integral_pow_mul_Hb (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∫ u in Ioi (0 : ℝ), u ^ a * Hb b u = ∫ v in Ioi (0 : ℝ), v ^ b * Sb v * Gb a v := by
  have hS := measurable_Sb
  have hint : Integrable (Function.uncurry fun (u v : ℝ) => u ^ a * (v ^ b * Sb v * Sb (v + u)))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hg : Integrable (fun z : ℝ × ℝ => (z.1 ^ a * Sb z.1) * (z.2 ^ b * Sb z.2))
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) :=
      (integrableOn_pow_mul_Sb a ha).mul_prod (integrableOn_pow_mul_Sb b hb)
    refine Integrable.mono' hg ?_ ?_
    · exact (by fun_prop : Measurable (fun z : ℝ × ℝ => z.1 ^ a * (z.2 ^ b * Sb z.2 * Sb (z.2 + z.1)))).aestronglyMeasurable
    · rw [Measure.prod_restrict]
      refine ae_restrict_of_forall_mem (measurableSet_Ioi.prod measurableSet_Ioi) (fun z hz => ?_)
      have hu : 0 < z.1 := hz.1
      have hv : 0 < z.2 := hz.2
      have h1 : 0 ≤ z.1 ^ a := pow_nonneg hu.le a
      have h2 : 0 ≤ z.2 ^ b * Sb z.2 := mul_nonneg (pow_nonneg hv.le b) (Sb_pos hv).le
      have h3 : 0 ≤ Sb (z.2 + z.1) := (Sb_pos (add_pos hv hu)).le
      have h4 : Sb (z.2 + z.1) ≤ Sb z.1 := Sb_anti hu (by linarith)
      show ‖z.1 ^ a * (z.2 ^ b * Sb z.2 * Sb (z.2 + z.1))‖ ≤ z.1 ^ a * Sb z.1 * (z.2 ^ b * Sb z.2)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1 (mul_nonneg h2 h3))]
      calc z.1 ^ a * (z.2 ^ b * Sb z.2 * Sb (z.2 + z.1)) ≤ z.1 ^ a * (z.2 ^ b * Sb z.2 * Sb z.1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 h2) h1
        _ = z.1 ^ a * Sb z.1 * (z.2 ^ b * Sb z.2) := by ring
  have h := integral_integral_swap hint
  have hL : ∫ u in Ioi (0 : ℝ), u ^ a * Hb b u
      = ∫ u in Ioi (0 : ℝ), ∫ v in Ioi (0 : ℝ), u ^ a * (v ^ b * Sb v * Sb (v + u)) := by
    congr 1
    funext u
    unfold Hb
    rw [integral_const_mul]
  have hR : ∀ v : ℝ, ∫ u in Ioi (0 : ℝ), u ^ a * (v ^ b * Sb v * Sb (v + u)) = v ^ b * Sb v * Gb a v := by
    intro v
    unfold Gb
    rw [← integral_const_mul]
    congr 1
    funext u
    rw [add_comm v u]
    ring
  rw [hL, h]
  congr 1
  funext v
  exact hR v

/-- Fubini: `∫₀^∞ u^a G_b(u) du = ∫₀^∞ u^b G_a(u) du`. -/
theorem integral_pow_mul_Gb_swap (a b : ℕ) (ha : 1 ≤ a) :
    ∫ u in Ioi (0 : ℝ), u ^ a * Gb b u = ∫ v in Ioi (0 : ℝ), v ^ b * Gb a v := by
  have hc : 0 < 2 * π := by have := Real.pi_pos; positivity
  have hS := measurable_Sb
  have hint : Integrable (Function.uncurry fun (u v : ℝ) => u ^ a * (v ^ b * Sb (v + u)))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hg : Integrable (fun z : ℝ × ℝ => (z.1 ^ a * Sb z.1) * (z.2 ^ b * Real.exp (-(2 * π * z.2))))
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) :=
      (integrableOn_pow_mul_Sb a ha).mul_prod (integrableOn_pow_mul_exp_neg hc b)
    refine Integrable.mono' hg ?_ ?_
    · exact (by fun_prop : Measurable (fun z : ℝ × ℝ => z.1 ^ a * (z.2 ^ b * Sb (z.2 + z.1)))).aestronglyMeasurable
    · rw [Measure.prod_restrict]
      refine ae_restrict_of_forall_mem (measurableSet_Ioi.prod measurableSet_Ioi) (fun z hz => ?_)
      have hu : 0 < z.1 := hz.1
      have hv : 0 < z.2 := hz.2
      have h1 : 0 ≤ z.1 ^ a := pow_nonneg hu.le a
      have h2 : 0 ≤ z.2 ^ b := pow_nonneg hv.le b
      have h3 : 0 ≤ Sb (z.2 + z.1) := (Sb_pos (add_pos hv hu)).le
      have h4 := Sb_add_le hu hv.le
      show ‖z.1 ^ a * (z.2 ^ b * Sb (z.2 + z.1))‖ ≤ z.1 ^ a * Sb z.1 * (z.2 ^ b * Real.exp (-(2 * π * z.2)))
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1 (mul_nonneg h2 h3))]
      calc z.1 ^ a * (z.2 ^ b * Sb (z.2 + z.1))
          ≤ z.1 ^ a * (z.2 ^ b * (Sb z.1 * Real.exp (-(2 * π * z.2)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 h2) h1
        _ = z.1 ^ a * Sb z.1 * (z.2 ^ b * Real.exp (-(2 * π * z.2))) := by ring
  have h := integral_integral_swap hint
  have hL : ∫ u in Ioi (0 : ℝ), u ^ a * Gb b u
      = ∫ u in Ioi (0 : ℝ), ∫ v in Ioi (0 : ℝ), u ^ a * (v ^ b * Sb (v + u)) := by
    congr 1
    funext u
    unfold Gb
    rw [integral_const_mul]
  have hR : ∀ v : ℝ, ∫ u in Ioi (0 : ℝ), u ^ a * (v ^ b * Sb (v + u)) = v ^ b * Gb a v := by
    intro v
    unfold Gb
    rw [← integral_const_mul]
    congr 1
    funext u
    rw [add_comm v u]
    ring
  rw [hL, h]
  congr 1
  funext v
  exact hR v

/-- **The raw stuffle relation**: `M(a+1) M(b+1) = ∫ u^a G_b + ∫ u^a S G_b + ∫ u^b S G_a`. -/
theorem stuffle_raw (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Fbt a 0 * Fbt b 0 = (∫ u in Ioi (0 : ℝ), u ^ a * Gb b u) + (∫ u in Ioi (0 : ℝ), u ^ a * Sb u * Gb b u)
      + ∫ u in Ioi (0 : ℝ), u ^ b * Sb u * Gb a u := by
  have h1 := integrableOn_pow_mul_Gb a b ha
  have h2 := integrableOn_pow_mul_Sb_mul_Gb a b ha hb
  have h3 := integrableOn_pow_mul_Hb a b ha hb
  have h12 : IntegrableOn (fun u => u ^ a * Gb b u + u ^ a * Sb u * Gb b u) (Ioi 0) := h1.add h2
  have e0 : Fbt a 0 * Fbt b 0 = ∫ u in Ioi (0 : ℝ), u ^ a * Sb u * Fbt b 0 :=
    (integral_mul_const (Fbt b 0) (fun u : ℝ => u ^ a * Sb u)).symm
  have e : Fbt a 0 * Fbt b 0
      = ∫ u in Ioi (0 : ℝ), (u ^ a * Gb b u + u ^ a * Sb u * Gb b u + u ^ a * Hb b u) := by
    rw [e0]
    refine setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
    have hu0 : 0 < u := hu
    have h := Sb_mul_Fbt b hb hu0
    calc u ^ a * Sb u * Fbt b 0 = u ^ a * (Sb u * Fbt b 0) := by ring
      _ = u ^ a * (Gb b u + Sb u * Gb b u + Hb b u) := by rw [h]
      _ = u ^ a * Gb b u + u ^ a * Sb u * Gb b u + u ^ a * Hb b u := by ring
  rw [e, integral_add h12 h3, integral_add h1 h2, integral_pow_mul_Hb a b ha hb]

end Tower.C6
