import Mathlib
import Tower.C6.QHM
import Tower.RV6.BPD
import Tower.RV6.BPModel

/-!
# RungQQa, step Q4: `|H(s) - H_M(s)| ≤ K s²`

`I_G(τ) = ∫_{t>0} G k_H` and `I_M(τ) = ∫_{t∈(0,1]} g_M k_H`, with `G = -θf/t` (`gF`) and `g_M = 3 L_c²/t` (`gM`).
`H = ∫_{τ>0} G I_G` and `H_M = ∫_{(0,1]} g_M I_M`, so
`H - H_M = ∫_{(0,1]} ((G - g_M) I_G + g_M (I_G - I_M)) + ∫_{τ>1} G I_G`.
This is part 1's `BPD.lean` with `G` on both sides of the pairing.

* `θf + 3L_c² = (tI₁)K₀³ - 3(I₀-1)K₀²(tK₁) - 3(K₀-L_c)(K₀+L_c)(tK₁) - 3L_c²(tK₁-1)`, so
  `|θf + 3 L_c²| ≤ C t E³` on `(0,1]` (`thF1_model`) and `|G - 1_{t≤1} g_M| ≤ C t^{-1/4}` on `(0,∞)`
  (`abs_gF_sub_ind_le`).
* The inner bounds at `p = 5/4` and `p = 1/4`: `|I_G| ≤ s² K_G τ^{s-1/4}`, `|I_G - I_M| ≤ s² K_D τ^{3/4+s}`.
* **`HS_sub_HM_le`**: `|H(s) - H_M(s)| ≤ K s²` on `0 < s ≤ 1`.
-/

namespace Tower.C6

open Real MeasureTheory Set Filter Topology
open Tower.RV6 (Lc Eb kerH besselI0 besselI1 besselK0 besselK1 thF1 Bser one_le_Eb abs_Lc_le_Eb
  abs_besselK0_sub_Lc abs_mul_besselK1_sub_one abs_mul_besselK1_le_one abs_besselI0_sub_one abs_mul_besselI1_le
  abs_mul_le_of Bser_one_nonneg kty_besselK0 Eb_pow_le_rpow Lc_pos Lc_le_Eb integrableOn_Eb_pow_rpow
  integrableOn_rpow_Ioc01 continuous_kerH integral_abs_kerH_le integral_abs_kerH_le_m integrableOn_kerH_mul
  integrableOn_kerH_mul_m continuousOn_rpow_Ioi)

/-! ## The model of `θf` -/

/-- The model bound for `θf` over real variables. -/
theorem model_F1_bound {t I b K k L E e1 B : ℝ} (ht : 0 < t) (hE : 1 ≤ E)
    (he1 : 0 ≤ e1) (hB : 0 ≤ B) (hIa : |I - 1| ≤ e1 * t) (hb : |b| ≤ B * t)
    (hK : |K| ≤ E) (hKa : |K - L| ≤ t / 2) (hk : |k| ≤ 1) (hka : |k - 1| ≤ t) (hL : |L| ≤ E) :
    |b * K ^ 3 + (-3) * (I * K ^ 2 * k) + 3 * L ^ 2| ≤ (B + 3 * e1 + 6) * t * E ^ 3 := by
  have e : b * K ^ 3 + (-3) * (I * K ^ 2 * k) + 3 * L ^ 2
      = b * K ^ 3 - 3 * ((I - 1) * K ^ 2 * k) - 3 * ((K - L) * (K + L) * k) - 3 * (L ^ 2 * (k - 1)) := by
    ring
  have hKL : |K + L| ≤ 2 * E := (abs_add_le K L).trans (by linarith)
  have hK2 : |K ^ 2| ≤ E ^ 2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hK 2
  have hK3 : |K ^ 3| ≤ E ^ 3 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hK 3
  have hL2 : |L ^ 2| ≤ E ^ 2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hL 2
  have a1 : |b * K ^ 3| ≤ B * t * E ^ 3 := abs_mul_le_of hb hK3
  have a2 : |(I - 1) * K ^ 2 * k| ≤ e1 * t * E ^ 2 * 1 := abs_mul_le_of (abs_mul_le_of hIa hK2) hk
  have a3 : |(K - L) * (K + L) * k| ≤ t / 2 * (2 * E) * 1 := abs_mul_le_of (abs_mul_le_of hKa hKL) hk
  have a4 : |L ^ 2 * (k - 1)| ≤ E ^ 2 * t := abs_mul_le_of hL2 hka
  have hE2 : E ≤ E ^ 3 := by nlinarith
  have hE3 : E ^ 2 ≤ E ^ 3 := by nlinarith
  have s1 := mul_le_mul_of_nonneg_left hE3 (mul_nonneg he1 ht.le)
  have s2 := mul_le_mul_of_nonneg_left hE2 ht.le
  have s3 := mul_le_mul_of_nonneg_left hE3 ht.le
  rw [e]
  rw [abs_le] at a1 a2 a3 a4 ⊢
  constructor <;> nlinarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, s1, s2, s3]

theorem thF1_eq_alg (t : ℝ) :
    thF1 t = (t * besselI1 t) * besselK0 t ^ 3 + (-3) * (besselI0 t * besselK0 t ^ 2 * (t * besselK1 t)) :=
  rfl

/-- **`|θf + 3 log²(c/t)| ≤ C t E³`** on `(0, 1]`. -/
theorem thF1_model : ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
    |thF1 t + 3 * Lc t ^ 2| ≤ C * t * Eb t ^ 3 :=
  ⟨Bser 1 + 3 * Real.exp 1 + 6, fun t ht ht1 => by
    rw [thF1_eq_alg]
    exact model_F1_bound ht (one_le_Eb ht ht1) (Real.exp_pos 1).le Bser_one_nonneg
      (abs_besselI0_sub_one ht ht1) (abs_mul_besselI1_le ht ht1)
      (kty_besselK0.2.1 t ht ht1) (abs_besselK0_sub_Lc ht) (abs_mul_besselK1_le_one ht)
      (abs_mul_besselK1_sub_one ht) (abs_Lc_le_Eb ht ht1)⟩

/-- **`|G - 1_{t ≤ 1} g_M| ≤ C t^{-1/4}`** on `(0, ∞)`. -/
theorem abs_gF_sub_ind_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t →
      |gF t - (Iic (1 : ℝ)).indicator gM t| ≤ C * t ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨C1, hC1⟩ := thF1_model
  obtain ⟨C2, hC2, hC2b⟩ := Eb_pow_le_rpow 3 (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨C3, hC30, hC3⟩ := abs_gF_le_rpow (b := 2) (by norm_num) le_rfl
  refine ⟨|C1| * C2 + C3, by positivity, fun t ht => ?_⟩
  have hq : 0 < t ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos ht _
  by_cases h1 : t ∈ Iic (1 : ℝ)
  · have ht1 : t ≤ 1 := h1
    rw [Set.indicator_of_mem h1, gF, gM]
    have e : -thF1 t / t - 3 * Lc t ^ 2 / t = -((thF1 t + 3 * Lc t ^ 2) / t) := by ring
    rw [e, abs_neg, abs_div, abs_of_pos ht, div_le_iff₀ ht]
    have a1 := hC1 t ht ht1
    have a2 := hC2b t ht ht1
    have hE3 : 0 ≤ Eb t ^ 3 := pow_nonneg (by linarith [one_le_Eb ht ht1]) 3
    have hC : C1 * t * Eb t ^ 3 ≤ |C1| * t * Eb t ^ 3 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C1) ht.le) hE3
    have a3 : |C1| * t * Eb t ^ 3 ≤ |C1| * t * (C2 * t ^ (-(1 / 4 : ℝ))) :=
      mul_le_mul_of_nonneg_left a2 (mul_nonneg (abs_nonneg _) ht.le)
    have hC3q : 0 ≤ C3 * t ^ (-(1 / 4 : ℝ)) * t := by positivity
    nlinarith
  · have ht1 : 1 < t := lt_of_not_ge h1
    rw [Set.indicator_of_notMem h1, sub_zero]
    have h2 := hC3 t ht
    have hm : t ^ (-(1 + 2 : ℝ)) ≤ t ^ (-(1 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le ht1.le (by norm_num)
    have hC : 0 ≤ |C1| * C2 := mul_nonneg (abs_nonneg _) hC2
    calc |gF t| ≤ C3 * t ^ (-(1 + 2 : ℝ)) := h2
      _ ≤ C3 * t ^ (-(1 / 4 : ℝ)) := mul_le_mul_of_nonneg_left hm hC30
      _ ≤ (|C1| * C2 + C3) * t ^ (-(1 / 4 : ℝ)) := by nlinarith

theorem abs_ind_gM_le {b : ℝ} (hb : 0 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → |(Iic (1 : ℝ)).indicator gM t| ≤ C * t ^ (-(1 + b)) := by
  obtain ⟨C2, hC2, hC2b⟩ := Eb_pow_le_rpow 2 hb
  refine ⟨3 * C2, mul_nonneg (by norm_num) hC2, fun t ht => ?_⟩
  have hp : 0 < t ^ (-(1 + b)) := Real.rpow_pos_of_pos ht _
  by_cases h1 : t ∈ Iic (1 : ℝ)
  · have ht1 : t ≤ 1 := h1
    rw [Set.indicator_of_mem h1, abs_of_nonneg (gM_nonneg ht)]
    have hL := Lc_le_Eb ht ht1
    have hLp := Lc_pos ht ht1
    have hL2 : Lc t ^ 2 ≤ Eb t ^ 2 := pow_le_pow_left₀ hLp.le hL 2
    have hE := hC2b t ht ht1
    have e : t ^ (-(1 + b)) = t ^ (-b) / t := by
      rw [show -(1 + b) = -b + -1 by ring, Real.rpow_add ht, Real.rpow_neg_one, div_eq_mul_inv]
    rw [e, gM]
    rw [mul_div_assoc', div_le_div_iff_of_pos_right ht]
    nlinarith
  · rw [Set.indicator_of_notMem h1, abs_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) hC2) hp.le

/-! ## The outer integrands -/

theorem HS_eq_outer (s : ℝ) :
    HS s = ∫ τ in Ioi (0 : ℝ), gF τ * ∫ t in Ioi (0 : ℝ), gF t * kerH s τ t := by
  unfold HS
  refine setIntegral_congr_fun measurableSet_Ioi (fun τ _ => ?_)
  show ∫ t in Ioi (0 : ℝ), gF τ * gF t * kerH s τ t = gF τ * ∫ t in Ioi (0 : ℝ), gF t * kerH s τ t
  rw [← integral_const_mul]
  congr 1
  funext t
  ring

theorem HM_eq_outer (s : ℝ) :
    HM s = ∫ τ in Ioc (0 : ℝ) 1, gM τ * ∫ t in Ioc (0 : ℝ) 1, gM t * kerH s τ t := by
  unfold HM
  refine setIntegral_congr_fun measurableSet_Ioc (fun τ _ => ?_)
  show ∫ t in Ioc (0 : ℝ) 1, gM τ * gM t * kerH s τ t = gM τ * ∫ t in Ioc (0 : ℝ) 1, gM t * kerH s τ t
  rw [← integral_const_mul]
  congr 1
  funext t
  ring

theorem IM_eq_indM (s τ : ℝ) :
    ∫ t in Ioc (0 : ℝ) 1, gM t * kerH s τ t
      = ∫ t in Ioi (0 : ℝ), (Iic (1 : ℝ)).indicator gM t * kerH s τ t := by
  have e : (fun t : ℝ => (Iic (1 : ℝ)).indicator gM t * kerH s τ t)
      = (Iic (1 : ℝ)).indicator (fun t : ℝ => gM t * kerH s τ t) := by
    funext t
    by_cases h : t ∈ Iic (1 : ℝ)
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, zero_mul]
  rw [e, setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic]

theorem integrableOn_gF_IG {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    IntegrableOn (fun τ : ℝ => gF τ * ∫ t in Ioi (0 : ℝ), gF t * kerH s τ t) (Ioi 0) := by
  have hs2 : s < 2 := by linarith
  obtain ⟨C, hC0, hC⟩ := abs_gF_le_rpow (b := s / 2) (by linarith) (by linarith)
  have hp1 : s - 1 < 1 + s / 2 := by linarith
  have hp3 : 1 + s / 2 < 3 := by linarith
  have bK : ∀ τ : ℝ, 0 < τ → |∫ t in Ioi (0 : ℝ), gF t * kerH s τ t|
      ≤ s ^ 2 / 2 * C * (1 / (3 - (1 + s / 2)) + 1 / (1 + s / 2 + 1 - s)) * τ ^ (s / 2) := by
    intro τ hτ
    have h := integral_abs_kerH_le hs0.le hs2.le hτ hp1 hp3 continuousOn_gF hC0 hC
    rw [show 1 + s - (1 + s / 2) = s / 2 by ring] at h
    exact (abs_integral_le_integral_abs).trans h
  have hmeas : AEStronglyMeasurable (fun τ : ℝ => ∫ t in Ioi (0 : ℝ), gF t * kerH s τ t)
      ((volume : Measure ℝ).restrict (Ioi 0)) := by
    have hprod : AEStronglyMeasurable (fun p : ℝ × ℝ => gF p.2 * kerH s p.1 p.2)
        (((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).prod ((volume : Measure ℝ).restrict (Ioi (0 : ℝ)))) := by
      rw [Measure.prod_restrict]
      refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioi.prod measurableSet_Ioi)
      have m2 : MapsTo (fun q : ℝ × ℝ => q.2) (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) (Ioi 0) := fun q hq => hq.2
      exact (continuousOn_gF.comp continuous_snd.continuousOn m2).mul (continuous_kerH hs0.le).continuousOn
    exact hprod.integral_prod_right'
  refine Integrable.mono' ((integrableOn_gF_rpow hs0).const_mul
      (s ^ 2 / 2 * C * (1 / (3 - (1 + s / 2)) + 1 / (1 + s / 2 + 1 - s))))
    ((continuousOn_gF.aestronglyMeasurable measurableSet_Ioi).mul hmeas)
    (ae_restrict_of_forall_mem measurableSet_Ioi (fun τ hτ => ?_))
  have hτ0 : (0 : ℝ) < τ := hτ
  rw [Real.norm_eq_abs, abs_mul]
  calc |gF τ| * |∫ t in Ioi (0 : ℝ), gF t * kerH s τ t|
      ≤ |gF τ| * (s ^ 2 / 2 * C * (1 / (3 - (1 + s / 2)) + 1 / (1 + s / 2 + 1 - s)) * τ ^ (s / 2)) :=
        mul_le_mul_of_nonneg_left (bK τ hτ0) (abs_nonneg _)
    _ = s ^ 2 / 2 * C * (1 / (3 - (1 + s / 2)) + 1 / (1 + s / 2 + 1 - s)) * (|gF τ| * τ ^ (s / 2)) := by
        ring

theorem integrableOn_gM_IM {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    IntegrableOn (fun τ : ℝ => gM τ * ∫ t in Ioc (0 : ℝ) 1, gM t * kerH s τ t) (Ioc 0 1) := by
  have hs2 : s < 2 := by linarith
  obtain ⟨C, hC0, hC⟩ := abs_ind_gM_le (b := s / 2) (by linarith)
  have hφ : AEStronglyMeasurable ((Iic (1 : ℝ)).indicator gM) (volume.restrict (Ioi (0 : ℝ))) :=
    (measurable_gM.indicator measurableSet_Iic).aestronglyMeasurable
  have hp1 : s - 1 < 1 + s / 2 := by linarith
  have hp3 : 1 + s / 2 < 3 := by linarith
  have h1 : 0 < 3 - (1 + s / 2) := by linarith
  have h2 : 0 < 1 + s / 2 + 1 - s := by linarith
  have hK0 : 0 ≤ s ^ 2 / 2 * C * (1 / (3 - (1 + s / 2)) + 1 / (1 + s / 2 + 1 - s)) :=
    mul_nonneg (mul_nonneg (by positivity) hC0) (add_nonneg (one_div_nonneg.2 h1.le) (one_div_nonneg.2 h2.le))
  have bK : ∀ τ : ℝ, 0 < τ → |∫ t in Ioc (0 : ℝ) 1, gM t * kerH s τ t|
      ≤ s ^ 2 / 2 * C * (1 / (3 - (1 + s / 2)) + 1 / (1 + s / 2 + 1 - s)) * τ ^ (s / 2) := by
    intro τ hτ
    have h := integral_abs_kerH_le_m hs0.le hs2.le hτ hp1 hp3 hφ hC0 hC
    rw [show 1 + s - (1 + s / 2) = s / 2 by ring] at h
    rw [IM_eq_indM]
    exact (abs_integral_le_integral_abs).trans h
  have hmeas : AEStronglyMeasurable (fun τ : ℝ => ∫ t in Ioc (0 : ℝ) 1, gM t * kerH s τ t)
      ((volume : Measure ℝ).restrict (Ioc 0 1)) := by
    have hprod : AEStronglyMeasurable (fun p : ℝ × ℝ => gM p.2 * kerH s p.1 p.2)
        (((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)).prod ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1))) :=
      ((measurable_gM.comp measurable_snd).mul (continuous_kerH hs0.le).measurable).aestronglyMeasurable
    exact hprod.integral_prod_right'
  have hb : IntegrableOn (fun τ : ℝ => 3 * (s ^ 2 / 2 * C * (1 / (3 - (1 + s / 2)) + 1 / (1 + s / 2 + 1 - s)))
      * (Eb τ ^ 2 * τ ^ (s / 2 - 1))) (Ioc 0 1) :=
    (integrableOn_Eb_pow_rpow (k := 2) (a := s / 2 - 1) (by linarith)).const_mul _
  refine Integrable.mono' hb (measurable_gM.aestronglyMeasurable.mul hmeas)
    (ae_restrict_of_forall_mem measurableSet_Ioc (fun τ hτ => ?_))
  have hτ0 : (0 : ℝ) < τ := hτ.1
  have hτ1 : τ ≤ 1 := hτ.2
  have hg := gM_nonneg hτ0
  have hL := Lc_le_Eb hτ0 hτ1
  have hLp := Lc_pos hτ0 hτ1
  have hL2 : Lc τ ^ 2 ≤ Eb τ ^ 2 := pow_le_pow_left₀ hLp.le hL 2
  have hgE : gM τ * τ ^ (s / 2) ≤ 3 * (Eb τ ^ 2 * τ ^ (s / 2 - 1)) := by
    have e : gM τ * τ ^ (s / 2) = 3 * Lc τ ^ 2 * τ ^ (s / 2 - 1) := by
      have hτ' : τ ≠ 0 := hτ0.ne'
      rw [gM, Real.rpow_sub_one hτ']
      field_simp
      all_goals ring
    have hq : 0 ≤ τ ^ (s / 2 - 1) := Real.rpow_nonneg hτ0.le _
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_right hL2 hq]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hg]
  calc gM τ * |∫ t in Ioc (0 : ℝ) 1, gM t * kerH s τ t|
      ≤ gM τ * (s ^ 2 / 2 * C * (1 / (3 - (1 + s / 2)) + 1 / (1 + s / 2 + 1 - s)) * τ ^ (s / 2)) :=
        mul_le_mul_of_nonneg_left (bK τ hτ0) hg
    _ = (s ^ 2 / 2 * C * (1 / (3 - (1 + s / 2)) + 1 / (1 + s / 2 + 1 - s))) * (gM τ * τ ^ (s / 2)) := by
        ring
    _ ≤ (s ^ 2 / 2 * C * (1 / (3 - (1 + s / 2)) + 1 / (1 + s / 2 + 1 - s))) * (3 * (Eb τ ^ 2 * τ ^ (s / 2 - 1))) :=
        mul_le_mul_of_nonneg_left hgE hK0
    _ = 3 * (s ^ 2 / 2 * C * (1 / (3 - (1 + s / 2)) + 1 / (1 + s / 2 + 1 - s))) * (Eb τ ^ 2 * τ ^ (s / 2 - 1)) := by
        ring

/-! ## The bound -/

/-- **`|H(s) - H_M(s)| ≤ K s²`** on `0 < s ≤ 1`. -/
theorem HS_sub_HM_le : ∃ K : ℝ, ∀ s : ℝ, 0 < s → s ≤ 1 → |HS s - HM s| ≤ K * s ^ 2 := by
  obtain ⟨CG, hCG0, hCG⟩ := abs_gF_le_rpow (b := 1 / 4) (by norm_num) (by norm_num)
  obtain ⟨CD, hCD0, hCD⟩ := abs_gF_sub_ind_le
  obtain ⟨CI, hCI0, hCI⟩ := abs_ind_gM_le (b := 1 / 4) (by norm_num)
  have mI : AEStronglyMeasurable ((Iic (1 : ℝ)).indicator gM) (volume.restrict (Ioi (0 : ℝ))) :=
    (measurable_gM.indicator measurableSet_Iic).aestronglyMeasurable
  have mD : AEStronglyMeasurable (fun t : ℝ => gF t - (Iic (1 : ℝ)).indicator gM t)
      (volume.restrict (Ioi (0 : ℝ))) :=
    (continuousOn_gF.aestronglyMeasurable measurableSet_Ioi).sub mI
  set KG : ℝ := CG / 2 * (4 / 7 + 4 / 5) with hKG
  set KD : ℝ := CD / 2 * (4 / 11 + 4) with hKD
  have hKG0 : 0 ≤ KG := by rw [hKG]; positivity
  have hKD0 : 0 ≤ KD := by rw [hKD]; positivity
  -- the three fixed integrable majorants
  have m1 : IntegrableOn (fun τ : ℝ => τ ^ (-(1 / 2 : ℝ))) (Ioc 0 1) := integrableOn_rpow_Ioc01 (by norm_num)
  have m2 : IntegrableOn (fun τ : ℝ => gM τ * τ ^ (3 / 4 : ℝ)) (Ioc 0 1) := by
    refine Integrable.mono' ((integrableOn_Eb_pow_rpow (k := 2) (a := -(1 / 4 : ℝ)) (by norm_num)).const_mul 3)
      ((continuousOn_gM.mul (continuousOn_rpow_Ioi _)).mono Ioc_subset_Ioi_self |>.aestronglyMeasurable
        measurableSet_Ioc)
      (ae_restrict_of_forall_mem measurableSet_Ioc (fun τ hτ => ?_))
    have hτ0 : (0 : ℝ) < τ := hτ.1
    have hτ1 : τ ≤ 1 := hτ.2
    have hg := gM_nonneg hτ0
    have hL := Lc_le_Eb hτ0 hτ1
    have hLp := Lc_pos hτ0 hτ1
    have hL2 : Lc τ ^ 2 ≤ Eb τ ^ 2 := pow_le_pow_left₀ hLp.le hL 2
    have hp : 0 < τ ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hτ0 _
    have e : gM τ * τ ^ (3 / 4 : ℝ) = 3 * Lc τ ^ 2 * τ ^ (-(1 / 4 : ℝ)) := by
      have hτ' : τ ≠ 0 := hτ0.ne'
      rw [show (-(1 / 4 : ℝ)) = 3 / 4 - 1 by norm_num, Real.rpow_sub_one hτ', gM]
      field_simp
      all_goals ring
    have hq : 0 ≤ τ ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg hτ0.le _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hg hp.le), e]
    nlinarith [mul_le_mul_of_nonneg_right hL2 hq]
  have m3 : IntegrableOn (fun τ : ℝ => |gF τ| * τ ^ (3 / 4 : ℝ)) (Ioi 1) := by
    have h := (integrableOn_gF_rpow (s := 3 / 2) (by norm_num)).mono_set (Ioi_subset_Ioi zero_le_one)
    rw [show (3 / 2 : ℝ) / 2 = 3 / 4 by norm_num] at h
    exact h
  refine ⟨CD * KG * (∫ τ in Ioc (0 : ℝ) 1, τ ^ (-(1 / 2 : ℝ)))
      + KD * (∫ τ in Ioc (0 : ℝ) 1, gM τ * τ ^ (3 / 4 : ℝ))
      + KG * (∫ τ in Ioi (1 : ℝ), |gF τ| * τ ^ (3 / 4 : ℝ)), fun s hs0 hs1 => ?_⟩
  have hs2 : s < 2 := by linarith
  -- the inner bounds
  have bG : ∀ τ : ℝ, 0 < τ → |∫ t in Ioi (0 : ℝ), gF t * kerH s τ t| ≤ s ^ 2 * KG * τ ^ (s - 1 / 4) := by
    intro τ hτ
    have h := integral_abs_kerH_le hs0.le hs2.le hτ (by linarith : s - 1 < 1 + 1 / 4) (by norm_num)
      continuousOn_gF hCG0 hCG
    have hq : 1 / (1 + 1 / 4 + 1 - s) ≤ 4 / 5 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hpow : 0 ≤ τ ^ (1 + s - (1 + 1 / 4)) := Real.rpow_nonneg hτ.le _
    have e : (1 : ℝ) + s - (1 + 1 / 4) = s - 1 / 4 := by ring
    rw [e] at h hpow
    refine (abs_integral_le_integral_abs).trans (h.trans ?_)
    rw [hKG]
    have h7 : (1 : ℝ) / (3 - (1 + 1 / 4)) = 4 / 7 := by norm_num
    rw [h7]
    have : s ^ 2 / 2 * CG * (4 / 7 + 1 / (1 + 1 / 4 + 1 - s)) ≤ s ^ 2 / 2 * CG * (4 / 7 + 4 / 5) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith
  have bD : ∀ τ : ℝ, 0 < τ → |(∫ t in Ioi (0 : ℝ), gF t * kerH s τ t)
      - ∫ t in Ioc (0 : ℝ) 1, gM t * kerH s τ t| ≤ s ^ 2 * KD * τ ^ (3 / 4 + s) := by
    intro τ hτ
    have iG := integrableOn_kerH_mul hs0.le hs2.le hτ (by linarith : s - 1 < 1 + 1 / 4) (by norm_num)
      continuousOn_gF hCG0 hCG
    have iI := integrableOn_kerH_mul_m hs0.le hs2.le hτ (by linarith : s - 1 < 1 + 1 / 4) (by norm_num)
      mI hCI0 hCI
    have h := integral_abs_kerH_le_m hs0.le hs2.le hτ (by linarith : s - 1 < 1 / 4) (by norm_num) mD hCD0 hCD
    rw [IM_eq_indM, ← integral_sub iG iI]
    have ee : (fun t : ℝ => gF t * kerH s τ t - (Iic (1 : ℝ)).indicator gM t * kerH s τ t)
        = fun t : ℝ => (gF t - (Iic (1 : ℝ)).indicator gM t) * kerH s τ t := by
      funext t; ring
    rw [ee]
    have hq : 1 / (1 / 4 + 1 - s) ≤ 4 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have e : (1 : ℝ) + s - 1 / 4 = 3 / 4 + s := by ring
    rw [e] at h
    have hpow : 0 ≤ τ ^ (3 / 4 + s) := Real.rpow_nonneg hτ.le _
    refine (abs_integral_le_integral_abs).trans (h.trans ?_)
    rw [hKD]
    have h11 : (1 : ℝ) / (3 - 1 / 4) = 4 / 11 := by norm_num
    rw [h11]
    have : s ^ 2 / 2 * CD * (4 / 11 + 1 / (1 / 4 + 1 - s)) ≤ s ^ 2 / 2 * CD * (4 / 11 + 4) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith
  -- the decomposition
  have iFG := integrableOn_gF_IG hs0 hs1
  have iGM := integrableOn_gM_IM hs0 hs1
  have hsplitH : HS s = (∫ τ in Ioc (0 : ℝ) 1, gF τ * ∫ t in Ioi (0 : ℝ), gF t * kerH s τ t)
      + ∫ τ in Ioi (1 : ℝ), gF τ * ∫ t in Ioi (0 : ℝ), gF t * kerH s τ t := by
    have hU := setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (iFG.mono_set (Ioc_subset_Ioi_self : Ioc (0 : ℝ) 1 ⊆ Ioi 0))
      (iFG.mono_set (Ioi_subset_Ioi (zero_le_one : (0 : ℝ) ≤ 1)))
    rw [Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)] at hU
    rw [HS_eq_outer, hU]
  have hdiff : HS s - HM s = (∫ τ in Ioc (0 : ℝ) 1, (gF τ * ∫ t in Ioi (0 : ℝ), gF t * kerH s τ t)
        - gM τ * ∫ t in Ioc (0 : ℝ) 1, gM t * kerH s τ t)
      + ∫ τ in Ioi (1 : ℝ), gF τ * ∫ t in Ioi (0 : ℝ), gF t * kerH s τ t := by
    rw [hsplitH, HM_eq_outer, integral_sub (iFG.mono_set Ioc_subset_Ioi_self) iGM]
    ring
  -- the two estimates
  have est1 : |∫ τ in Ioc (0 : ℝ) 1, (gF τ * ∫ t in Ioi (0 : ℝ), gF t * kerH s τ t)
        - gM τ * ∫ t in Ioc (0 : ℝ) 1, gM t * kerH s τ t|
      ≤ ∫ τ in Ioc (0 : ℝ) 1, s ^ 2 * (CD * KG * τ ^ (-(1 / 2 : ℝ)) + KD * (gM τ * τ ^ (3 / 4 : ℝ))) := by
    rw [← Real.norm_eq_abs]
    have hmaj : IntegrableOn (fun τ : ℝ => s ^ 2 * (CD * KG * τ ^ (-(1 / 2 : ℝ))
        + KD * (gM τ * τ ^ (3 / 4 : ℝ)))) (Ioc 0 1) :=
      ((m1.const_mul (CD * KG)).add (m2.const_mul KD)).const_mul (s ^ 2)
    refine norm_integral_le_of_norm_le hmaj
      (ae_restrict_of_forall_mem measurableSet_Ioc (fun τ hτ => ?_))
    have hτ0 : (0 : ℝ) < τ := hτ.1
    have hτ1 : τ ≤ 1 := hτ.2
    have hg := gM_nonneg hτ0
    have a1 : |gF τ - gM τ| ≤ CD * τ ^ (-(1 / 4 : ℝ)) := by
      have h := hCD τ hτ0
      rwa [Set.indicator_of_mem (show τ ∈ Iic (1 : ℝ) from hτ1)] at h
    have a2 := bG τ hτ0
    have a3 := bD τ hτ0
    generalize hIG : (∫ t in Ioi (0 : ℝ), gF t * kerH s τ t) = IG at a2 a3 ⊢
    generalize hIM : (∫ t in Ioc (0 : ℝ) 1, gM t * kerH s τ t) = IM at a3 ⊢
    have r1 : τ ^ (s - 1 / 4) ≤ τ ^ (-(1 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge hτ0 hτ1 (by linarith)
    have r2 : τ ^ (3 / 4 + s) ≤ τ ^ (3 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hτ0 hτ1 (by linarith)
    have r3 : τ ^ (-(1 / 4 : ℝ)) * τ ^ (-(1 / 4 : ℝ)) = τ ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hτ0]; congr 1; norm_num
    have p1 : 0 ≤ τ ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg hτ0.le _
    have e : gF τ * IG - gM τ * IM = (gF τ - gM τ) * IG + gM τ * (IG - IM) := by ring
    rw [Real.norm_eq_abs, e]
    have b1 : |(gF τ - gM τ) * IG| ≤ CD * KG * τ ^ (-(1 / 2 : ℝ)) * s ^ 2 := by
      rw [abs_mul, ← r3]
      calc |gF τ - gM τ| * |IG| ≤ (CD * τ ^ (-(1 / 4 : ℝ))) * (s ^ 2 * KG * τ ^ (s - 1 / 4)) :=
            mul_le_mul a1 a2 (abs_nonneg _) (mul_nonneg hCD0 p1)
        _ ≤ (CD * τ ^ (-(1 / 4 : ℝ))) * (s ^ 2 * KG * τ ^ (-(1 / 4 : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left r1 (by positivity)) (mul_nonneg hCD0 p1)
        _ = CD * KG * (τ ^ (-(1 / 4 : ℝ)) * τ ^ (-(1 / 4 : ℝ))) * s ^ 2 := by ring
    have b2 : |gM τ * (IG - IM)| ≤ KD * (gM τ * τ ^ (3 / 4 : ℝ)) * s ^ 2 := by
      rw [abs_mul, abs_of_nonneg hg]
      calc gM τ * |IG - IM| ≤ gM τ * (s ^ 2 * KD * τ ^ (3 / 4 + s)) :=
            mul_le_mul_of_nonneg_left a3 hg
        _ ≤ gM τ * (s ^ 2 * KD * τ ^ (3 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left r2 (by positivity)) hg
        _ = KD * (gM τ * τ ^ (3 / 4 : ℝ)) * s ^ 2 := by ring
    calc |(gF τ - gM τ) * IG + gM τ * (IG - IM)|
        ≤ |(gF τ - gM τ) * IG| + |gM τ * (IG - IM)| := abs_add_le _ _
      _ ≤ CD * KG * τ ^ (-(1 / 2 : ℝ)) * s ^ 2 + KD * (gM τ * τ ^ (3 / 4 : ℝ)) * s ^ 2 := add_le_add b1 b2
      _ = s ^ 2 * (CD * KG * τ ^ (-(1 / 2 : ℝ)) + KD * (gM τ * τ ^ (3 / 4 : ℝ))) := by ring
  have est2 : |∫ τ in Ioi (1 : ℝ), gF τ * ∫ t in Ioi (0 : ℝ), gF t * kerH s τ t|
      ≤ ∫ τ in Ioi (1 : ℝ), s ^ 2 * (KG * (|gF τ| * τ ^ (3 / 4 : ℝ))) := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((m3.const_mul KG).const_mul (s ^ 2))
      (ae_restrict_of_forall_mem measurableSet_Ioi (fun τ hτ => ?_))
    have hτ1 : (1 : ℝ) < τ := hτ
    have hτ0 : (0 : ℝ) < τ := by linarith
    have a2 := bG τ hτ0
    have r : τ ^ (s - 1 / 4) ≤ τ ^ (3 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hτ1.le (by linarith)
    rw [Real.norm_eq_abs, abs_mul]
    calc |gF τ| * |∫ t in Ioi (0 : ℝ), gF t * kerH s τ t|
        ≤ |gF τ| * (s ^ 2 * KG * τ ^ (s - 1 / 4)) := mul_le_mul_of_nonneg_left a2 (abs_nonneg _)
      _ ≤ |gF τ| * (s ^ 2 * KG * τ ^ (3 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left r (by positivity)) (abs_nonneg _)
      _ = s ^ 2 * (KG * (|gF τ| * τ ^ (3 / 4 : ℝ))) := by ring
  have v1 : ∫ τ in Ioc (0 : ℝ) 1, s ^ 2 * (CD * KG * τ ^ (-(1 / 2 : ℝ)) + KD * (gM τ * τ ^ (3 / 4 : ℝ)))
      = s ^ 2 * (CD * KG * (∫ τ in Ioc (0 : ℝ) 1, τ ^ (-(1 / 2 : ℝ)))
        + KD * (∫ τ in Ioc (0 : ℝ) 1, gM τ * τ ^ (3 / 4 : ℝ))) := by
    rw [integral_const_mul, integral_add (m1.const_mul _) (m2.const_mul _), integral_const_mul,
      integral_const_mul]
  have v2 : ∫ τ in Ioi (1 : ℝ), s ^ 2 * (KG * (|gF τ| * τ ^ (3 / 4 : ℝ)))
      = s ^ 2 * (KG * (∫ τ in Ioi (1 : ℝ), |gF τ| * τ ^ (3 / 4 : ℝ))) := by
    rw [integral_const_mul, integral_const_mul]
  rw [hdiff]
  calc |(∫ τ in Ioc (0 : ℝ) 1, (gF τ * ∫ t in Ioi (0 : ℝ), gF t * kerH s τ t)
          - gM τ * ∫ t in Ioc (0 : ℝ) 1, gM t * kerH s τ t)
        + ∫ τ in Ioi (1 : ℝ), gF τ * ∫ t in Ioi (0 : ℝ), gF t * kerH s τ t|
      ≤ |∫ τ in Ioc (0 : ℝ) 1, (gF τ * ∫ t in Ioi (0 : ℝ), gF t * kerH s τ t)
          - gM τ * ∫ t in Ioc (0 : ℝ) 1, gM t * kerH s τ t|
        + |∫ τ in Ioi (1 : ℝ), gF τ * ∫ t in Ioi (0 : ℝ), gF t * kerH s τ t| := abs_add_le _ _
    _ ≤ _ := add_le_add est1 est2
    _ = _ := by rw [v1, v2]; ring

end Tower.C6
