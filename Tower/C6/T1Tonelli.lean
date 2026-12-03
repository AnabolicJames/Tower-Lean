import Mathlib
import Tower.C6.T1Sums

/-!
# The Gram rung, step 11 (part 3): the Tonelli identity of `T1`

Every finite partial sum of `|t1Phi · y|` is bounded by `hT (a+2) x (1/y) · mnS 0 b y / y^{a+2}` (`sum_abs_t1Phi_le`), and
this is dominated by the integrable majorant `t1K a b x · (y e^{-πy} + e^π e^{-πy})` (`t1Maj_le`: at small `y` the tower is
exponentially small and `mnS` grows polynomially, at large `y` the roles are exchanged).  So the integrals of `|t1Phi p|`
are summable (`summable_integral_abs_t1Phi`), the same holds for `t1Psi` (the absolute integrals agree term by term), and
the two series may be integrated term by term:

**`tonelli_T1`**: for `0 < x ≤ 1`,
`∫₀^∞ hT_{a+2}(x, 1/y) / y^{a+2} · SBs a b β y dy = ∫₀^∞ H_{a+1}(β, 1/u) / u^{a+2} · twr b 0 x u du`.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

theorem W2_nonneg (N : ℕ) : 0 ≤ W2 N :=
  tsum_nonneg (fun q => mul_nonneg (inv_nonneg.mpr (pow_nonneg (by positivity) _))
    (inv_nonneg.mpr (pow_nonneg (by positivity) _)))

/-- The tower factor of the terms of `T1`. -/
noncomputable def t1F (a : ℕ) (x y : ℝ) (q : ℕ × ℕ) : ℝ :=
  ((q.2 : ℝ) + x) ^ (a + 1) * Real.exp (-(2 * π * ((q.1 : ℝ) + 1) * ((q.2 : ℝ) + x) / y))

/-- The majorant of the `S2` factor (the terms of `mnS 0 b`). -/
noncomputable def t1G (b : ℕ) (y : ℝ) (q : ℕ × ℕ) : ℝ := ((q.1 : ℝ) + 1) ^ 0 * ((q.2 : ℝ) + 1) ^ b * ew y q

theorem t1F_nonneg (a : ℕ) {x : ℝ} (hx0 : 0 < x) (y : ℝ) (q : ℕ × ℕ) : 0 ≤ t1F a x y q := by
  have hA : 0 ≤ (q.2 : ℝ) + x := by have := Nat.cast_nonneg (α := ℝ) q.2; linarith
  exact mul_nonneg (pow_nonneg hA _) (Real.exp_pos _).le

theorem t1G_nonneg (b : ℕ) (y : ℝ) (q : ℕ × ℕ) : 0 ≤ t1G b y q :=
  mul_nonneg (mul_nonneg (pow_nonneg (by positivity) _) (pow_nonneg (by positivity) _)) (ew_pos _ _).le

theorem abs_t1Phi_le (a b : ℕ) {x : ℝ} (hx0 : 0 < x) (β : ℝ) (p : (ℕ × ℕ) × (ℕ × ℕ)) {y : ℝ} (hy : 0 < y) :
    |t1Phi a b x β p y| ≤ t1F a x y p.1 * t1G b y p.2 / y ^ (a + 2) := by
  have hF0 := t1F_nonneg a hx0 y p.1
  have hG := abs_coef_le (pow_nonneg (by positivity : (0 : ℝ) ≤ (p.2.2 : ℝ) + 1) b)
    (abs_trigK_le (a + 1) (2 * π * ((p.2.1 : ℝ) + 1) * β))
    (by have := Nat.cast_nonneg (α := ℝ) p.2.1; linarith : (1 : ℝ) ≤ (p.2.1 : ℝ) + 1)
    (Real.exp_pos (-(2 * π * ((p.2.1 : ℝ) + 1) * ((p.2.2 : ℝ) + 1) * y))).le
  have hform : t1Phi a b x β p y = t1F a x y p.1
      * (((p.2.2 : ℝ) + 1) ^ b * trigK (a + 1) (2 * π * ((p.2.1 : ℝ) + 1) * β) / ((p.2.1 : ℝ) + 1)
        * Real.exp (-(2 * π * ((p.2.1 : ℝ) + 1) * ((p.2.2 : ℝ) + 1) * y))) / y ^ (a + 2) := by
    unfold t1Phi t1F
    rw [div_mul_eq_div_div]
    ring
  have hyn : 0 < y ^ (a + 2) := pow_pos hy _
  have hGe : t1G b y p.2 = ((p.2.2 : ℝ) + 1) ^ b * Real.exp (-(2 * π * ((p.2.1 : ℝ) + 1) * ((p.2.2 : ℝ) + 1) * y)) := by
    unfold t1G ew
    rw [pow_zero, one_mul]
  rw [hform, abs_div, abs_of_pos hyn, abs_mul (t1F a x y p.1), abs_of_nonneg hF0, hGe]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hG hF0) hyn.le

theorem hT_eq_tsum_t1F (a : ℕ) (x : ℝ) {y : ℝ} (hy : 0 < y) : hT (a + 2) x y⁻¹ = ∑' q, t1F a x y q := by
  unfold hT t1F
  refine tsum_congr (fun q => ?_)
  rw [div_eq_mul_inv, show a + 2 - 1 = a + 1 by omega]

theorem summable_norm_t1F (a : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) {y : ℝ} (hy : 0 < y) :
    Summable (fun q : ℕ × ℕ => ‖t1F a x y q‖) := by
  refine (summable_tw 0 (a + 1) hx0 ⟨le_refl x, hx1⟩ (inv_pos.mpr hy)).congr (fun q => ?_)
  rw [Real.norm_of_nonneg (t1F_nonneg a hx0 y q)]
  unfold t1F
  have e : 2 * π * ((q.1 : ℝ) + 1) * y⁻¹ * ((q.2 : ℝ) + x) = 2 * π * ((q.1 : ℝ) + 1) * ((q.2 : ℝ) + x) / y := by
    rw [div_eq_mul_inv]
    ring
  rw [e, pow_zero, one_mul]

theorem summable_norm_t1G (b : ℕ) {y : ℝ} (hy : 0 < y) : Summable (fun q : ℕ × ℕ => ‖t1G b y q‖) := by
  refine (summable_mn 0 b hy).congr (fun q => ?_)
  rw [Real.norm_of_nonneg (t1G_nonneg b y q)]
  rfl

/-- **Finite partial sums of `|t1Phi · y|`.** -/
theorem sum_abs_t1Phi_le (a b : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (β : ℝ) {y : ℝ} (hy : 0 < y)
    (u : Finset ((ℕ × ℕ) × (ℕ × ℕ))) :
    ∑ p ∈ u, |t1Phi a b x β p y| ≤ hT (a + 2) x y⁻¹ * mnS 0 b y / y ^ (a + 2) := by
  have hfn := summable_norm_t1F a hx0 hx1 hy
  have hgn := summable_norm_t1G b hy
  have hsum := summable_mul_of_summable_norm hfn hgn
  have hprod := tsum_mul_tsum_of_summable_norm hfn hgn
  have hyn : 0 < y ^ (a + 2) := pow_pos hy _
  have h1 : ∑ p ∈ u, |t1Phi a b x β p y| ≤ ∑ p ∈ u, t1F a x y p.1 * t1G b y p.2 / y ^ (a + 2) :=
    Finset.sum_le_sum (fun p _ => abs_t1Phi_le a b hx0 β p hy)
  rw [← Finset.sum_div] at h1
  have h2 : ∑ p ∈ u, t1F a x y p.1 * t1G b y p.2 ≤ ∑' z : (ℕ × ℕ) × (ℕ × ℕ), t1F a x y z.1 * t1G b y z.2 :=
    hsum.sum_le_tsum u (fun z _ => mul_nonneg (t1F_nonneg a hx0 y z.1) (t1G_nonneg b y z.2))
  have eM : mnS 0 b y = ∑' q, t1G b y q := rfl
  rw [hT_eq_tsum_t1F a x hy, eM, hprod]
  exact h1.trans (div_le_div_of_nonneg_right h2 hyn.le)

/-! ### The integrable majorant -/

theorem maj_alg1 {T E F W P y : ℝ} (hP : 0 < P) (hy : 0 < y) (m n : ℕ) :
    T * E * (F / (P * y) ^ m * W) / y ^ n = T * (F / P ^ m * W) * (y⁻¹ ^ (n + m) * E) := by
  rw [mul_pow, inv_pow, pow_add]
  have hPm : P ^ m ≠ 0 := pow_ne_zero _ hP.ne'
  have hym : y ^ m ≠ 0 := pow_ne_zero _ hy.ne'
  have hyn : y ^ n ≠ 0 := pow_ne_zero _ hy.ne'
  first
    | (field_simp; done)
    | (field_simp; ring)

theorem maj_alg2 {F X W M E P y : ℝ} (hP : 0 < P) (hy : 0 < y) (n : ℕ) :
    F / (P * y⁻¹) ^ (n + 1) * X * W * (M * E) / y ^ n = F / P ^ (n + 1) * X * W * M * (y ^ 1 * E) := by
  rw [mul_pow, inv_pow, pow_succ y n]
  have hPm : P ^ (n + 1) ≠ 0 := pow_ne_zero _ hP.ne'
  have hyn : y ^ n ≠ 0 := pow_ne_zero _ hy.ne'
  have hy0 : y ≠ 0 := hy.ne'
  first
    | (field_simp; done)
    | (field_simp; ring)

/-- The constant of the majorant. -/
noncomputable def t1K (a b : ℕ) (x : ℝ) : ℝ :=
  twU 0 (a + 1) x (1 / 2) * (((b + 2).factorial : ℝ) / (2 * π) ^ (b + 2) * W2 (b + 2))
      * (((a + 2 + (b + 2)).factorial : ℝ) / (π * x) ^ (a + 2 + (b + 2)))
    + ((a + 2 + 1).factorial : ℝ) / (2 * π) ^ (a + 2 + 1) * (x ^ 2)⁻¹ * W2 (a + 2 + 1) * mnS 0 b (1 / 2)

/-- **The majorant** of `hT (a+2) x (1/y) · mnS 0 b y / y^{a+2}`. -/
theorem t1Maj_le (a b : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) {y : ℝ} (hy : 0 < y) :
    hT (a + 2) x y⁻¹ * mnS 0 b y / y ^ (a + 2)
      ≤ t1K a b x * (y ^ 1 * Real.exp (-(π * y)) + Real.exp π * Real.exp (-(π * y))) := by
  have hP : 0 < 2 * π := mul_pos two_pos Real.pi_pos
  have hyi : 0 < y⁻¹ := inv_pos.mpr hy
  have hT0 : 0 ≤ hT (a + 2) x y⁻¹ := hT_nonneg (a + 2) hx0 y⁻¹
  have hM0 : 0 ≤ mnS 0 b y := mnS_nonneg 0 b y
  have hU0 : 0 ≤ twU 0 (a + 1) x (1 / 2) := twU_nonneg 0 (a + 1) x (1 / 2)
  have hW1 : 0 ≤ W2 (b + 2) := W2_nonneg _
  have hW2 : 0 ≤ W2 (a + 2 + 1) := W2_nonneg _
  have hMh : 0 ≤ mnS 0 b (1 / 2) := mnS_nonneg 0 b (1 / 2)
  have hF1 : 0 ≤ ((b + 2).factorial : ℝ) / (2 * π) ^ (b + 2) * W2 (b + 2) :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) (pow_nonneg hP.le _)) hW1
  have hK1 : 0 ≤ twU 0 (a + 1) x (1 / 2) * (((b + 2).factorial : ℝ) / (2 * π) ^ (b + 2) * W2 (b + 2))
      * (((a + 2 + (b + 2)).factorial : ℝ) / (π * x) ^ (a + 2 + (b + 2))) :=
    mul_nonneg (mul_nonneg hU0 hF1) (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (mul_pos Real.pi_pos hx0).le _))
  have hK2 : 0 ≤ ((a + 2 + 1).factorial : ℝ) / (2 * π) ^ (a + 2 + 1) * (x ^ 2)⁻¹ * W2 (a + 2 + 1) * mnS 0 b (1 / 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (pow_nonneg hP.le _))
      (inv_nonneg.mpr (pow_nonneg hx0.le 2))) hW2) hMh
  have hE : 0 ≤ Real.exp (-(π * y)) := (Real.exp_pos _).le
  have hyE : 0 ≤ y ^ 1 * Real.exp (-(π * y)) := mul_nonneg (pow_nonneg hy.le 1) hE
  have hpE : 0 ≤ Real.exp π * Real.exp (-(π * y)) := mul_nonneg (Real.exp_pos π).le hE
  have hyn : 0 < y ^ (a + 2) := pow_pos hy _
  have hTt : hT (a + 2) x y⁻¹ = twr 0 (a + 1) x y⁻¹ := by
    rw [hT_eq_tw, show a + 2 - 1 = a + 1 by omega]
  unfold t1K
  rcases le_total y 1 with hy1 | hy1
  · have hY : 1 ≤ y⁻¹ := (one_le_inv₀ hy).mpr hy1
    have h1 : hT (a + 2) x y⁻¹ ≤ twU 0 (a + 1) x (1 / 2) * Real.exp (-(π * x * y⁻¹)) := by
      rw [hTt]
      exact (le_abs_self _).trans ((abs_tw_le 0 (a + 1) hx0 ⟨le_refl x, hx1⟩ hyi).trans (twU_le 0 (a + 1) hx0 hY))
    have h2 := mnS_zero_le_poly b hy
    have hEx : 0 ≤ Real.exp (-(π * x * y⁻¹)) := (Real.exp_pos _).le
    have h3 : hT (a + 2) x y⁻¹ * mnS 0 b y ≤ twU 0 (a + 1) x (1 / 2) * Real.exp (-(π * x * y⁻¹))
        * (((b + 2).factorial : ℝ) / (2 * π * y) ^ (b + 2) * W2 (b + 2)) :=
      mul_le_mul h1 h2 hM0 (mul_nonneg hU0 hEx)
    have h4 := div_le_div_of_nonneg_right h3 hyn.le
    rw [maj_alg1 hP hy (b + 2) (a + 2)] at h4
    have h5 := pow_mul_exp_le (a + 2 + (b + 2)) (mul_pos Real.pi_pos hx0) hyi.le
    have h6 := mul_le_mul_of_nonneg_left h5 (mul_nonneg hU0 hF1)
    have hbig : 1 ≤ y ^ 1 * Real.exp (-(π * y)) + Real.exp π * Real.exp (-(π * y)) := by
      have e1 : Real.exp π * Real.exp (-(π * y)) = Real.exp (π + -(π * y)) := (Real.exp_add _ _).symm
      have e2 := Real.add_one_le_exp (π + -(π * y))
      have e3 : 0 ≤ π + -(π * y) := by nlinarith [Real.pi_pos]
      rw [e1]
      linarith
    have h7 := mul_le_mul_of_nonneg_left hbig (add_nonneg hK1 hK2)
    linarith
  · have h1 := twr_zero_le_poly (a + 1) hx0 hx1 hyi
    rw [show a + 1 + 2 = a + 2 + 1 by omega, ← hTt] at h1
    have h2 := mnS_le 0 b hy1
    have h3 : hT (a + 2) x y⁻¹ * mnS 0 b y
        ≤ ((a + 2 + 1).factorial : ℝ) / (2 * π * y⁻¹) ^ (a + 2 + 1) * (x ^ 2)⁻¹ * W2 (a + 2 + 1)
          * (mnS 0 b (1 / 2) * Real.exp (-(π * y))) :=
      mul_le_mul h1 h2 hM0 (hT0.trans h1)
    have h4 := div_le_div_of_nonneg_right h3 hyn.le
    rw [maj_alg2 hP hy (a + 2)] at h4
    have h8 := mul_nonneg hK1 hyE
    have h9 := mul_nonneg (add_nonneg hK1 hK2) hpE
    nlinarith [h4, h8, h9]

/-! ### Interchange -/

theorem summable_integral_abs_t1Phi (a b : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (β : ℝ) :
    Summable (fun p : (ℕ × ℕ) × (ℕ × ℕ) => ∫ y in Ioi (0 : ℝ), |t1Phi a b x β p y|) := by
  have hmaj := integrableOn_PiB (t1K a b x) 1
  refine summable_of_sum_le (c := ∫ y in Ioi (0 : ℝ),
      t1K a b x * (y ^ 1 * Real.exp (-(π * y)) + Real.exp π * Real.exp (-(π * y))))
    (fun p => integral_nonneg (fun y => abs_nonneg _)) (fun u => ?_)
  rw [← integral_finset_sum u (fun p _ => (integrableOn_t1Phi a b hx0 β p).abs)]
  refine integral_mono_of_nonneg ?_ hmaj ?_
  · exact (ae_restrict_iff' measurableSet_Ioi).mpr
      (Eventually.of_forall (fun y _ => Finset.sum_nonneg (fun p _ => abs_nonneg _)))
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall (fun y hy => ?_))
    exact (sum_abs_t1Phi_le a b hx0 hx1 β hy u).trans (t1Maj_le a b hx0 hx1 hy)

/-- **The Tonelli identity of `T1`.** -/
theorem tonelli_T1 (a b : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (β : ℝ) :
    ∫ y in Ioi (0 : ℝ), hT (a + 2) x y⁻¹ / y ^ (a + 2) * SBs a b β y
      = ∫ u in Ioi (0 : ℝ), Hq (a + 1) β u⁻¹ / u ^ (a + 2) * twr b 0 x u := by
  have hS := summable_integral_abs_t1Phi a b hx0 hx1 β
  have hSn : Summable (fun p => ∫ y in Ioi (0 : ℝ), ‖t1Phi a b x β p y‖) := by
    simpa only [Real.norm_eq_abs] using hS
  have hSn' : Summable (fun p => ∫ u in Ioi (0 : ℝ), ‖t1Psi a b x β p u‖) := by
    simp only [Real.norm_eq_abs]
    exact hS.congr (fun p => integral_abs_t1Phi_eq a b hx0 β p)
  have h1 := integral_tsum_of_summable_integral_norm (fun p => integrableOn_t1Phi a b hx0 β p) hSn
  have h2 := integral_tsum_of_summable_integral_norm (fun p => integrableOn_t1Psi a b hx0 β p) hSn'
  calc ∫ y in Ioi (0 : ℝ), hT (a + 2) x y⁻¹ / y ^ (a + 2) * SBs a b β y
      = ∫ y in Ioi (0 : ℝ), ∑' p, t1Phi a b x β p y :=
        setIntegral_congr_fun measurableSet_Ioi (fun y hy => ((hasSum_t1Phi a b hx0 hx1 β hy).tsum_eq).symm)
    _ = ∑' p, ∫ y in Ioi (0 : ℝ), t1Phi a b x β p y := h1.symm
    _ = ∑' p, ∫ u in Ioi (0 : ℝ), t1Psi a b x β p u := tsum_congr (fun p => integral_t1Phi_eq a b hx0 β p)
    _ = ∫ u in Ioi (0 : ℝ), ∑' p, t1Psi a b x β p u := h2
    _ = ∫ u in Ioi (0 : ℝ), Hq (a + 1) β u⁻¹ / u ^ (a + 2) * twr b 0 x u :=
        setIntegral_congr_fun measurableSet_Ioi (fun u hu => (hasSum_t1Psi a b hx0 hx1 β hu).tsum_eq)

end Tower.C6
