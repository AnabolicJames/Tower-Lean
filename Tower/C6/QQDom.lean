import Mathlib
import Tower.C6.CuspBounds

/-!
# The dominations for `LimQQ`

`FQ(s, y) = P A₀² xm^{-s} - ct(y) e^{-πs/(6y)}` and `fQ = P A₀² - ct`, the integrand of `Q₀₀`.  With
`U = 1/(6y)`:

* on `(0, 1]`, under `RungC0` (`A₀ = 8U³ + C₀ - Â₂(U)/6`):
  `fQ = 6U² (P(iU) - 4) A₀² + 24U² (h² - 2(8U³ + C₀) h)`, `h = Â₂(U)/6` (`fQ_cusp`), so `|fQ| ≤ KQ0`
  (`fQ_bound_Ioc`) and `|FQ(s, ·)| ≤ KF0` for `0 ≤ s ≤ 1` (`FQ_bound_Ioc`);
* on `(1, ∞)`: `|FQ(s, y)| ≤ GQ(y)`, `GQ` integrable (`FQ_bound_Ioi`, `integrableOn_GQ`);
* `FQ(s, y) → fQ(y)` as `s → 0+` (`tendsto_FQ`), and `FQ(s, ·)` is continuous on `(0, ∞)`.
-/

namespace Tower.C6

open Real MeasureTheory Filter
open Tower.RV6 (xm xm_pos hasDerivAt_xm Pax Pax_pos continuousAt_Pax rpow_neg_le inv_xm_le qb Sq6_nonneg)

/-- The integrand of `LimQQ` at `s`. -/
noncomputable def FQ (s y : ℝ) : ℝ :=
  Pax y * A0 y ^ 2 * xm y ^ (-s) - ctQ y * Real.exp (-(π * s / (6 * y)))

/-- `P A₀² - ct`, the integrand of `Q₀₀`. -/
noncomputable def fQ (y : ℝ) : ℝ := Pax y * A0 y ^ 2 - ctQ y

theorem FQ_zero (y : ℝ) : FQ 0 y = fQ y := by
  unfold FQ fQ
  simp only [neg_zero, Real.rpow_zero, mul_zero, zero_div, Real.exp_zero, mul_one]

/-! ## Continuity and the pointwise limit -/

theorem continuousAt_ctQ {y : ℝ} (hy : 0 < y) : ContinuousAt ctQ y := by
  have hf : ctQ = fun t : ℝ => 24 * (1 / (6 * t)) ^ 2 * (8 * (1 / (6 * t)) ^ 3 + C0) ^ 2 :=
    funext ctQ_fricke
  have h6y : (6 : ℝ) * y ≠ 0 := (mul_pos (by norm_num) hy).ne'
  have c6 : ContinuousAt (fun t : ℝ => 6 * t) y := (continuous_const.mul continuous_id).continuousAt
  have cu : ContinuousAt (fun t : ℝ => 1 / (6 * t)) y := ContinuousAt.div continuousAt_const c6 h6y
  have c1 : ContinuousAt (fun t : ℝ => 24 * (1 / (6 * t)) ^ 2) y := (cu.pow 2).const_mul 24
  have c2 : ContinuousAt (fun t : ℝ => 8 * (1 / (6 * t)) ^ 3 + C0) y :=
    ((cu.pow 3).const_mul 8).add continuousAt_const
  have c3 : ContinuousAt (fun t : ℝ => (8 * (1 / (6 * t)) ^ 3 + C0) ^ 2) y := c2.pow 2
  have k : ContinuousAt (fun t : ℝ => 24 * (1 / (6 * t)) ^ 2 * (8 * (1 / (6 * t)) ^ 3 + C0) ^ 2) y :=
    c1.mul c3
  rw [hf]
  exact k

theorem continuousAt_FQ (s : ℝ) {y : ℝ} (hy : 0 < y) : ContinuousAt (FQ s) y := by
  have cP := continuousAt_Pax hy
  have cA := continuousAt_A0 hy
  have cx : ContinuousAt xm y := (hasDerivAt_xm hy).continuousAt
  have cr : ContinuousAt (fun t : ℝ => xm t ^ (-s)) y := cx.rpow_const (Or.inl (xm_pos y).ne')
  have cc := continuousAt_ctQ hy
  have h6y : (6 : ℝ) * y ≠ 0 := (mul_pos (by norm_num) hy).ne'
  have c6 : ContinuousAt (fun t : ℝ => 6 * t) y := (continuous_const.mul continuous_id).continuousAt
  have cq : ContinuousAt (fun t : ℝ => π * s / (6 * t)) y :=
    ContinuousAt.div continuousAt_const c6 h6y
  have cqn : ContinuousAt (fun t : ℝ => -(π * s / (6 * t))) y := cq.neg
  have ce0 := ContinuousAt.comp (g := Real.exp) (f := fun t : ℝ => -(π * s / (6 * t)))
    Real.continuous_exp.continuousAt cqn
  have ce : ContinuousAt (fun t : ℝ => Real.exp (-(π * s / (6 * t)))) y := ce0
  have k : ContinuousAt (fun t : ℝ => Pax t * A0 t ^ 2 * xm t ^ (-s)
      - ctQ t * Real.exp (-(π * s / (6 * t)))) y := ((cP.mul (cA.pow 2)).mul cr).sub (cc.mul ce)
  exact k

theorem continuousOn_FQ (s : ℝ) : ContinuousOn (FQ s) (Set.Ioi 0) :=
  fun _ hy => (continuousAt_FQ s (Set.mem_Ioi.mp hy)).continuousWithinAt

/-- `FQ(s, y) → fQ(y)` as `s → 0+`. -/
theorem tendsto_FQ (y : ℝ) :
    Tendsto (fun s : ℝ => FQ s y) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (fQ y)) := by
  have hc : Continuous (fun s : ℝ => Pax y * A0 y ^ 2 * Real.exp (Real.log (xm y) * -s)
      - ctQ y * Real.exp (-(π * s / (6 * y)))) := by fun_prop
  have ht := hc.tendsto 0
  simp only [neg_zero, mul_zero, zero_div, Real.exp_zero, mul_one] at ht
  refine (tendsto_nhdsWithin_of_tendsto_nhds ht).congr (fun s => ?_)
  show Pax y * A0 y ^ 2 * Real.exp (Real.log (xm y) * -s)
      - ctQ y * Real.exp (-(π * s / (6 * y))) = FQ s y
  unfold FQ
  rw [Real.rpow_def_of_pos (xm_pos y)]

/-! ## Constants -/

/-- `B₀ = |C₀| + K₂/6`. -/
noncomputable def B0 : ℝ := |C0| + K2 / 6

/-- `M_A = 8 + 216 B₀`. -/
noncomputable def MA : ℝ := 8 + 216 * B0

/-- `K_{P0} = 288 e^{π/3} S1g(1/6)`. -/
noncomputable def KP0 : ℝ := 288 * Real.exp (π / 3) * S1g (1 / 6)

/-- `K_{P1} = 288 S1g(1)`. -/
noncomputable def KP1 : ℝ := 288 * S1g 1

/-- `K_{Q0} = 6 K_{P0} M_A² 8!/(2π)⁸ + 4 K₂ (36 K₂ + 2 M_A) 5!/π⁵`. -/
noncomputable def KQ0 : ℝ :=
  6 * KP0 * MA ^ 2 * (40320 / (2 * π) ^ 8) + 4 * K2 * (36 * K2 + 2 * MA) * (120 / π ^ 5)

/-- `K_{F0} = K_{Q0} + 6 (4 + K_{P0}) M_A² K_x 8!/(2π)⁸`. -/
noncomputable def KF0 : ℝ := KQ0 + 6 * (4 + KP0) * MA ^ 2 * Kx * (40320 / (2 * π) ^ 8)

theorem K2_nonneg : 0 ≤ K2 := by
  unfold K2
  have hS := Sg_nonneg (1 / 6)
  have h1 : 0 ≤ 48960 * Sg (1 / 6) * Real.exp (π / 3) * (2 / π ^ 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hS) (Real.exp_pos _).le) (by positivity)
  exact div_nonneg h1 Real.pi_pos.le

theorem B0_nonneg : 0 ≤ B0 := by
  unfold B0
  have h1 := K2_nonneg
  have h2 := abs_nonneg C0
  linarith

theorem MA_nonneg : 0 ≤ MA := by
  unfold MA
  have h := B0_nonneg
  linarith

theorem KP0_nonneg : 0 ≤ KP0 := by
  unfold KP0
  exact mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) (S1g_nonneg _)

theorem KP1_nonneg : 0 ≤ KP1 := by
  unfold KP1
  exact mul_nonneg (by norm_num) (S1g_nonneg _)

theorem Kx_nonneg : 0 ≤ Kx := by
  unfold Kx
  exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) Sq6_nonneg)
    (Real.exp_pos _).le

/-! ## The cusp `0` -/

theorem U_ge {y : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) : 1 / 6 ≤ 1 / (6 * y) := by
  have h6y : (0 : ℝ) < 6 * y := mul_pos (by norm_num) hy.1
  exact one_div_le_one_div_of_le h6y (by linarith [hy.2])

theorem one_le_216U3 {U : ℝ} (hU6 : 1 / 6 ≤ U) : 1 ≤ 216 * U ^ 3 := by
  have h1 : (1 : ℝ) ≤ 6 * U := by linarith
  have h2 := mul_le_mul h1 h1 zero_le_one (by linarith)
  have h3 := mul_le_mul h2 h1 zero_le_one (by linarith)
  linarith

theorem exp_negpi_le_one {U : ℝ} (hU0 : 0 < U) : Real.exp (-π * U) ≤ 1 := by
  have h := mul_pos Real.pi_pos hU0
  calc Real.exp (-π * U) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
    _ = 1 := Real.exp_zero

theorem exp_neg2pi_le_one {U : ℝ} (hU0 : 0 < U) : Real.exp (-(2 * π) * U) ≤ 1 := by
  have h := mul_pos Real.pi_pos hU0
  calc Real.exp (-(2 * π) * U) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
    _ = 1 := Real.exp_zero

theorem A0_cusp_eq (hC : RungC0) {y : ℝ} (hy : 0 < y) :
    A0 y = 8 * (1 / (6 * y)) ^ 3 + C0 - Ahat2 (1 / (6 * y)) / 6 := by
  have hC' : C0f = C0 := hC
  rw [A0_fricke hy, hC']

theorem Ahat2_le_K2 {y : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) : |Ahat2 (1 / (6 * y))| ≤ K2 := by
  have hU6 := U_ge hy
  have hU0 : 0 < 1 / (6 * y) := lt_of_lt_of_le (by norm_num) hU6
  calc |Ahat2 (1 / (6 * y))| ≤ K2 * Real.exp (-π * (1 / (6 * y))) := Ahat2_le hU6
    _ ≤ K2 * 1 := mul_le_mul_of_nonneg_left (exp_negpi_le_one hU0) K2_nonneg
    _ = K2 := mul_one K2

/-- `|A₀(y)| ≤ M_A U³` on `(0, 1]`, under `RungC0`. -/
theorem A0_cusp_le (hC : RungC0) {y : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) :
    |A0 y| ≤ MA * (1 / (6 * y)) ^ 3 := by
  have hU6 := U_ge hy
  have hU0 : 0 < 1 / (6 * y) := lt_of_lt_of_le (by norm_num) hU6
  have hU3 : 0 ≤ (1 / (6 * y)) ^ 3 := pow_nonneg hU0.le 3
  have h216 := one_le_216U3 hU6
  have hAh := abs_le.mp (Ahat2_le_K2 hy)
  have hB := B0_nonneg
  have hBB : B0 * 1 ≤ B0 * (216 * (1 / (6 * y)) ^ 3) := mul_le_mul_of_nonneg_left h216 hB
  have hB0 : B0 = |C0| + K2 / 6 := rfl
  have hc1 := neg_abs_le C0
  have hc2 := le_abs_self C0
  rw [A0_cusp_eq hC hy.1, abs_le]
  unfold MA
  constructor <;> linarith [hAh.1, hAh.2]

/-- `|P(iU) - 4| ≤ K_{P0} e^{-2πU}` on `(0, 1]`. -/
theorem Pax_U_le {y : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) :
    |Pax (1 / (6 * y)) - 4| ≤ KP0 * Real.exp (-(2 * π) * (1 / (6 * y))) := by
  have hU6 := U_ge hy
  have h := Pax_tail (by norm_num : (0 : ℝ) < 1 / 6) hU6
  have e : Real.exp (-(2 * π * 1 * (1 / (6 * y) - 1 / 6)))
      = Real.exp (π / 3) * Real.exp (-(2 * π) * (1 / (6 * y))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [e] at h
  unfold KP0
  calc |Pax (1 / (6 * y)) - 4|
      ≤ 288 * (Real.exp (π / 3) * Real.exp (-(2 * π) * (1 / (6 * y))) * S1g (1 / 6)) := h
    _ = 288 * Real.exp (π / 3) * S1g (1 / 6) * Real.exp (-(2 * π) * (1 / (6 * y))) := by ring

/-- **`fQ` at the cusp `0`** (under `RungC0`). -/
theorem fQ_cusp (hC : RungC0) {y : ℝ} (hy : 0 < y) :
    fQ y = 6 * (1 / (6 * y)) ^ 2 * (Pax (1 / (6 * y)) - 4) * A0 y ^ 2
      + 24 * (1 / (6 * y)) ^ 2 * ((Ahat2 (1 / (6 * y)) / 6) ^ 2
        - 2 * (8 * (1 / (6 * y)) ^ 3 + C0) * (Ahat2 (1 / (6 * y)) / 6)) := by
  have hA := A0_cusp_eq hC hy
  unfold fQ
  rw [Pax_cusp hy, ctQ_fricke y, hA]
  ring

/-- The algebraic core of `fQ_bound_Ioc`. -/
theorem fQ_alg {U P4 A h : ℝ} (hU6 : 1 / 6 ≤ U) (hP : |P4| ≤ KP0 * Real.exp (-(2 * π) * U))
    (hA : |A| ≤ MA * U ^ 3) (hh : |h| ≤ K2 / 6 * Real.exp (-π * U)) :
    |6 * U ^ 2 * P4 * A ^ 2 + 24 * U ^ 2 * (h ^ 2 - 2 * (8 * U ^ 3 + C0) * h)| ≤ KQ0 := by
  have hU0 : 0 < U := lt_of_lt_of_le (by norm_num) hU6
  have hU2 : 0 ≤ U ^ 2 := sq_nonneg U
  have hU3 : 0 ≤ U ^ 3 := pow_nonneg hU0.le 3
  have h216 := one_le_216U3 hU6
  have hK2 := K2_nonneg
  have hB := B0_nonneg
  have hMA := MA_nonneg
  have hKP := KP0_nonneg
  have hB0 : B0 = |C0| + K2 / 6 := rfl
  -- the first term
  have hA2 : A ^ 2 ≤ (MA * U ^ 3) ^ 2 := sq_le_sq' (abs_le.mp hA).1 (abs_le.mp hA).2
  have e2pos := Real.exp_pos (-(2 * π) * U)
  have t1 : |6 * U ^ 2 * P4 * A ^ 2| ≤ 6 * KP0 * MA ^ 2 * (U ^ 8 * Real.exp (-(2 * π * U))) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6), abs_of_nonneg hU2,
      abs_of_nonneg (sq_nonneg A)]
    have s1 : 6 * U ^ 2 * |P4| ≤ 6 * U ^ 2 * (KP0 * Real.exp (-(2 * π) * U)) :=
      mul_le_mul_of_nonneg_left hP (mul_nonneg (by norm_num) hU2)
    have s2 := mul_le_mul s1 hA2 (sq_nonneg A)
      (mul_nonneg (mul_nonneg (by norm_num) hU2) (mul_nonneg hKP e2pos.le))
    have e : 6 * U ^ 2 * (KP0 * Real.exp (-(2 * π) * U)) * (MA * U ^ 3) ^ 2
        = 6 * KP0 * MA ^ 2 * (U ^ 8 * Real.exp (-(2 * π * U))) := by
      rw [neg_mul]
      ring
    linarith
  -- the second term
  have hE1 := exp_negpi_le_one hU0
  have hh1 : |h| ≤ K2 / 6 := le_trans hh (mul_le_of_le_one_right (by linarith) hE1)
  have hK2U := mul_le_mul_of_nonneg_left h216 hK2
  have hBB := mul_le_mul_of_nonneg_left h216 hB
  have hW0 : |8 * U ^ 3 + C0| ≤ 8 * U ^ 3 + |C0| := by
    calc |8 * U ^ 3 + C0| ≤ |8 * U ^ 3| + |C0| := abs_add_le _ _
      _ = 8 * U ^ 3 + |C0| := by rw [abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hU3)]
  have hW : |h| + 2 * |8 * U ^ 3 + C0| ≤ (36 * K2 + 2 * MA) * U ^ 3 := by
    unfold MA
    linarith
  have t2 : |24 * U ^ 2 * (h ^ 2 - 2 * (8 * U ^ 3 + C0) * h)|
      ≤ 4 * K2 * (36 * K2 + 2 * MA) * (U ^ 5 * Real.exp (-(π * U))) := by
    have e : 24 * U ^ 2 * (h ^ 2 - 2 * (8 * U ^ 3 + C0) * h)
        = 24 * U ^ 2 * h * (h - 2 * (8 * U ^ 3 + C0)) := by ring
    rw [e, abs_mul, abs_mul, abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 24) hU2)]
    have hd : |h - 2 * (8 * U ^ 3 + C0)| ≤ |h| + 2 * |8 * U ^ 3 + C0| := by
      calc |h - 2 * (8 * U ^ 3 + C0)| ≤ |h| + |2 * (8 * U ^ 3 + C0)| := abs_sub _ _
        _ = |h| + 2 * |8 * U ^ 3 + C0| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have s1 := mul_le_mul hh (le_trans hd hW) (abs_nonneg _)
      (mul_nonneg (by linarith : (0 : ℝ) ≤ K2 / 6) (Real.exp_pos _).le)
    have s2 := mul_le_mul_of_nonneg_left s1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 24) hU2)
    have e3 : 24 * U ^ 2 * (K2 / 6 * Real.exp (-π * U) * ((36 * K2 + 2 * MA) * U ^ 3))
        = 4 * K2 * (36 * K2 + 2 * MA) * (U ^ 5 * Real.exp (-(π * U))) := by
      rw [neg_mul]
      ring
    calc 24 * U ^ 2 * |h| * |h - 2 * (8 * U ^ 3 + C0)|
        = 24 * U ^ 2 * (|h| * |h - 2 * (8 * U ^ 3 + C0)|) := by ring
      _ ≤ 24 * U ^ 2 * (K2 / 6 * Real.exp (-π * U) * ((36 * K2 + 2 * MA) * U ^ 3)) := s2
      _ = 4 * K2 * (36 * K2 + 2 * MA) * (U ^ 5 * Real.exp (-(π * U))) := e3
  -- the two Gamma bounds
  have p8 := pow_exp_le 8 (by positivity : (0 : ℝ) < 2 * π) hU0.le
  have p5 := pow_exp_le 5 Real.pi_pos hU0.le
  have f8 : ((8 : ℕ).factorial : ℝ) = 40320 := by norm_num [Nat.factorial]
  have f5 : ((5 : ℕ).factorial : ℝ) = 120 := by norm_num [Nat.factorial]
  rw [f8] at p8
  rw [f5] at p5
  have c1 : 0 ≤ 6 * KP0 * MA ^ 2 := mul_nonneg (mul_nonneg (by norm_num) hKP) (sq_nonneg MA)
  have c2 : 0 ≤ 4 * K2 * (36 * K2 + 2 * MA) :=
    mul_nonneg (mul_nonneg (by norm_num) hK2) (by linarith)
  have u1 := mul_le_mul_of_nonneg_left p8 c1
  have u2 := mul_le_mul_of_nonneg_left p5 c2
  have htri := abs_add_le (6 * U ^ 2 * P4 * A ^ 2) (24 * U ^ 2 * (h ^ 2 - 2 * (8 * U ^ 3 + C0) * h))
  unfold KQ0
  linarith

/-- **`|fQ| ≤ KQ0` on `(0, 1]`** (under `RungC0`). -/
theorem fQ_bound_Ioc (hC : RungC0) {y : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) : |fQ y| ≤ KQ0 := by
  have hU6 := U_ge hy
  have hP := Pax_U_le hy
  have hA := A0_cusp_le hC hy
  have hh : |Ahat2 (1 / (6 * y)) / 6| ≤ K2 / 6 * Real.exp (-π * (1 / (6 * y))) := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    have h1 := Ahat2_le hU6
    have e : K2 / 6 * Real.exp (-π * (1 / (6 * y))) = K2 * Real.exp (-π * (1 / (6 * y))) / 6 := by
      ring
    rw [e]
    exact div_le_div_of_nonneg_right h1 (by norm_num)
  rw [fQ_cusp hC hy.1]
  exact fQ_alg hU6 hP hA hh

/-- **`|FQ(s, ·)| ≤ KF0` on `(0, 1]`** for `0 ≤ s ≤ 1` (under `RungC0`). -/
theorem FQ_bound_Ioc (hC : RungC0) {y s : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) : |FQ s y| ≤ KF0 := by
  have hy0 : 0 < y := hy.1
  have hU6 := U_ge hy
  have hU0 : 0 < 1 / (6 * y) := lt_of_lt_of_le (by norm_num) hU6
  have h6y : (0 : ℝ) < 6 * y := mul_pos (by norm_num) hy0
  have hE0 : 0 < Real.exp (-(π * s / (6 * y))) := Real.exp_pos _
  have hE1 : Real.exp (-(π * s / (6 * y))) ≤ 1 := by
    have h0 : 0 ≤ π * s / (6 * y) := div_nonneg (mul_nonneg Real.pi_pos.le hs0) h6y.le
    calc Real.exp (-(π * s / (6 * y))) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  have hdec : FQ s y = fQ y * Real.exp (-(π * s / (6 * y)))
      + Pax y * A0 y ^ 2 * (xm y ^ (-s) - Real.exp (-(π * s / (6 * y)))) := by
    unfold FQ fQ
    ring
  have hKP := KP0_nonneg
  have hKx := Kx_nonneg
  have hMA := MA_nonneg
  -- the first piece
  have hf := fQ_bound_Ioc hC hy
  have t1 : |fQ y * Real.exp (-(π * s / (6 * y)))| ≤ KQ0 := by
    rw [abs_mul, abs_of_pos hE0]
    calc |fQ y| * Real.exp (-(π * s / (6 * y))) ≤ KQ0 * 1 :=
          mul_le_mul hf hE1 hE0.le (le_trans (abs_nonneg _) hf)
      _ = KQ0 := mul_one KQ0
  -- the second piece
  have hPU := Pax_U_le hy
  have hPU4 : Pax (1 / (6 * y)) ≤ 4 + KP0 := by
    have h1 := (abs_le.mp hPU).2
    have h2 := mul_le_of_le_one_right hKP (exp_neg2pi_le_one hU0)
    linarith
  have hPy : Pax y ≤ 6 * (1 / (6 * y)) ^ 2 * (4 + KP0) := by
    rw [Pax_cusp hy0]
    exact mul_le_mul_of_nonneg_left hPU4 (mul_nonneg (by norm_num) (sq_nonneg _))
  have hPy0 : 0 ≤ Pax y := (Pax_pos hy0).le
  have hA := A0_cusp_le hC hy
  have hA2 : A0 y ^ 2 ≤ (MA * (1 / (6 * y)) ^ 3) ^ 2 := sq_le_sq' (abs_le.mp hA).1 (abs_le.mp hA).2
  have hPA : Pax y * A0 y ^ 2 ≤ 6 * (1 / (6 * y)) ^ 2 * (4 + KP0) * (MA * (1 / (6 * y)) ^ 3) ^ 2 :=
    mul_le_mul hPy hA2 (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (by linarith))
  have hPA0 : 0 ≤ Pax y * A0 y ^ 2 := mul_nonneg hPy0 (sq_nonneg _)
  have hx := xm_pole_le hy hs0 hs1
  have t2 : |Pax y * A0 y ^ 2 * (xm y ^ (-s) - Real.exp (-(π * s / (6 * y))))|
      ≤ 6 * (4 + KP0) * MA ^ 2 * Kx
        * ((1 / (6 * y)) ^ 8 * Real.exp (-(2 * π * (1 / (6 * y))))) := by
    rw [abs_mul, abs_of_nonneg hPA0]
    have s1 := mul_le_mul hPA hx (abs_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg
      (by norm_num) (sq_nonneg _)) (by linarith)) (sq_nonneg _))
    have e : 6 * (1 / (6 * y)) ^ 2 * (4 + KP0) * (MA * (1 / (6 * y)) ^ 3) ^ 2
          * (Kx * Real.exp (-(2 * π) * (1 / (6 * y))))
        = 6 * (4 + KP0) * MA ^ 2 * Kx
          * ((1 / (6 * y)) ^ 8 * Real.exp (-(2 * π * (1 / (6 * y))))) := by
      rw [neg_mul]
      ring
    linarith
  have p8 := pow_exp_le 8 (by positivity : (0 : ℝ) < 2 * π) hU0.le
  have f8 : ((8 : ℕ).factorial : ℝ) = 40320 := by norm_num [Nat.factorial]
  rw [f8] at p8
  have c1 : 0 ≤ 6 * (4 + KP0) * MA ^ 2 * Kx :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (sq_nonneg MA)) hKx
  have u1 := mul_le_mul_of_nonneg_left p8 c1
  have htri := abs_add_le (fQ y * Real.exp (-(π * s / (6 * y))))
    (Pax y * A0 y ^ 2 * (xm y ^ (-s) - Real.exp (-(π * s / (6 * y)))))
  rw [hdec]
  unfold KF0
  linarith

/-! ## The cusp `∞` -/

/-- The dominating function on `(1, ∞)`. -/
noncomputable def GQ (y : ℝ) : ℝ :=
  (4 + KP1) * KA ^ 2 * (Real.exp (-(4 * π) * y) + Real.exp (12 * qb 1) * Real.exp (-(3 * π) * y))
    + 2 / 2187 * y ^ (-(8 : ℝ)) + 4 * |C0| / 81 * y ^ (-(5 : ℝ)) + 2 * C0 ^ 2 / 3 * y ^ (-(2 : ℝ))

theorem integrableOn_GQ : IntegrableOn GQ (Set.Ioi 1) := by
  have h4 : -(4 * π) < 0 := by
    have := Real.pi_pos
    linarith
  have h3 : -(3 * π) < 0 := by
    have := Real.pi_pos
    linarith
  have i1 := integrableOn_exp_mul_Ioi h4 1
  have i2 := integrableOn_exp_mul_Ioi h3 1
  have r8 : IntegrableOn (fun t : ℝ => t ^ (-(8 : ℝ))) (Set.Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos
  have r5 : IntegrableOn (fun t : ℝ => t ^ (-(5 : ℝ))) (Set.Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos
  have r2 : IntegrableOn (fun t : ℝ => t ^ (-(2 : ℝ))) (Set.Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos
  have j0 : IntegrableOn (fun t : ℝ => Real.exp (-(4 * π) * t)
      + Real.exp (12 * qb 1) * Real.exp (-(3 * π) * t)) (Set.Ioi 1) :=
    Integrable.add i1 (Integrable.const_mul i2 (Real.exp (12 * qb 1)))
  have j1 : IntegrableOn (fun t : ℝ => (4 + KP1) * KA ^ 2 * (Real.exp (-(4 * π) * t)
      + Real.exp (12 * qb 1) * Real.exp (-(3 * π) * t))) (Set.Ioi 1) :=
    Integrable.const_mul j0 ((4 + KP1) * KA ^ 2)
  have j2 : IntegrableOn (fun t : ℝ => 2 / 2187 * t ^ (-(8 : ℝ))) (Set.Ioi 1) :=
    Integrable.const_mul r8 (2 / 2187)
  have j3 : IntegrableOn (fun t : ℝ => 4 * |C0| / 81 * t ^ (-(5 : ℝ))) (Set.Ioi 1) :=
    Integrable.const_mul r5 (4 * |C0| / 81)
  have j4 : IntegrableOn (fun t : ℝ => 2 * C0 ^ 2 / 3 * t ^ (-(2 : ℝ))) (Set.Ioi 1) :=
    Integrable.const_mul r2 (2 * C0 ^ 2 / 3)
  have hsum : IntegrableOn (fun t : ℝ => (4 + KP1) * KA ^ 2 * (Real.exp (-(4 * π) * t)
      + Real.exp (12 * qb 1) * Real.exp (-(3 * π) * t)) + 2 / 2187 * t ^ (-(8 : ℝ))
      + 4 * |C0| / 81 * t ^ (-(5 : ℝ)) + 2 * C0 ^ 2 / 3 * t ^ (-(2 : ℝ))) (Set.Ioi 1) :=
    Integrable.add (Integrable.add (Integrable.add j1 j2) j3) j4
  exact hsum

/-- `|ct(y)| ≤ (2/2187) y⁻⁸ + (4|C₀|/81) y⁻⁵ + (2C₀²/3) y⁻²`. -/
theorem ctQ_abs_le {y : ℝ} (hy : 0 < y) :
    |ctQ y| ≤ 2 / 2187 * y ^ (-(8 : ℝ)) + 4 * |C0| / 81 * y ^ (-(5 : ℝ))
      + 2 * C0 ^ 2 / 3 * y ^ (-(2 : ℝ)) := by
  have r8 : y ^ (-(8 : ℝ)) = 1 / y ^ 8 := by
    rw [Real.rpow_neg hy.le, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
  have r5 : y ^ (-(5 : ℝ)) = 1 / y ^ 5 := by
    rw [Real.rpow_neg hy.le, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
  have r2 : y ^ (-(2 : ℝ)) = 1 / y ^ 2 := by
    rw [Real.rpow_neg hy.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
  rw [r8, r5, r2]
  have a1 : |2 / (2187 * y ^ 8)| = 2 / 2187 * (1 / y ^ 8) := by
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / (2187 * y ^ 8))]
    ring
  have a2 : |4 * C0 / (81 * y ^ 5)| = 4 * |C0| / 81 * (1 / y ^ 5) := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_pos (by positivity : (0 : ℝ) < 81 * y ^ 5)]
    ring
  have a3 : |2 * C0 ^ 2 / (3 * y ^ 2)| = 2 * C0 ^ 2 / 3 * (1 / y ^ 2) := by
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * C0 ^ 2 / (3 * y ^ 2))]
    ring
  unfold ctQ
  calc |2 / (2187 * y ^ 8) + 4 * C0 / (81 * y ^ 5) + 2 * C0 ^ 2 / (3 * y ^ 2)|
      ≤ |2 / (2187 * y ^ 8)| + |4 * C0 / (81 * y ^ 5)| + |2 * C0 ^ 2 / (3 * y ^ 2)| :=
        abs_add_three _ _ _
    _ = 2 / 2187 * (1 / y ^ 8) + 4 * |C0| / 81 * (1 / y ^ 5) + 2 * C0 ^ 2 / 3 * (1 / y ^ 2) := by
        rw [a1, a2, a3]

/-- **`|FQ(s, y)| ≤ GQ(y)` for `y > 1`**, `0 ≤ s ≤ 1`. -/
theorem FQ_bound_Ioi {y s : ℝ} (hy : 1 < y) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : |FQ s y| ≤ GQ y := by
  have hy0 : 0 < y := lt_trans one_pos hy
  have h6y : (0 : ℝ) < 6 * y := mul_pos (by norm_num) hy0
  have hKP1 := KP1_nonneg
  -- `P`
  have hP := Pax_tail one_pos hy.le
  have hPpos := Pax_pos hy0
  have hEy : Real.exp (-(2 * π * 1 * (y - 1))) ≤ 1 := by
    have h0 : 0 ≤ 2 * π * 1 * (y - 1) := mul_nonneg (by positivity) (by linarith)
    calc Real.exp (-(2 * π * 1 * (y - 1))) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  have hP1 : Pax y ≤ 4 + KP1 := by
    have h1 := (abs_le.mp hP).2
    have h2 := mul_le_mul_of_nonneg_right hEy (S1g_nonneg 1)
    unfold KP1
    linarith
  -- `A₀`
  have hA := A0_tail hy.le
  have hA2 : A0 y ^ 2 ≤ KA ^ 2 * Real.exp (-(4 * π) * y) := by
    have h := sq_le_sq' (abs_le.mp hA).1 (abs_le.mp hA).2
    have e1 : Real.exp (-(4 * π) * y) = Real.exp (-(2 * π) * y) * Real.exp (-(2 * π) * y) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have e : (KA * Real.exp (-(2 * π) * y)) ^ 2 = KA ^ 2 * Real.exp (-(4 * π) * y) := by
      rw [e1]
      ring
    rw [e] at h
    exact h
  -- `xm^{-s}`
  have hX0 : 0 ≤ xm y ^ (-s) := Real.rpow_nonneg (xm_pos y).le _
  have hX : xm y ^ (-s) ≤ 1 + Real.exp (π * y + 12 * qb 1) := by
    have h1 := rpow_neg_le (xm_pos y) hs0 hs1
    have h2 := inv_xm_le hy.le
    linarith
  -- `ct`
  have hct := ctQ_abs_le hy0
  have hE0 : 0 < Real.exp (-(π * s / (6 * y))) := Real.exp_pos _
  have hE1 : Real.exp (-(π * s / (6 * y))) ≤ 1 := by
    have h0 : 0 ≤ π * s / (6 * y) := div_nonneg (mul_nonneg Real.pi_pos.le hs0) h6y.le
    calc Real.exp (-(π * s / (6 * y))) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  have t2 : |ctQ y * Real.exp (-(π * s / (6 * y)))| ≤ |ctQ y| := by
    rw [abs_mul, abs_of_pos hE0]
    exact mul_le_of_le_one_right (abs_nonneg _) hE1
  -- the first term
  have hPA : Pax y * A0 y ^ 2 ≤ (4 + KP1) * (KA ^ 2 * Real.exp (-(4 * π) * y)) :=
    mul_le_mul hP1 hA2 (sq_nonneg _) (by linarith)
  have hPA0 : 0 ≤ Pax y * A0 y ^ 2 := mul_nonneg hPpos.le (sq_nonneg _)
  have t1 : Pax y * A0 y ^ 2 * xm y ^ (-s)
      ≤ (4 + KP1) * (KA ^ 2 * Real.exp (-(4 * π) * y)) * (1 + Real.exp (π * y + 12 * qb 1)) :=
    mul_le_mul hPA hX hX0 (le_trans hPA0 hPA)
  have e3 : Real.exp (-(4 * π) * y) * Real.exp (π * y + 12 * qb 1)
      = Real.exp (12 * qb 1) * Real.exp (-(3 * π) * y) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have e4 : (4 + KP1) * (KA ^ 2 * Real.exp (-(4 * π) * y)) * (1 + Real.exp (π * y + 12 * qb 1))
      = (4 + KP1) * KA ^ 2 * (Real.exp (-(4 * π) * y)
        + Real.exp (-(4 * π) * y) * Real.exp (π * y + 12 * qb 1)) := by ring
  rw [e3] at e4
  have h1abs : |Pax y * A0 y ^ 2 * xm y ^ (-s)| = Pax y * A0 y ^ 2 * xm y ^ (-s) :=
    abs_of_nonneg (mul_nonneg hPA0 hX0)
  have htri := abs_sub (Pax y * A0 y ^ 2 * xm y ^ (-s)) (ctQ y * Real.exp (-(π * s / (6 * y))))
  unfold FQ GQ
  linarith

end Tower.C6
