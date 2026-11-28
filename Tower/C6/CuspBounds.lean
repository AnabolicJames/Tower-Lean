import Mathlib
import Tower.C6.CuspA0
import Tower.RV6.BMBounds
import Tower.RV6.FrickeAx
import Tower.RV6.QSeries
import Tower.RV6.EtaForm
import Tower.RV6.XMod
import Tower.RV6.ModAxis

/-!
# The bounds at both cusps for `LimQQ`

Every estimate that the dominated-convergence proof of `LimQQ` needs, with `U = 1/(6y)`:

* `Pax_tail`: `|P(iy) - 4| ≤ 288 e^{-2π(y - y₀)} Σ|σ₁(n)| e^{-2πny₀}` (`E₂ = 1 - 24 S₁`);
* `A0_tail`: `|A₀(y)| ≤ K_A e^{-2πy}` for `y ≥ 1`;
* `Ahat2_le`: `|Â₂(U)| ≤ K₂ e^{-πU}` for `U ≥ 1/6`;
* `xm_pole_le`: `|xm(y)^{-s} - e^{-πsU}| ≤ K_x e^{-2πU}` for `0 < y ≤ 1`, `0 ≤ s ≤ 1` (the steps of `pole_part_le`);
* `ctQ_fricke`: `ct(y) = 24U²(8U³ + C₀)²`; `Pax_cusp`: `P(iy) = 6U² P(iU)`;
* `hasDerivAt_A0`: `A₀' = -g₄` (from `zhouA`).
-/

namespace Tower.C6

open Real MeasureTheory Filter
open Tower.RV6 (qa sig g4 ghatE xm xm_pos Pax Pax_fricke E2im_eq_qa qa_abs_le_tail_at sig_abs_le
  sig_zero_or abs_g4_le S3c qb qb_anti qb_nonneg Wq abs_Wq_le log_xm_fricke abs_expm1_le_mul
  sigq_abs_le sigq_zero_or Sq6)

/-- `w^k e^{-cw} ≤ k!/c^k` for `c > 0`, `w ≥ 0`. -/
theorem pow_exp_le (k : ℕ) {c w : ℝ} (hc : 0 < c) (hw : 0 ≤ w) :
    w ^ k * Real.exp (-(c * w)) ≤ (k.factorial : ℝ) / c ^ k := by
  have hx : 0 ≤ c * w := mul_nonneg hc.le hw
  have h := Real.pow_div_factorial_le_exp (c * w) hx k
  have hf : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hck : 0 < c ^ k := pow_pos hc k
  rw [div_le_iff₀ hf] at h
  have hEE : Real.exp (c * w) * Real.exp (-(c * w)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h3 := mul_le_mul_of_nonneg_right h (Real.exp_pos (-(c * w))).le
  rw [le_div_iff₀ hck]
  have e1 : w ^ k * Real.exp (-(c * w)) * c ^ k = (c * w) ^ k * Real.exp (-(c * w)) := by ring
  rw [e1]
  have e2 : Real.exp (c * w) * (k.factorial : ℝ) * Real.exp (-(c * w)) = (k.factorial : ℝ) := by
    linear_combination (k.factorial : ℝ) * hEE
  linarith

/-! ## `P` at the cusp `∞` -/

/-- `Σ |σ₁(n)| e^{-2πn y₀}`. -/
noncomputable def S1g (y0 : ℝ) : ℝ := ∑' n : ℕ, |sig 1 n| * Real.exp (-(2 * π * (n : ℝ) * y0))

theorem S1g_nonneg (y0 : ℝ) : 0 ≤ S1g y0 := by
  unfold S1g
  exact tsum_nonneg (fun n => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)

theorem qa1_tail {u0 u v : ℝ} (hu0 : 0 < u0) (hu : u0 ≤ u) (hv : u ≤ v) :
    |qa (sig 1) v| ≤ Real.exp (-(2 * π * 1 * (u - u0))) * S1g u0 := by
  have h := qa_abs_le_tail_at (sig_abs_le 1) 1 (sig_zero_or 1) hu0 (le_trans hu hv)
  have he : Real.exp (-(2 * π * 1 * (v - u0))) ≤ Real.exp (-(2 * π * 1 * (u - u0))) := by
    apply Real.exp_le_exp.mpr
    have hm : 2 * π * 1 * u ≤ 2 * π * 1 * v := mul_le_mul_of_nonneg_left hv (by positivity)
    linarith
  calc |qa (sig 1) v| ≤ Real.exp (-(2 * π * 1 * (v - u0))) * S1g u0 := h
    _ ≤ Real.exp (-(2 * π * 1 * (u - u0))) * S1g u0 := mul_le_mul_of_nonneg_right he (S1g_nonneg u0)

/-- `P(iy) = 4 + 24 (S₁(y) - 2S₁(2y) + 3S₁(3y) - 6S₁(6y))`. -/
theorem Pax_eq_qa {y : ℝ} (hy : 0 < y) :
    Pax y = 4 + 24 * (qa (sig 1) y - 2 * qa (sig 1) (2 * y) + 3 * qa (sig 1) (3 * y)
      - 6 * qa (sig 1) (6 * y)) := by
  unfold Pax
  rw [E2im_eq_qa hy, E2im_eq_qa (by positivity : (0 : ℝ) < 2 * y),
    E2im_eq_qa (by positivity : (0 : ℝ) < 3 * y), E2im_eq_qa (by positivity : (0 : ℝ) < 6 * y)]
  ring

/-- `|P(iy) - 4| ≤ 288 e^{-2π(y - y₀)} S1g(y₀)` for `0 < y₀ ≤ y`. -/
theorem Pax_tail {y0 y : ℝ} (hy0 : 0 < y0) (hy : y0 ≤ y) :
    |Pax y - 4| ≤ 288 * (Real.exp (-(2 * π * 1 * (y - y0))) * S1g y0) := by
  have hy' : 0 < y := lt_of_lt_of_le hy0 hy
  rw [Pax_eq_qa hy']
  have q1 := abs_le.mp (qa1_tail hy0 hy (le_refl y))
  have q2 := abs_le.mp (qa1_tail hy0 hy (by linarith : y ≤ 2 * y))
  have q3 := abs_le.mp (qa1_tail hy0 hy (by linarith : y ≤ 3 * y))
  have q6 := abs_le.mp (qa1_tail hy0 hy (by linarith : y ≤ 6 * y))
  rw [abs_le]
  constructor <;> linarith [q1.1, q1.2, q2.1, q2.2, q3.1, q3.2, q6.1, q6.2]

/-- `P(iy) = 6U² P(iU)`, `U = 1/(6y)`. -/
theorem Pax_cusp {y : ℝ} (hy : 0 < y) : Pax y = 6 * (1 / (6 * y)) ^ 2 * Pax (1 / (6 * y)) := by
  have hw : 0 < 1 / (6 * y) := by positivity
  have h := Pax_fricke hw
  have e1 : 1 / (6 * (1 / (6 * y))) = y := by
    rw [mul_one_div, one_div_div]
    ring
  rw [e1] at h
  exact h

/-! ## `A₀` at the cusp `∞`, and its derivative -/

/-- `K_A = 640 S3c e^{2π}/(2π)`. -/
noncomputable def KA : ℝ := 640 * S3c * Real.exp (2 * π) / (2 * π)

/-- `|A₀(y)| ≤ K_A e^{-2πy}` for `y ≥ 1`. -/
theorem A0_tail {y : ℝ} (hy : 1 ≤ y) : |A0 y| ≤ KA * Real.exp (-(2 * π) * y) := by
  have ha : -(2 * π) < 0 := by
    have := Real.pi_pos
    linarith
  have hi : IntegrableOn (fun t : ℝ => 640 * S3c * Real.exp (2 * π) * Real.exp (-(2 * π) * t))
      (Set.Ioi y) :=
    Integrable.const_mul (integrableOn_exp_mul_Ioi ha y) _
  have hb : ∀ᵐ t ∂(volume.restrict (Set.Ioi y)),
      ‖g4 t‖ ≤ 640 * S3c * Real.exp (2 * π) * Real.exp (-(2 * π) * t) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => ?_)
    have ht1 : 1 ≤ t := le_trans hy (Set.mem_Ioi.mp ht).le
    rw [Real.norm_eq_abs]
    have h := abs_g4_le ht1
    have e : Real.exp (-(2 * π * 1 * (t - 1))) = Real.exp (2 * π) * Real.exp (-(2 * π) * t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [e] at h
    linarith
  have hn := norm_integral_le_of_norm_le hi hb
  rw [integral_const_mul, integral_exp_mul_Ioi ha y] at hn
  unfold A0
  rw [← Real.norm_eq_abs]
  calc ‖∫ t in Set.Ioi y, g4 t‖
      ≤ 640 * S3c * Real.exp (2 * π) * (-Real.exp (-(2 * π) * y) / -(2 * π)) := hn
    _ = KA * Real.exp (-(2 * π) * y) := by
        unfold KA
        ring

/-- `A₀' = -g₄` on `(0, ∞)`, from `zhouA`. -/
theorem hasDerivAt_A0 {y : ℝ} (hy : 0 < y) : HasDerivAt A0 (-g4 y) y := by
  have h := (hasDerivAt_ajF_xm hy).const_mul (8 / π ^ 3)
  have hp3 : π ^ 3 ≠ 0 := (pow_pos Real.pi_pos 3).ne'
  have hinv : π ^ 3 * (π ^ 3)⁻¹ = 1 := mul_inv_cancel₀ hp3
  have e : 8 / π ^ 3 * (-(π ^ 3 / 8) * g4 y) = -g4 y := by
    linear_combination (-(g4 y)) * hinv
  rw [e] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hy] with t ht
  have ht0 : 0 < t := ht
  rw [zhouA t ht0]
  linear_combination (-(A0 t)) * hinv

theorem continuousAt_A0 {y : ℝ} (hy : 0 < y) : ContinuousAt A0 y :=
  (hasDerivAt_A0 hy).continuousAt

/-! ## `Â₂` at the cusp `∞` -/

/-- `|u² ĝ(iu)| ≤ 48960 Sg(1/6) e^{π/3} (2/π²) e^{-πu}` for `u ≥ 1/6`. -/
theorem hU_le_exp {u : ℝ} (hu : 1 / 6 ≤ u) :
    |hU u| ≤ 48960 * Sg (1 / 6) * Real.exp (π / 3) * (2 / π ^ 2) * Real.exp (-π * u) := by
  have hu0 : 0 < u := lt_of_lt_of_le (by norm_num) hu
  have hg := ghatE_tail (by norm_num : (0 : ℝ) < 1 / 6) hu
  have hp := pow_exp_le 2 Real.pi_pos hu0.le
  have f2 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
  rw [f2] at hp
  have e : Real.exp (-(2 * π * 1 * (u - 1 / 6)))
      = Real.exp (π / 3) * Real.exp (-(π * u)) * Real.exp (-π * u) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [e] at hg
  have hS := Sg_nonneg (1 / 6)
  have hE1 := Real.exp_pos (π / 3)
  have hE2 := Real.exp_pos (-π * u)
  have hC : 0 ≤ 48960 * Sg (1 / 6) * Real.exp (π / 3) * Real.exp (-π * u) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hS) hE1.le) hE2.le
  unfold hU
  rw [abs_mul, abs_of_nonneg (sq_nonneg u)]
  calc u ^ 2 * |ghatE u|
      ≤ u ^ 2 * (48960 * (Real.exp (π / 3) * Real.exp (-(π * u)) * Real.exp (-π * u) * Sg (1 / 6))) :=
        mul_le_mul_of_nonneg_left hg (sq_nonneg u)
    _ = 48960 * Sg (1 / 6) * Real.exp (π / 3) * Real.exp (-π * u) * (u ^ 2 * Real.exp (-(π * u))) := by
        ring
    _ ≤ 48960 * Sg (1 / 6) * Real.exp (π / 3) * Real.exp (-π * u) * (2 / π ^ 2) :=
        mul_le_mul_of_nonneg_left hp hC
    _ = 48960 * Sg (1 / 6) * Real.exp (π / 3) * (2 / π ^ 2) * Real.exp (-π * u) := by ring

/-- `K₂ = 48960 Sg(1/6) e^{π/3} (2/π²)/π`. -/
noncomputable def K2 : ℝ := 48960 * Sg (1 / 6) * Real.exp (π / 3) * (2 / π ^ 2) / π

/-- `|Â₂(U)| ≤ K₂ e^{-πU}` for `U ≥ 1/6`. -/
theorem Ahat2_le {U : ℝ} (hU6 : 1 / 6 ≤ U) : |Ahat2 U| ≤ K2 * Real.exp (-π * U) := by
  have ha : -π < 0 := by
    have := Real.pi_pos
    linarith
  have hi : IntegrableOn (fun u : ℝ => 48960 * Sg (1 / 6) * Real.exp (π / 3) * (2 / π ^ 2)
      * Real.exp (-π * u)) (Set.Ioi U) :=
    Integrable.const_mul (integrableOn_exp_mul_Ioi ha U) _
  have hb : ∀ᵐ u ∂(volume.restrict (Set.Ioi U)),
      ‖hU u‖ ≤ 48960 * Sg (1 / 6) * Real.exp (π / 3) * (2 / π ^ 2) * Real.exp (-π * u) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi (fun u hu => ?_)
    rw [Real.norm_eq_abs]
    exact hU_le_exp (le_trans hU6 (Set.mem_Ioi.mp hu).le)
  have hn := norm_integral_le_of_norm_le hi hb
  rw [integral_const_mul, integral_exp_mul_Ioi ha U] at hn
  unfold Ahat2
  rw [← Real.norm_eq_abs]
  calc ‖∫ u in Set.Ioi U, hU u‖
      ≤ 48960 * Sg (1 / 6) * Real.exp (π / 3) * (2 / π ^ 2) * (-Real.exp (-π * U) / -π) := hn
    _ = K2 * Real.exp (-π * U) := by
        unfold K2
        ring

/-! ## `xm^{-s}` against `e^{-πsU}` at the cusp `0` -/

/-- `K_x = 12 e^{12 qb(1/6)} Sq6 e^{π/3}`. -/
noncomputable def Kx : ℝ := 12 * Real.exp (12 * qb (1 / 6)) * Sq6 * Real.exp (π / 3)

/-- `|xm(y)^{-s} - e^{-πs/(6y)}| ≤ K_x e^{-2π/(6y)}` for `0 < y ≤ 1`, `0 ≤ s ≤ 1`. -/
theorem xm_pole_le {y s : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    |xm y ^ (-s) - Real.exp (-(π * s / (6 * y)))| ≤ Kx * Real.exp (-(2 * π) * (1 / (6 * y))) := by
  have hy0 : 0 < y := hy.1
  have hy1 : y ≤ 1 := hy.2
  have h6y : (0 : ℝ) < 6 * y := mul_pos (by norm_num) hy0
  have hw : 0 < 1 / (6 * y) := one_div_pos.mpr h6y
  have hw6 : 1 / 6 ≤ 1 / (6 * y) := one_div_le_one_div_of_le h6y (by linarith)
  have hA : xm y ^ (-s)
      = Real.exp (-(π * s / (6 * y))) * Real.exp (3 * s * Wq (1 / (6 * y))) := by
    rw [Real.rpow_def_of_pos (xm_pos y), log_xm_fricke hy0, ← Real.exp_add]
    congr 1
    ring
  have hE0 : 0 < Real.exp (-(π * s / (6 * y))) := Real.exp_pos _
  have hE1 : Real.exp (-(π * s / (6 * y))) ≤ 1 := by
    have h0 : 0 ≤ π * s / (6 * y) := div_nonneg (mul_nonneg Real.pi_pos.le hs0) h6y.le
    calc Real.exp (-(π * s / (6 * y))) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  have hB : |xm y ^ (-s) - Real.exp (-(π * s / (6 * y)))|
      ≤ |Real.exp (3 * s * Wq (1 / (6 * y))) - 1| := by
    rw [hA]
    have e : Real.exp (-(π * s / (6 * y))) * Real.exp (3 * s * Wq (1 / (6 * y)))
          - Real.exp (-(π * s / (6 * y)))
        = Real.exp (-(π * s / (6 * y))) * (Real.exp (3 * s * Wq (1 / (6 * y))) - 1) := by ring
    rw [e, abs_mul, abs_of_pos hE0]
    exact mul_le_of_le_one_left (abs_nonneg _) hE1
  have hW := abs_Wq_le hw
  have hq := qb_anti (by norm_num : (0 : ℝ) < 1 / 6) hw6
  have hqn := qb_nonneg (1 / (6 * y))
  have hC1 := abs_expm1_le_mul (3 * s * Wq (1 / (6 * y)))
  have hsW := mul_le_mul_of_nonneg_right hs1 (abs_nonneg (Wq (1 / (6 * y))))
  have habs : |3 * s * Wq (1 / (6 * y))| ≤ 12 * qb (1 / (6 * y)) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_nonneg hs0]
    linarith
  have hexp : Real.exp |3 * s * Wq (1 / (6 * y))| ≤ Real.exp (12 * qb (1 / 6)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hC : |Real.exp (3 * s * Wq (1 / (6 * y))) - 1|
      ≤ 12 * qb (1 / (6 * y)) * Real.exp (12 * qb (1 / 6)) :=
    le_trans hC1 (mul_le_mul habs hexp (Real.exp_pos _).le (by linarith))
  have hT := qa_abs_le_tail_at sigq_abs_le 1 sigq_zero_or (by norm_num : (0 : ℝ) < 1 / 6) hw6
  have hqT : qb (1 / (6 * y)) ≤ Real.exp (-(2 * π * 1 * (1 / (6 * y) - 1 / 6))) * Sq6 :=
    le_trans (le_abs_self _) hT
  have e2 : Real.exp (-(2 * π * 1 * (1 / (6 * y) - 1 / 6)))
      = Real.exp (π / 3) * Real.exp (-(2 * π) * (1 / (6 * y))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [e2] at hqT
  have hK : 0 ≤ 12 * Real.exp (12 * qb (1 / 6)) := by positivity
  have h3 := mul_le_mul_of_nonneg_left hqT hK
  unfold Kx
  calc |xm y ^ (-s) - Real.exp (-(π * s / (6 * y)))|
      ≤ 12 * qb (1 / (6 * y)) * Real.exp (12 * qb (1 / 6)) := le_trans hB hC
    _ = 12 * Real.exp (12 * qb (1 / 6)) * qb (1 / (6 * y)) := by ring
    _ ≤ 12 * Real.exp (12 * qb (1 / 6)) * (Real.exp (π / 3) * Real.exp (-(2 * π) * (1 / (6 * y)))
        * Sq6) := h3
    _ = 12 * Real.exp (12 * qb (1 / 6)) * Sq6 * Real.exp (π / 3)
        * Real.exp (-(2 * π) * (1 / (6 * y))) := by ring

/-! ## The counterterm at the cusp `0` -/

/-- `ct(y) = 24U²(8U³ + C₀)²`, `U = 1/(6y)`. -/
theorem ctQ_fricke (y : ℝ) : ctQ y = 24 * (1 / (6 * y)) ^ 2 * (8 * (1 / (6 * y)) ^ 3 + C0) ^ 2 := by
  unfold ctQ
  ring

end Tower.C6
