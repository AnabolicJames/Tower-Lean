import Mathlib
import Tower.RV6.Defs
import Tower.RV6.BesselI
import Tower.RV6.BesselK
import Tower.RV6.BesselW
import Tower.RV6.BesselR
import Tower.RV6.BesselJ
import Tower.RV6.LadderA2
import Tower.RV6.MellinU
import Tower.RV5.Defs
import Tower.RV5.BesselR
import Tower.RV5.WalkInt
import Tower.RV5.LadderA2

/-!
# Five steps: the declarations of `Tower/RV6/MellinU.lean` that depend on the number of steps

Written by `tools/gen_rv5.py` from the six-step file; everything else is used from `Tower.RV6`.
-/

namespace Tower.RV5

open Real MeasureTheory

open Tower.RV6 (Bser Bser_nonneg abs_besselJ0_le_one besselI0 besselI0_mul_besselK0_le besselI0_pos
  besselI1 besselIK_exp_abs_le_small besselJ0 besselJ0_sq_le besselJE besselK0
  besselK0_le_kappa_exp besselK0_nonneg continuous_besselI0_exp continuous_besselI1
  continuous_besselIK_exp continuous_besselJ0 continuous_besselK0_exp exp_le_one_of_nonpos
  exp_neg_three_mul exp_neg_two_mul_exp_le integrable_mul_exp_of_bounds one_le_exp_of_pos)

/-- `I₀² K₀³ (e^u) ≤ κ e^{-3u}` for `u > 0`, `κ = e K₀(1)`: `(I₀ K₀)² ≤ t⁻²` and
`K₀(t) ≤ κ e^{-t} ≤ κ / t` for `t ≥ 1`. -/
theorem besselIK23_exp_abs_le_large {u : ℝ} (hu : 0 < u) :
    |besselI0 (Real.exp u) ^ 2 * besselK0 (Real.exp u) ^ 3|
      ≤ Real.exp 1 * besselK0 1 * Real.exp (-3 * u) := by
  have hE : 0 < Real.exp u := Real.exp_pos u
  have ht : 1 ≤ Real.exp u := one_le_exp_of_pos hu
  have hIK := besselI0_mul_besselK0_le hE
  have hnn : 0 ≤ besselI0 (Real.exp u) * besselK0 (Real.exp u) :=
    mul_nonneg (besselI0_pos _).le (besselK0_nonneg _)
  have h2 : (besselI0 (Real.exp u) * besselK0 (Real.exp u)) ^ 2 ≤ (1 / Real.exp u) ^ 2 :=
    pow_le_pow_left₀ hnn hIK 2
  have hK := besselK0_le_kappa_exp ht
  have hκ : 0 ≤ Real.exp 1 * besselK0 1 :=
    mul_nonneg (Real.exp_pos 1).le (besselK0_nonneg 1)
  have hle : Real.exp u ≤ Real.exp (Real.exp u) := by
    have h := Real.add_one_le_exp (Real.exp u)
    linarith
  have hinv : Real.exp (-Real.exp u) ≤ 1 / Real.exp u := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ hE hle
  have hK' : besselK0 (Real.exp u) ≤ Real.exp 1 * besselK0 1 * (1 / Real.exp u) :=
    le_trans hK (mul_le_mul_of_nonneg_left hinv hκ)
  have hK0 := besselK0_nonneg (Real.exp u)
  have e1 : besselI0 (Real.exp u) ^ 2 * besselK0 (Real.exp u) ^ 3
      = (besselI0 (Real.exp u) * besselK0 (Real.exp u)) ^ 2 * besselK0 (Real.exp u) := by ring
  have e2 : (1 / Real.exp u) ^ 2 * (Real.exp 1 * besselK0 1 * (1 / Real.exp u))
      = Real.exp 1 * besselK0 1 * Real.exp (-3 * u) := by
    rw [exp_neg_three_mul, Real.exp_neg]
    ring
  have hnn3 : 0 ≤ besselI0 (Real.exp u) ^ 2 * besselK0 (Real.exp u) ^ 3 :=
    mul_nonneg (pow_nonneg (besselI0_pos _).le 2) (pow_nonneg hK0 3)
  have hsq0 : 0 ≤ (1 / Real.exp u) ^ 2 := by positivity
  rw [abs_of_nonneg hnn3, e1, ← e2]
  exact mul_le_mul h2 hK' hK0 hsq0

theorem besselP_exp_abs_le_small {u : ℝ} (hu : u ≤ 0) :
    |besselI0 (Real.exp u) * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 5|
      ≤ Real.exp 1 ^ 2 * Bser 1 * 9375 * (2 - u) ^ 0 := by
  have ht : 0 < Real.exp u := Real.exp_pos u
  have h := R51_integrand_le_of_le_one ht (exp_le_one_of_nonpos hu)
  rw [abs_of_nonneg (R51_integrand_pos ht).le, pow_zero (2 - u),
    mul_one (Real.exp 1 ^ 2 * Bser 1 * 9375)]
  exact h

theorem besselP_exp_abs_le_large {u : ℝ} (hu : 0 < u) :
    |besselI0 (Real.exp u) * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 5|
      ≤ 27 / 8 * (Real.exp 1 * besselK0 1) ^ 4 * Real.exp (-3 * u) := by
  have ht : 0 < Real.exp u := Real.exp_pos u
  have h1 := R51_integrand_le (one_le_exp_of_pos hu)
  have h2 := exp_neg_two_mul_exp_le u
  have hκ : 0 ≤ (Real.exp 1 * besselK0 1) ^ 4 :=
    pow_nonneg (mul_nonneg (Real.exp_pos 1).le (besselK0_nonneg 1)) 4
  have h3 := mul_le_mul_of_nonneg_left h2 hκ
  have e : (Real.exp 1 * besselK0 1) ^ 4 * (27 / 8 * Real.exp (-3 * u))
      = 27 / 8 * (Real.exp 1 * besselK0 1) ^ 4 * Real.exp (-3 * u) := by ring
  rw [e] at h3
  rw [abs_of_nonneg (R51_integrand_pos ht).le]
  exact le_trans h1 h3

theorem besselJ0_pow_five_exp_abs_le_small (u : ℝ) :
    |besselJ0 (Real.exp u) ^ 5| ≤ 1 * (2 - u) ^ 0 := by
  have h := abs_besselJ0_le_one (Real.exp_pos u).le
  rw [abs_pow, pow_zero (2 - u), mul_one (1 : ℝ)]
  exact pow_le_one₀ (abs_nonneg _) h

/-- `|J₀(e^u)⁵| ≤ E(1)² e^{-2u}` for `u > 0`: `|J₀|⁵ ≤ (J₀²)²` and `J₀(t)² ≤ E(1)/t`. -/
theorem besselJ0_pow_five_exp_abs_le_large {u : ℝ} (hu : 0 < u) :
    |besselJ0 (Real.exp u) ^ 5| ≤ besselJE 1 ^ 2 * Real.exp (-2 * u) := by
  have ht : 1 ≤ Real.exp u := one_le_exp_of_pos hu
  have h := besselJ0_sq_le ht
  have hJ := abs_besselJ0_le_one (Real.exp_pos u).le
  have hnn : 0 ≤ besselJ0 (Real.exp u) * besselJ0 (Real.exp u) := mul_self_nonneg _
  have h2 : (besselJ0 (Real.exp u) * besselJ0 (Real.exp u)) ^ 2
      ≤ (besselJE 1 / Real.exp u) ^ 2 := pow_le_pow_left₀ hnn h 2
  have hexp : Real.exp (-2 * u) = Real.exp (-u) * Real.exp (-u) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have e2 : (besselJE 1 / Real.exp u) ^ 2 = besselJE 1 ^ 2 * Real.exp (-2 * u) := by
    rw [hexp, Real.exp_neg]
    ring
  have hsq : besselJ0 (Real.exp u) * besselJ0 (Real.exp u) = |besselJ0 (Real.exp u)| ^ 2 := by
    rw [sq_abs]
    ring
  have e1 : |besselJ0 (Real.exp u) ^ 5|
      = (besselJ0 (Real.exp u) * besselJ0 (Real.exp u)) ^ 2 * |besselJ0 (Real.exp u)| := by
    rw [abs_pow, hsq]
    ring
  rw [e1, ← e2]
  calc (besselJ0 (Real.exp u) * besselJ0 (Real.exp u)) ^ 2 * |besselJ0 (Real.exp u)|
      ≤ (besselJ0 (Real.exp u) * besselJ0 (Real.exp u)) ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left hJ (pow_nonneg hnn 2)
    _ = (besselJ0 (Real.exp u) * besselJ0 (Real.exp u)) ^ 2 := mul_one _
    _ ≤ (besselJE 1 / Real.exp u) ^ 2 := h2

theorem continuous_besselP_exp :
    Continuous (fun u : ℝ =>
      besselI0 (Real.exp u) * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 5) :=
  (continuous_besselI0_exp.mul (continuous_besselI1.comp Real.continuous_exp)).mul
    (continuous_besselK0_exp.pow 5)

theorem continuous_besselJ0_pow_five_exp :
    Continuous (fun u : ℝ => besselJ0 (Real.exp u) ^ 5) :=
  (continuous_besselJ0.comp Real.continuous_exp).pow 5

/-- `I₀(e^u)² K₀(e^u)³ e^{σu}` is integrable on `ℝ` for `0 < σ < 3`. -/
theorem integrable_besselIK23_exp {σ : ℝ} (hσ : 0 < σ) (hσ3 : σ < 3) :
    Integrable (fun u : ℝ =>
      besselI0 (Real.exp u) ^ 2 * besselK0 (Real.exp u) ^ 3 * Real.exp (σ * u)) :=
  integrable_mul_exp_of_bounds
    (g := fun u : ℝ => besselI0 (Real.exp u) ^ 2 * besselK0 (Real.exp u) ^ 3)
    (A := Real.exp 1 ^ 2) (B := Real.exp 1 * besselK0 1) (α := 3) (b := 3)
    (continuous_besselIK_exp 2 3).aestronglyMeasurable
    (pow_nonneg (Real.exp_pos 1).le 2)
    (fun _ hu => besselIK_exp_abs_le_small 2 3 hu)
    (fun _ hu => besselIK23_exp_abs_le_large hu) hσ hσ3

/-- `(I₀ I₁ K₀⁵)(e^u) e^{σu}` is integrable on `ℝ` for `0 < σ < 3`. -/
theorem integrable_besselP_exp {σ : ℝ} (hσ : 0 < σ) (hσ3 : σ < 3) :
    Integrable (fun u : ℝ =>
      besselI0 (Real.exp u) * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 5
        * Real.exp (σ * u)) :=
  integrable_mul_exp_of_bounds
    (g := fun u : ℝ =>
      besselI0 (Real.exp u) * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 5)
    (A := Real.exp 1 ^ 2 * Bser 1 * 9375) (B := 27 / 8 * (Real.exp 1 * besselK0 1) ^ 4) (α := 3)
    (b := 0)
    continuous_besselP_exp.aestronglyMeasurable
    (mul_nonneg (mul_nonneg (pow_nonneg (Real.exp_pos 1).le 2) (Bser_nonneg zero_le_one))
      (by norm_num))
    (fun _ hu => besselP_exp_abs_le_small hu)
    (fun _ hu => besselP_exp_abs_le_large hu) hσ hσ3

/-- `J₀(e^u)⁵ e^{σu}` is integrable on `ℝ` for `0 < σ < 2`.  (The fifth power decays like
`t^{-5/2}`; the bound used here is `t^{-2}`, which is enough for `0 < σ < 1`.) -/
theorem integrable_besselJ0_pow_five_exp {σ : ℝ} (hσ : 0 < σ) (hσ2 : σ < 2) :
    Integrable (fun u : ℝ => besselJ0 (Real.exp u) ^ 5 * Real.exp (σ * u)) :=
  integrable_mul_exp_of_bounds
    (g := fun u : ℝ => besselJ0 (Real.exp u) ^ 5)
    (A := 1) (B := besselJE 1 ^ 2) (α := 2) (b := 0)
    continuous_besselJ0_pow_five_exp.aestronglyMeasurable
    zero_le_one
    (fun u _ => besselJ0_pow_five_exp_abs_le_small u)
    (fun _ hu => besselJ0_pow_five_exp_abs_le_large hu) hσ hσ2

end Tower.RV5
