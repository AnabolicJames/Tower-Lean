import Mathlib
import Tower.C6.QQLadder
import Tower.RV6.BMReduce
import Tower.RV6.MellinSeries
import Tower.RV6.Bilin

/-!
# The polar part of `LimQQ` as a Gamma integral

* `integral_exp_div_pow`: `∫₀^∞ e^{-a/y} y^{-(n+2)} dy = n!/a^{n+1}` (`y = 1/u`, then `∫₀^∞ e^{-au} uⁿ du`);
* **`pole_ctQ`**: `∫₀^∞ ct(y) e^{-πs/(6y)} dy = (256/π⁷) poleQ(s)` for `s > 0`, with three Gamma integrals
  (`n = 6, 3, 0`, `a = πs/6`) and `C₀ = 4ζ(3)/π³`.

So `LimQQ` is the statement that `∫₀^∞ (P A₀² xm^{-s} - ct(y) e^{-πs/(6y)}) dy → ∫₀^∞ (P A₀² - ct)`, the
analogue of `limBM` in part 1, where `xm(y)^{-s}` and `e^{-πs/(6y)}` agree to `O(s e^{-π/(3y)})` at the cusp `0`.
-/

namespace Tower.C6

open Real MeasureTheory
open Tower.RV6 (integral_exp_mul_pow image_inv_Ioi_zero integral_lin3)

/-- `∫₀^∞ e^{-a/y} / y^{n+2} dy = n!/a^{n+1}` for `a > 0`. -/
theorem integral_exp_div_pow {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ∫ y in Set.Ioi (0 : ℝ), Real.exp (-(a / y)) / y ^ (n + 2) = (n.factorial : ℝ) / a ^ (n + 1) := by
  have hderiv : ∀ u ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun u : ℝ => u⁻¹) (-(u ^ 2)⁻¹) (Set.Ioi 0) u :=
    fun u hu => (hasDerivAt_inv (Set.mem_Ioi.mp hu).ne').hasDerivWithinAt
  have hinj : Set.InjOn (fun u : ℝ => u⁻¹) (Set.Ioi 0) := fun u _ v _ h => inv_injective h
  have hcv := integral_image_eq_integral_abs_deriv_smul
    (f' := fun u : ℝ => -(u ^ 2)⁻¹) measurableSet_Ioi hderiv hinj
    (fun y : ℝ => Real.exp (-(a / y)) / y ^ (n + 2))
  rw [image_inv_Ioi_zero] at hcv
  simp only [smul_eq_mul] at hcv
  have hcv' : ∫ y in Set.Ioi (0 : ℝ), Real.exp (-(a / y)) / y ^ (n + 2)
      = ∫ u in Set.Ioi (0 : ℝ), |-(u ^ 2)⁻¹| * (Real.exp (-(a / u⁻¹)) / u⁻¹ ^ (n + 2)) := hcv
  rw [hcv', ← integral_exp_mul_pow ha n]
  refine setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
  have hu0 : 0 < u := Set.mem_Ioi.mp hu
  show |-(u ^ 2)⁻¹| * (Real.exp (-(a / u⁻¹)) / u⁻¹ ^ (n + 2)) = Real.exp (-(a * u)) * u ^ n
  have h1 : a / u⁻¹ = a * u := div_inv_eq_mul a u
  have hinv : u ^ 2 * (u ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_pos hu0 2).ne'
  rw [abs_neg, abs_of_pos (inv_pos.mpr (pow_pos hu0 2)), h1, inv_pow, div_inv_eq_mul]
  linear_combination (Real.exp (-(a * u)) * u ^ n) * hinv

theorem integrableOn_exp_div_pow {a : ℝ} (ha : 0 < a) (n : ℕ) :
    IntegrableOn (fun y : ℝ => Real.exp (-(a / y)) / y ^ (n + 2)) (Set.Ioi 0) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_exp_div_pow ha n]
  have hf : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  exact (div_pos hf (pow_pos ha (n + 1))).ne'

/-- **The pole of `LimQQ`**: `∫₀^∞ ct(y) e^{-πs/(6y)} dy = (256/π⁷) poleQ(s)` for `s > 0`. -/
theorem pole_ctQ {s : ℝ} (hs : 0 < s) :
    ∫ y in Set.Ioi (0 : ℝ), ctQ y * Real.exp (-(π * s / (6 * y))) = 256 / π ^ 7 * poleQ s := by
  have ha : 0 < π * s / 6 := div_pos (mul_pos Real.pi_pos hs) (by norm_num)
  have i6 := integrableOn_exp_div_pow ha 6
  have i3 := integrableOn_exp_div_pow ha 3
  have i0 := integrableOn_exp_div_pow ha 0
  have hf : ∀ y ∈ Set.Ioi (0 : ℝ), ctQ y * Real.exp (-(π * s / (6 * y)))
      = 2 / 2187 * (Real.exp (-(π * s / 6 / y)) / y ^ (6 + 2))
        + 4 * C0 / 81 * (Real.exp (-(π * s / 6 / y)) / y ^ (3 + 2))
        + 2 * C0 ^ 2 / 3 * (Real.exp (-(π * s / 6 / y)) / y ^ (0 + 2)) := by
    intro y _
    have e : π * s / (6 * y) = π * s / 6 / y := by rw [div_div]
    rw [e]
    unfold ctQ
    ring
  have hlin := integral_lin3 i6 i3 i0 (2 / 2187) (4 * C0 / 81) (2 * C0 ^ 2 / 3)
  rw [setIntegral_congr_fun measurableSet_Ioi hf, hlin,
    integral_exp_div_pow ha 6, integral_exp_div_pow ha 3, integral_exp_div_pow ha 0]
  have f6 : ((6 : ℕ).factorial : ℝ) = 720 := by norm_num [Nat.factorial]
  have f3 : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
  have f0 : ((0 : ℕ).factorial : ℝ) = 1 := by norm_num [Nat.factorial]
  rw [f6, f3, f0]
  unfold poleQ C0
  ring

end Tower.C6
