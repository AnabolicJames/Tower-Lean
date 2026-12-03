import Mathlib
import Tower.C6.PiDeriv0

/-!
# The Gram rung, step 13 (part 3): the integrated `dFAY_{0,j}`

Written by `tools/gen_dfay_int.py`.  For odd `j` and `n = j + 1`, `x₁₂ = x₁ + x₂`, `0 < x₁, x₂`, `x₁₂ < 1`:

`Π̃(1, x₁; j+1, x₂) - Σ_b C(j,b) Π̃(j-b+1, x₁₂; b+1, x₂) - Π̃(j+1, x₁₂; 1, x₁) = ∫₀^∞ Z^n · 2 (qs_{j,1}(x₁₂) + qs_{j,1}(x₂)) dZ`

(`intfay_j_n`): pointwise `Z^n (dfay_j - dfayK_j)`, the `κκ` parts of the completed products cancelling; the left side is split
with `int_lin` (each completed product is integrable, `integrableOn_PiF`).  These are the Fay columns `dFAY_{0,3}`, `dFAY_{0,5}` of
the matching (and `dFAY_{0,1}`).
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

theorem int_lin {f g : ℝ → ℝ} (c : ℝ) (hf : IntegrableOn f (Ioi 0)) (hg : IntegrableOn g (Ioi 0)) :
    ∫ Z in Ioi (0 : ℝ), (f Z + c * g Z) = (∫ Z in Ioi (0 : ℝ), f Z) + c * ∫ Z in Ioi (0 : ℝ), g Z := by
  rw [integral_add hf (Integrable.const_mul hg c), integral_const_mul]

theorem int_lin_on {f g : ℝ → ℝ} (c : ℝ) (hf : IntegrableOn f (Ioi 0)) (hg : IntegrableOn g (Ioi 0)) :
    IntegrableOn (fun Z => f Z + c * g Z) (Ioi 0) :=
  Integrable.add (ε' := ℝ) hf (Integrable.const_mul hg c)

/-- **The integrated dFAY_(0,1)** (`Z`-power 2). -/
theorem intfay_1_2 {x1 x2 : ℝ} (hx1 : 0 < x1) (hx2 : 0 < x2) (h12 : x1 + x2 < 1) :
    1 * PiT 1 2 x1 x2 2 + (-1) * PiT 2 1 (x1 + x2) x2 2 + (-1) * PiT 1 2 (x1 + x2) x2 2 + (-1) * PiT 2 1 (x1 + x2) x1 2
      = ∫ Z in Ioi (0 : ℝ), Z ^ 2 * (2 * (qs 1 1 (x1 + x2) Z + qs 1 1 x2 Z)) := by
  have hx1' : x1 < 1 := by linarith
  have hx2' : x2 < 1 := by linarith
  have h12' : 0 < x1 + x2 := by linarith
  have I1 : IntegrableOn (PiF 1 2 x1 x2 2) (Ioi 0) :=
    integrableOn_PiF 0 1 0 hx1 hx1' hx2 hx2'
  have I2 : IntegrableOn (PiF 2 1 (x1 + x2) x2 2) (Ioi 0) :=
    integrableOn_PiF 1 0 0 h12' h12 hx2 hx2'
  have I3 : IntegrableOn (PiF 1 2 (x1 + x2) x2 2) (Ioi 0) :=
    integrableOn_PiF 0 1 0 h12' h12 hx2 hx2'
  have I4 : IntegrableOn (PiF 2 1 (x1 + x2) x1 2) (Ioi 0) :=
    integrableOn_PiF 1 0 0 h12' h12 hx1 hx1'
  have J1 : IntegrableOn (fun Z => 1 * PiF 1 2 x1 x2 2 Z) (Ioi 0) := Integrable.const_mul I1 1
  have J2 : IntegrableOn (fun Z => 1 * PiF 1 2 x1 x2 2 Z + (-1) * PiF 2 1 (x1 + x2) x2 2 Z) (Ioi 0) :=
    int_lin_on (-1) J1 I2
  have J3 : IntegrableOn (fun Z => 1 * PiF 1 2 x1 x2 2 Z + (-1) * PiF 2 1 (x1 + x2) x2 2 Z + (-1) * PiF 1 2 (x1 + x2) x2 2 Z) (Ioi 0) :=
    int_lin_on (-1) J2 I3
  have J4 : IntegrableOn (fun Z => 1 * PiF 1 2 x1 x2 2 Z + (-1) * PiF 2 1 (x1 + x2) x2 2 Z + (-1) * PiF 1 2 (x1 + x2) x2 2 Z + (-1) * PiF 2 1 (x1 + x2) x1 2 Z) (Ioi 0) :=
    int_lin_on (-1) J3 I4
  have hL : ∫ Z in Ioi (0 : ℝ), (1 * PiF 1 2 x1 x2 2 Z + (-1) * PiF 2 1 (x1 + x2) x2 2 Z + (-1) * PiF 1 2 (x1 + x2) x2 2 Z + (-1) * PiF 2 1 (x1 + x2) x1 2 Z)
      = 1 * PiT 1 2 x1 x2 2 + (-1) * PiT 2 1 (x1 + x2) x2 2 + (-1) * PiT 1 2 (x1 + x2) x2 2 + (-1) * PiT 2 1 (x1 + x2) x1 2 := by
    rw [int_lin (-1) J3 I4, int_lin (-1) J2 I3, int_lin (-1) J1 I2, integral_const_mul]
    rfl
  have hP : ∫ Z in Ioi (0 : ℝ), (1 * PiF 1 2 x1 x2 2 Z + (-1) * PiF 2 1 (x1 + x2) x2 2 Z + (-1) * PiF 1 2 (x1 + x2) x2 2 Z + (-1) * PiF 2 1 (x1 + x2) x1 2 Z) = ∫ Z in Ioi (0 : ℝ), Z ^ 2 * (2 * (qs 1 1 (x1 + x2) Z + qs 1 1 x2 Z)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun Z hZ => ?_)
    have d := dfay_1 hx1 hx2 h12 hZ
    have k := dfayK_1 hx1 hx2 h12
    beta_reduce
    unfold PiF
    linear_combination Z ^ 2 * d - Z ^ 2 * k
  rw [← hL]
  exact hP

/-- **The integrated dFAY_(0,3)** (`Z`-power 4). -/
theorem intfay_3_4 {x1 x2 : ℝ} (hx1 : 0 < x1) (hx2 : 0 < x2) (h12 : x1 + x2 < 1) :
    1 * PiT 1 4 x1 x2 4 + (-1) * PiT 4 1 (x1 + x2) x2 4 + (-3) * PiT 3 2 (x1 + x2) x2 4 + (-3) * PiT 2 3 (x1 + x2) x2 4 + (-1) * PiT 1 4 (x1 + x2) x2 4 + (-1) * PiT 4 1 (x1 + x2) x1 4
      = ∫ Z in Ioi (0 : ℝ), Z ^ 4 * (2 * (qs 3 1 (x1 + x2) Z + qs 3 1 x2 Z)) := by
  have hx1' : x1 < 1 := by linarith
  have hx2' : x2 < 1 := by linarith
  have h12' : 0 < x1 + x2 := by linarith
  have I1 : IntegrableOn (PiF 1 4 x1 x2 4) (Ioi 0) :=
    integrableOn_PiF 0 3 2 hx1 hx1' hx2 hx2'
  have I2 : IntegrableOn (PiF 4 1 (x1 + x2) x2 4) (Ioi 0) :=
    integrableOn_PiF 3 0 2 h12' h12 hx2 hx2'
  have I3 : IntegrableOn (PiF 3 2 (x1 + x2) x2 4) (Ioi 0) :=
    integrableOn_PiF 2 1 2 h12' h12 hx2 hx2'
  have I4 : IntegrableOn (PiF 2 3 (x1 + x2) x2 4) (Ioi 0) :=
    integrableOn_PiF 1 2 2 h12' h12 hx2 hx2'
  have I5 : IntegrableOn (PiF 1 4 (x1 + x2) x2 4) (Ioi 0) :=
    integrableOn_PiF 0 3 2 h12' h12 hx2 hx2'
  have I6 : IntegrableOn (PiF 4 1 (x1 + x2) x1 4) (Ioi 0) :=
    integrableOn_PiF 3 0 2 h12' h12 hx1 hx1'
  have J1 : IntegrableOn (fun Z => 1 * PiF 1 4 x1 x2 4 Z) (Ioi 0) := Integrable.const_mul I1 1
  have J2 : IntegrableOn (fun Z => 1 * PiF 1 4 x1 x2 4 Z + (-1) * PiF 4 1 (x1 + x2) x2 4 Z) (Ioi 0) :=
    int_lin_on (-1) J1 I2
  have J3 : IntegrableOn (fun Z => 1 * PiF 1 4 x1 x2 4 Z + (-1) * PiF 4 1 (x1 + x2) x2 4 Z + (-3) * PiF 3 2 (x1 + x2) x2 4 Z) (Ioi 0) :=
    int_lin_on (-3) J2 I3
  have J4 : IntegrableOn (fun Z => 1 * PiF 1 4 x1 x2 4 Z + (-1) * PiF 4 1 (x1 + x2) x2 4 Z + (-3) * PiF 3 2 (x1 + x2) x2 4 Z + (-3) * PiF 2 3 (x1 + x2) x2 4 Z) (Ioi 0) :=
    int_lin_on (-3) J3 I4
  have J5 : IntegrableOn (fun Z => 1 * PiF 1 4 x1 x2 4 Z + (-1) * PiF 4 1 (x1 + x2) x2 4 Z + (-3) * PiF 3 2 (x1 + x2) x2 4 Z + (-3) * PiF 2 3 (x1 + x2) x2 4 Z + (-1) * PiF 1 4 (x1 + x2) x2 4 Z) (Ioi 0) :=
    int_lin_on (-1) J4 I5
  have J6 : IntegrableOn (fun Z => 1 * PiF 1 4 x1 x2 4 Z + (-1) * PiF 4 1 (x1 + x2) x2 4 Z + (-3) * PiF 3 2 (x1 + x2) x2 4 Z + (-3) * PiF 2 3 (x1 + x2) x2 4 Z + (-1) * PiF 1 4 (x1 + x2) x2 4 Z + (-1) * PiF 4 1 (x1 + x2) x1 4 Z) (Ioi 0) :=
    int_lin_on (-1) J5 I6
  have hL : ∫ Z in Ioi (0 : ℝ), (1 * PiF 1 4 x1 x2 4 Z + (-1) * PiF 4 1 (x1 + x2) x2 4 Z + (-3) * PiF 3 2 (x1 + x2) x2 4 Z + (-3) * PiF 2 3 (x1 + x2) x2 4 Z + (-1) * PiF 1 4 (x1 + x2) x2 4 Z + (-1) * PiF 4 1 (x1 + x2) x1 4 Z)
      = 1 * PiT 1 4 x1 x2 4 + (-1) * PiT 4 1 (x1 + x2) x2 4 + (-3) * PiT 3 2 (x1 + x2) x2 4 + (-3) * PiT 2 3 (x1 + x2) x2 4 + (-1) * PiT 1 4 (x1 + x2) x2 4 + (-1) * PiT 4 1 (x1 + x2) x1 4 := by
    rw [int_lin (-1) J5 I6, int_lin (-1) J4 I5, int_lin (-3) J3 I4, int_lin (-3) J2 I3, int_lin (-1) J1 I2, integral_const_mul]
    rfl
  have hP : ∫ Z in Ioi (0 : ℝ), (1 * PiF 1 4 x1 x2 4 Z + (-1) * PiF 4 1 (x1 + x2) x2 4 Z + (-3) * PiF 3 2 (x1 + x2) x2 4 Z + (-3) * PiF 2 3 (x1 + x2) x2 4 Z + (-1) * PiF 1 4 (x1 + x2) x2 4 Z + (-1) * PiF 4 1 (x1 + x2) x1 4 Z) = ∫ Z in Ioi (0 : ℝ), Z ^ 4 * (2 * (qs 3 1 (x1 + x2) Z + qs 3 1 x2 Z)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun Z hZ => ?_)
    have d := dfay_3 hx1 hx2 h12 hZ
    have k := dfayK_3 hx1 hx2 h12
    beta_reduce
    unfold PiF
    linear_combination Z ^ 4 * d - Z ^ 4 * k
  rw [← hL]
  exact hP

/-- **The integrated dFAY_(0,5)** (`Z`-power 6). -/
theorem intfay_5_6 {x1 x2 : ℝ} (hx1 : 0 < x1) (hx2 : 0 < x2) (h12 : x1 + x2 < 1) :
    1 * PiT 1 6 x1 x2 6 + (-1) * PiT 6 1 (x1 + x2) x2 6 + (-5) * PiT 5 2 (x1 + x2) x2 6 + (-10) * PiT 4 3 (x1 + x2) x2 6 + (-10) * PiT 3 4 (x1 + x2) x2 6 + (-5) * PiT 2 5 (x1 + x2) x2 6 + (-1) * PiT 1 6 (x1 + x2) x2 6 + (-1) * PiT 6 1 (x1 + x2) x1 6
      = ∫ Z in Ioi (0 : ℝ), Z ^ 6 * (2 * (qs 5 1 (x1 + x2) Z + qs 5 1 x2 Z)) := by
  have hx1' : x1 < 1 := by linarith
  have hx2' : x2 < 1 := by linarith
  have h12' : 0 < x1 + x2 := by linarith
  have I1 : IntegrableOn (PiF 1 6 x1 x2 6) (Ioi 0) :=
    integrableOn_PiF 0 5 4 hx1 hx1' hx2 hx2'
  have I2 : IntegrableOn (PiF 6 1 (x1 + x2) x2 6) (Ioi 0) :=
    integrableOn_PiF 5 0 4 h12' h12 hx2 hx2'
  have I3 : IntegrableOn (PiF 5 2 (x1 + x2) x2 6) (Ioi 0) :=
    integrableOn_PiF 4 1 4 h12' h12 hx2 hx2'
  have I4 : IntegrableOn (PiF 4 3 (x1 + x2) x2 6) (Ioi 0) :=
    integrableOn_PiF 3 2 4 h12' h12 hx2 hx2'
  have I5 : IntegrableOn (PiF 3 4 (x1 + x2) x2 6) (Ioi 0) :=
    integrableOn_PiF 2 3 4 h12' h12 hx2 hx2'
  have I6 : IntegrableOn (PiF 2 5 (x1 + x2) x2 6) (Ioi 0) :=
    integrableOn_PiF 1 4 4 h12' h12 hx2 hx2'
  have I7 : IntegrableOn (PiF 1 6 (x1 + x2) x2 6) (Ioi 0) :=
    integrableOn_PiF 0 5 4 h12' h12 hx2 hx2'
  have I8 : IntegrableOn (PiF 6 1 (x1 + x2) x1 6) (Ioi 0) :=
    integrableOn_PiF 5 0 4 h12' h12 hx1 hx1'
  have J1 : IntegrableOn (fun Z => 1 * PiF 1 6 x1 x2 6 Z) (Ioi 0) := Integrable.const_mul I1 1
  have J2 : IntegrableOn (fun Z => 1 * PiF 1 6 x1 x2 6 Z + (-1) * PiF 6 1 (x1 + x2) x2 6 Z) (Ioi 0) :=
    int_lin_on (-1) J1 I2
  have J3 : IntegrableOn (fun Z => 1 * PiF 1 6 x1 x2 6 Z + (-1) * PiF 6 1 (x1 + x2) x2 6 Z + (-5) * PiF 5 2 (x1 + x2) x2 6 Z) (Ioi 0) :=
    int_lin_on (-5) J2 I3
  have J4 : IntegrableOn (fun Z => 1 * PiF 1 6 x1 x2 6 Z + (-1) * PiF 6 1 (x1 + x2) x2 6 Z + (-5) * PiF 5 2 (x1 + x2) x2 6 Z + (-10) * PiF 4 3 (x1 + x2) x2 6 Z) (Ioi 0) :=
    int_lin_on (-10) J3 I4
  have J5 : IntegrableOn (fun Z => 1 * PiF 1 6 x1 x2 6 Z + (-1) * PiF 6 1 (x1 + x2) x2 6 Z + (-5) * PiF 5 2 (x1 + x2) x2 6 Z + (-10) * PiF 4 3 (x1 + x2) x2 6 Z + (-10) * PiF 3 4 (x1 + x2) x2 6 Z) (Ioi 0) :=
    int_lin_on (-10) J4 I5
  have J6 : IntegrableOn (fun Z => 1 * PiF 1 6 x1 x2 6 Z + (-1) * PiF 6 1 (x1 + x2) x2 6 Z + (-5) * PiF 5 2 (x1 + x2) x2 6 Z + (-10) * PiF 4 3 (x1 + x2) x2 6 Z + (-10) * PiF 3 4 (x1 + x2) x2 6 Z + (-5) * PiF 2 5 (x1 + x2) x2 6 Z) (Ioi 0) :=
    int_lin_on (-5) J5 I6
  have J7 : IntegrableOn (fun Z => 1 * PiF 1 6 x1 x2 6 Z + (-1) * PiF 6 1 (x1 + x2) x2 6 Z + (-5) * PiF 5 2 (x1 + x2) x2 6 Z + (-10) * PiF 4 3 (x1 + x2) x2 6 Z + (-10) * PiF 3 4 (x1 + x2) x2 6 Z + (-5) * PiF 2 5 (x1 + x2) x2 6 Z + (-1) * PiF 1 6 (x1 + x2) x2 6 Z) (Ioi 0) :=
    int_lin_on (-1) J6 I7
  have J8 : IntegrableOn (fun Z => 1 * PiF 1 6 x1 x2 6 Z + (-1) * PiF 6 1 (x1 + x2) x2 6 Z + (-5) * PiF 5 2 (x1 + x2) x2 6 Z + (-10) * PiF 4 3 (x1 + x2) x2 6 Z + (-10) * PiF 3 4 (x1 + x2) x2 6 Z + (-5) * PiF 2 5 (x1 + x2) x2 6 Z + (-1) * PiF 1 6 (x1 + x2) x2 6 Z + (-1) * PiF 6 1 (x1 + x2) x1 6 Z) (Ioi 0) :=
    int_lin_on (-1) J7 I8
  have hL : ∫ Z in Ioi (0 : ℝ), (1 * PiF 1 6 x1 x2 6 Z + (-1) * PiF 6 1 (x1 + x2) x2 6 Z + (-5) * PiF 5 2 (x1 + x2) x2 6 Z + (-10) * PiF 4 3 (x1 + x2) x2 6 Z + (-10) * PiF 3 4 (x1 + x2) x2 6 Z + (-5) * PiF 2 5 (x1 + x2) x2 6 Z + (-1) * PiF 1 6 (x1 + x2) x2 6 Z + (-1) * PiF 6 1 (x1 + x2) x1 6 Z)
      = 1 * PiT 1 6 x1 x2 6 + (-1) * PiT 6 1 (x1 + x2) x2 6 + (-5) * PiT 5 2 (x1 + x2) x2 6 + (-10) * PiT 4 3 (x1 + x2) x2 6 + (-10) * PiT 3 4 (x1 + x2) x2 6 + (-5) * PiT 2 5 (x1 + x2) x2 6 + (-1) * PiT 1 6 (x1 + x2) x2 6 + (-1) * PiT 6 1 (x1 + x2) x1 6 := by
    rw [int_lin (-1) J7 I8, int_lin (-1) J6 I7, int_lin (-5) J5 I6, int_lin (-10) J4 I5, int_lin (-10) J3 I4, int_lin (-5) J2 I3, int_lin (-1) J1 I2, integral_const_mul]
    rfl
  have hP : ∫ Z in Ioi (0 : ℝ), (1 * PiF 1 6 x1 x2 6 Z + (-1) * PiF 6 1 (x1 + x2) x2 6 Z + (-5) * PiF 5 2 (x1 + x2) x2 6 Z + (-10) * PiF 4 3 (x1 + x2) x2 6 Z + (-10) * PiF 3 4 (x1 + x2) x2 6 Z + (-5) * PiF 2 5 (x1 + x2) x2 6 Z + (-1) * PiF 1 6 (x1 + x2) x2 6 Z + (-1) * PiF 6 1 (x1 + x2) x1 6 Z) = ∫ Z in Ioi (0 : ℝ), Z ^ 6 * (2 * (qs 5 1 (x1 + x2) Z + qs 5 1 x2 Z)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun Z hZ => ?_)
    have d := dfay_5 hx1 hx2 h12 hZ
    have k := dfayK_5 hx1 hx2 h12
    beta_reduce
    unfold PiF
    linear_combination Z ^ 6 * d - Z ^ 6 * k
  rw [← hL]
  exact hP

end Tower.C6
