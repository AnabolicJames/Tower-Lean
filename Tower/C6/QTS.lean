import Mathlib
import Tower.C6.QSplit
import Tower.RV6.RungA2P
import Tower.RV6.RungA2M
import Tower.RV6.PoleM
import Tower.RV6.BPAsm

/-!
# RungQQa, step Q3: `T(s) - P₆(s) → R₈,₂ + a₀⁷/7`

The seventh-power copies of part 1's sub-rungs A2P and A2M.  `(I₀³K₀⁷)' = 10 I₀²I₁K₀⁷ - 7 I₀²K₀⁶/t` (the
Wronskian) gives `M₂,₆(s) = (10/7) P₇(s) + (s/7) M₃,₇(s)` (`mellM26_eq`); `(10/7) P₇(s) → R₈,₂` (`tendsto_mellP7`,
dominated convergence); `e^{-a₀s} M₃,₇(s) - 7!/s⁸` is bounded on `(0, 1]` (`mellM37_pole`).  With `T = M₂,₆`
(`TS_eq_mellM26`) and `(720/s⁷) Σ_{j≤7} (a₀s)^j/j! = P₆(s) + a₀⁷/7`:

**`tendsto_TS_sub_P6`**: `T(s) - P₆(s) → R₈,₂ + a₀⁷/7` as `s → 0+`,
`P₆(s) = ∫₀¹ (a₀ - log t)⁶ t^{s-1} dt = 720/s⁷ + 720a₀/s⁶ + 360a₀²/s⁵ + 120a₀³/s⁴ + 30a₀⁴/s³ + 6a₀⁵/s² + a₀⁶/s`.
-/

namespace Tower.RV6

open Real MeasureTheory

/-! ## The integrand of `R₈,₂` -/

/-- `x⁷ ≤ 7⁷ eˣ` for `x ≥ 0`. -/
theorem pow_seven_le_exp {x : ℝ} (hx : 0 ≤ x) : x ^ 7 ≤ 823543 * Real.exp x := by
  have h1 : x / 7 + 1 ≤ Real.exp (x / 7) := Real.add_one_le_exp (x / 7)
  have h2 : x / 7 ≤ Real.exp (x / 7) := by linarith
  have h0 : (0 : ℝ) ≤ x / 7 := by linarith
  have h3 : (x / 7) ^ 7 ≤ Real.exp (x / 7) ^ 7 := pow_le_pow_left₀ h0 h2 7
  have h4 : Real.exp (x / 7) ^ 7 = Real.exp x := by
    rw [← Real.exp_nat_mul]
    congr 1
    first
      | (push_cast; ring)
      | norm_num
  rw [h4] at h3
  have e : x ^ 7 = 823543 * (x / 7) ^ 7 := by ring
  rw [e]
  exact mul_le_mul_of_nonneg_left h3 (by norm_num)

/-- `t K₀(t)⁷ ≤ 7⁷ (t + 2)` for `t > 0`. -/
theorem mul_besselK0_pow_seven_le {t : ℝ} (ht : 0 < t) :
    t * besselK0 t ^ 7 ≤ 823543 * (t + 2) := by
  have ht2 : 0 < t / 2 := half_pos ht
  have ht21 : 0 < t / 2 + 1 := by linarith
  have hK := besselK0_le_log ht
  have hK0 := besselK0_nonneg t
  have hL0 : 0 ≤ Real.log (t / 2 + 1) - Real.log (t / 2) := le_trans hK0 hK
  have hexp : Real.exp (Real.log (t / 2 + 1) - Real.log (t / 2)) = (t / 2 + 1) / (t / 2) := by
    rw [Real.exp_sub, Real.exp_log ht21, Real.exp_log ht2]
  have h5 := pow_seven_le_exp hL0
  rw [hexp] at h5
  have hK7 : besselK0 t ^ 7 ≤ (Real.log (t / 2 + 1) - Real.log (t / 2)) ^ 7 :=
    pow_le_pow_left₀ hK0 hK 7
  have h6 : besselK0 t ^ 7 ≤ 823543 * ((t / 2 + 1) / (t / 2)) := le_trans hK7 h5
  have h7 := mul_le_mul_of_nonneg_left h6 ht.le
  have hR : (t / 2 + 1) / (t / 2) * (t / 2) = t / 2 + 1 := div_mul_cancel₀ _ ht2.ne'
  have e : t * (823543 * ((t / 2 + 1) / (t / 2))) = 823543 * (t + 2) := by
    linear_combination 1647086 * hR
  rw [e] at h7
  exact h7

/-- For `t ≥ 1`: `I₀(t)² I₁(t) K₀(t)⁷ ≤ (e K₀(1))⁶ e^{-2t}`. -/
theorem R82_integrand_le {t : ℝ} (ht : 1 ≤ t) :
    besselI0 t ^ 2 * besselI1 t * besselK0 t ^ 7
      ≤ (Real.exp 1 * besselK0 1) ^ 6 * Real.exp (-(2 * t)) := by
  have ht0 : 0 < t := by linarith
  have hI0 := besselI0_le_exp ht0
  have hI0p := (besselI0_pos t).le
  have hIK := besselI1_mul_besselK0_le ht0
  have hK := besselK0_le_of_one_le ht
  have hK0 := besselK0_nonneg t
  have hI1 := besselI1_nonneg ht0.le
  have h1t : 1 / t ≤ 1 := by
    rw [div_le_iff₀ ht0]
    linarith
  have hIK1 : besselI1 t * besselK0 t ≤ 1 := le_trans hIK h1t
  have hIKnn : 0 ≤ besselI1 t * besselK0 t := mul_nonneg hI1 hK0
  have hsq : besselI0 t ^ 2 ≤ Real.exp t ^ 2 := pow_le_pow_left₀ hI0p hI0 2
  have hK6 : besselK0 t ^ 6 ≤ (Real.exp (1 - t) * besselK0 1) ^ 6 :=
    pow_le_pow_left₀ hK0 hK 6
  have hK6nn : 0 ≤ besselK0 t ^ 6 := pow_nonneg hK0 6
  have hE2nn : 0 ≤ Real.exp t ^ 2 := pow_nonneg (Real.exp_pos t).le 2
  have e1 : besselI0 t ^ 2 * besselI1 t * besselK0 t ^ 7
      = besselI0 t ^ 2 * (besselI1 t * besselK0 t) * besselK0 t ^ 6 := by ring
  have ha : Real.exp (1 - t) = Real.exp 1 * Real.exp (-t) := by
    rw [sub_eq_add_neg, Real.exp_add]
  have hc : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hexp : Real.exp t ^ 2 * (Real.exp (1 - t) * besselK0 1) ^ 6
      = (Real.exp 1 * besselK0 1) ^ 6 * Real.exp (-t) ^ 4 := by
    rw [ha]
    linear_combination (Real.exp 1 ^ 6 * besselK0 1 ^ 6 * Real.exp (-t) ^ 4
      * (Real.exp t * Real.exp (-t) + 1)) * hc
  have hF4 : Real.exp (-t) ^ 4 ≤ Real.exp (-(2 * t)) := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    push_cast
    linarith
  have hκ : 0 ≤ (Real.exp 1 * besselK0 1) ^ 6 :=
    pow_nonneg (mul_nonneg (Real.exp_pos 1).le (besselK0_nonneg 1)) 6
  rw [e1]
  calc besselI0 t ^ 2 * (besselI1 t * besselK0 t) * besselK0 t ^ 6
      ≤ Real.exp t ^ 2 * 1 * besselK0 t ^ 6 :=
        mul_le_mul_of_nonneg_right (mul_le_mul hsq hIK1 hIKnn hE2nn) hK6nn
    _ = Real.exp t ^ 2 * besselK0 t ^ 6 := by ring
    _ ≤ Real.exp t ^ 2 * (Real.exp (1 - t) * besselK0 1) ^ 6 :=
        mul_le_mul_of_nonneg_left hK6 hE2nn
    _ = (Real.exp 1 * besselK0 1) ^ 6 * Real.exp (-t) ^ 4 := hexp
    _ ≤ (Real.exp 1 * besselK0 1) ^ 6 * Real.exp (-(2 * t)) :=
        mul_le_mul_of_nonneg_left hF4 hκ

/-- For `0 < t ≤ 1`: `I₀(t)² I₁(t) K₀(t)⁷ ≤ 3·7⁷ e² B(1)`. -/
theorem R82_integrand_le_of_le_one {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    besselI0 t ^ 2 * besselI1 t * besselK0 t ^ 7 ≤ Real.exp 1 ^ 2 * Bser 1 * 2470629 := by
  have hI0 := besselI0_le_exp ht0
  have hI0p := (besselI0_pos t).le
  have hE : Real.exp t ≤ Real.exp 1 := Real.exp_le_exp.mpr ht1
  have hsq : besselI0 t ^ 2 ≤ Real.exp 1 ^ 2 := pow_le_pow_left₀ hI0p (le_trans hI0 hE) 2
  have hI1 := besselI1_le_mul ht0.le ht1
  have hI1p := besselI1_nonneg ht0.le
  have hK := mul_besselK0_pow_seven_le ht0
  have hK7 : 0 ≤ besselK0 t ^ 7 := pow_nonneg (besselK0_nonneg t) 7
  have hB1 : 0 ≤ Bser 1 := Bser_nonneg zero_le_one
  have hE2 : 0 ≤ Real.exp 1 ^ 2 := pow_nonneg (Real.exp_pos 1).le 2
  have h1 : besselI1 t * besselK0 t ^ 7 ≤ t * Bser 1 * besselK0 t ^ 7 :=
    mul_le_mul_of_nonneg_right hI1 hK7
  have h2 : t * Bser 1 * besselK0 t ^ 7 = Bser 1 * (t * besselK0 t ^ 7) := by ring
  have hK' : t * besselK0 t ^ 7 ≤ 2470629 := by linarith
  have h3 : Bser 1 * (t * besselK0 t ^ 7) ≤ Bser 1 * 2470629 :=
    mul_le_mul_of_nonneg_left hK' hB1
  have h4 : besselI1 t * besselK0 t ^ 7 ≤ Bser 1 * 2470629 := by
    rw [h2] at h1
    exact le_trans h1 h3
  have h5 : 0 ≤ besselI1 t * besselK0 t ^ 7 := mul_nonneg hI1p hK7
  calc besselI0 t ^ 2 * besselI1 t * besselK0 t ^ 7
      = besselI0 t ^ 2 * (besselI1 t * besselK0 t ^ 7) := by ring
    _ ≤ Real.exp 1 ^ 2 * (Bser 1 * 2470629) := mul_le_mul hsq h4 h5 hE2
    _ = Real.exp 1 ^ 2 * Bser 1 * 2470629 := by ring

theorem R82_integrand_pos {t : ℝ} (ht : 0 < t) :
    0 < besselI0 t ^ 2 * besselI1 t * besselK0 t ^ 7 :=
  mul_pos (mul_pos (pow_pos (besselI0_pos t) 2) (besselI1_pos ht)) (pow_pos (besselK0_pos ht) 7)

theorem besselP7_exp_abs_le_small {u : ℝ} (hu : u ≤ 0) :
    |besselI0 (Real.exp u) ^ 2 * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 7|
      ≤ Real.exp 1 ^ 2 * Bser 1 * 2470629 * (2 - u) ^ 0 := by
  have ht : 0 < Real.exp u := Real.exp_pos u
  have h := R82_integrand_le_of_le_one ht (exp_le_one_of_nonpos hu)
  rw [abs_of_nonneg (R82_integrand_pos ht).le, pow_zero (2 - u),
    mul_one (Real.exp 1 ^ 2 * Bser 1 * 2470629)]
  exact h

theorem besselP7_exp_abs_le_large {u : ℝ} (hu : 0 < u) :
    |besselI0 (Real.exp u) ^ 2 * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 7|
      ≤ 27 / 8 * (Real.exp 1 * besselK0 1) ^ 6 * Real.exp (-3 * u) := by
  have ht : 0 < Real.exp u := Real.exp_pos u
  have h1 := R82_integrand_le (one_le_exp_of_pos hu)
  have h2 := exp_neg_two_mul_exp_le u
  have hκ : 0 ≤ (Real.exp 1 * besselK0 1) ^ 6 :=
    pow_nonneg (mul_nonneg (Real.exp_pos 1).le (besselK0_nonneg 1)) 6
  have h3 := mul_le_mul_of_nonneg_left h2 hκ
  have e : (Real.exp 1 * besselK0 1) ^ 6 * (27 / 8 * Real.exp (-3 * u))
      = 27 / 8 * (Real.exp 1 * besselK0 1) ^ 6 * Real.exp (-3 * u) := by ring
  rw [e] at h3
  rw [abs_of_nonneg (R82_integrand_pos ht).le]
  exact le_trans h1 h3

theorem continuous_besselP7_exp :
    Continuous (fun u : ℝ =>
      besselI0 (Real.exp u) ^ 2 * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 7) :=
  ((continuous_besselI0_exp.pow 2).mul (continuous_besselI1.comp Real.continuous_exp)).mul
    (continuous_besselK0_exp.pow 7)

/-- `(I₀² I₁ K₀⁷)(e^u) e^{σu}` is integrable on `ℝ` for `0 < σ < 3`. -/
theorem integrable_besselP7_exp {σ : ℝ} (hσ : 0 < σ) (hσ3 : σ < 3) :
    Integrable (fun u : ℝ =>
      besselI0 (Real.exp u) ^ 2 * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 7
        * Real.exp (σ * u)) :=
  integrable_mul_exp_of_bounds
    (g := fun u : ℝ =>
      besselI0 (Real.exp u) ^ 2 * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 7)
    (A := Real.exp 1 ^ 2 * Bser 1 * 2470629) (B := 27 / 8 * (Real.exp 1 * besselK0 1) ^ 6) (α := 3)
    (b := 0)
    continuous_besselP7_exp.aestronglyMeasurable
    (mul_nonneg (mul_nonneg (pow_nonneg (Real.exp_pos 1).le 2) (Bser_nonneg zero_le_one))
      (by norm_num))
    (fun _ hu => besselP7_exp_abs_le_small hu)
    (fun _ hu => besselP7_exp_abs_le_large hu) hσ hσ3

/-- `P₇(s) = ∫₀^∞ I₀(t)² I₁(t) K₀(t)⁷ t^s dt`. -/
noncomputable def mellP7 (s : ℝ) : ℝ :=
  mellU (fun t => besselI0 t ^ 2 * besselI1 t * besselK0 t ^ 7) (s + 1)

/-! ## The derivative -/

/-- `(I₀³ K₀⁷)' = 10 I₀² I₁ K₀⁷ - 7 I₀² K₀⁶/t` for `t > 0`. -/
theorem hasDerivAt_besselIK37 {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x : ℝ => besselI0 x ^ 3 * besselK0 x ^ 7)
      (10 * besselI0 t ^ 2 * besselI1 t * besselK0 t ^ 7
        - 7 * besselI0 t ^ 2 * besselK0 t ^ 6 / t) t := by
  have h0 := hasDerivAt_pow_mul_pow_of_wronskian 2 6 (hasDerivAt_besselI0 t)
    (hasDerivAt_besselK0 ht) (wronskian ht)
  first
    | exact h0.congr_deriv (by norm_num)
    | exact h0.congr_deriv (by push_cast; ring)

/-- The derivative of `u ↦ I₀(e^u)³ K₀(e^u)⁷ e^{su}`. -/
theorem hasDerivAt_phi37 (s u : ℝ) :
    HasDerivAt (fun y : ℝ => besselI0 (Real.exp y) ^ 3 * besselK0 (Real.exp y) ^ 7 * Real.exp (s * y))
      (10 * (besselI0 (Real.exp u) ^ 2 * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 7 * Real.exp ((s + 1) * u))
        - 7 * (besselI0 (Real.exp u) ^ 2 * besselK0 (Real.exp u) ^ 6 * Real.exp (s * u))
        + s * (besselI0 (Real.exp u) ^ 3 * besselK0 (Real.exp u) ^ 7 * Real.exp (s * u))) u := by
  have hE : 0 < Real.exp u := Real.exp_pos u
  have hF := hasDerivAt_besselIK37 hE
  have hc0 := hF.comp u (Real.hasDerivAt_exp u)
  have hc : HasDerivAt (fun y : ℝ => besselI0 (Real.exp y) ^ 3 * besselK0 (Real.exp y) ^ 7)
      ((10 * besselI0 (Real.exp u) ^ 2 * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 7
          - 7 * besselI0 (Real.exp u) ^ 2 * besselK0 (Real.exp u) ^ 6 / Real.exp u) * Real.exp u) u := hc0
  have he : HasDerivAt (fun y : ℝ => Real.exp (s * y)) (Real.exp (s * u) * (s * 1)) u :=
    ((hasDerivAt_id' u).const_mul s).exp
  have hm : HasDerivAt (fun y : ℝ => besselI0 (Real.exp y) ^ 3 * besselK0 (Real.exp y) ^ 7 * Real.exp (s * y))
      ((10 * besselI0 (Real.exp u) ^ 2 * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 7
          - 7 * besselI0 (Real.exp u) ^ 2 * besselK0 (Real.exp u) ^ 6 / Real.exp u) * Real.exp u * Real.exp (s * u)
        + besselI0 (Real.exp u) ^ 3 * besselK0 (Real.exp u) ^ 7 * (Real.exp (s * u) * (s * 1))) u :=
    hc.mul he
  refine hm.congr_deriv ?_
  have h1 : Real.exp u * (Real.exp u)⁻¹ = 1 := mul_inv_cancel₀ hE.ne'
  have h2 : Real.exp u * Real.exp (s * u) = Real.exp ((s + 1) * u) :=
    exp_mul_exp_of_add_eq (by ring)
  rw [← h2]
  linear_combination
    (-7 * besselI0 (Real.exp u) ^ 2 * besselK0 (Real.exp u) ^ 6 * Real.exp (s * u)) * h1

/-! ## The identity -/

/-- For `0 < s ≤ 1`: `M₂,₆(s) = (10/7) P₇(s) + (s/7) M₃,₇(s)`. -/
theorem mellM26_eq {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    mellM 2 6 s = 10 / 7 * mellP7 s + s / 7 * mellM 3 7 s := by
  have hsP0 : 0 < s + 1 := by linarith
  have hsP3 : s + 1 < 3 := by linarith
  have hs3 : s < 3 := by linarith
  have iP : Integrable (fun u : ℝ => besselI0 (Real.exp u) ^ 2 * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 7 * Real.exp ((s + 1) * u)) :=
    integrable_besselP7_exp hsP0 hsP3
  have iQ : Integrable (fun u : ℝ => besselI0 (Real.exp u) ^ 2 * besselK0 (Real.exp u) ^ 6 * Real.exp (s * u)) :=
    integrable_besselIK_exp 2 2 hs0 hs3
  have iR : Integrable (fun u : ℝ => besselI0 (Real.exp u) ^ 3 * besselK0 (Real.exp u) ^ 7 * Real.exp (s * u)) :=
    integrable_besselIK_exp 3 2 hs0 hs3
  have i10P : Integrable (fun u : ℝ => 10 * (besselI0 (Real.exp u) ^ 2 * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 7 * Real.exp ((s + 1) * u))) :=
    iP.const_mul 10
  have i7Q : Integrable (fun u : ℝ => 7 * (besselI0 (Real.exp u) ^ 2 * besselK0 (Real.exp u) ^ 6 * Real.exp (s * u))) :=
    iQ.const_mul 7
  have isR : Integrable (fun u : ℝ => s * (besselI0 (Real.exp u) ^ 3 * besselK0 (Real.exp u) ^ 7 * Real.exp (s * u))) :=
    iR.const_mul s
  have i1 : Integrable (fun u : ℝ =>
      10 * (besselI0 (Real.exp u) ^ 2 * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 7 * Real.exp ((s + 1) * u))
        - 7 * (besselI0 (Real.exp u) ^ 2 * besselK0 (Real.exp u) ^ 6 * Real.exp (s * u))) := i10P.sub i7Q
  have hint : Integrable (fun u : ℝ =>
      10 * (besselI0 (Real.exp u) ^ 2 * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 7 * Real.exp ((s + 1) * u))
        - 7 * (besselI0 (Real.exp u) ^ 2 * besselK0 (Real.exp u) ^ 6 * Real.exp (s * u))
        + s * (besselI0 (Real.exp u) ^ 3 * besselK0 (Real.exp u) ^ 7 * Real.exp (s * u))) := i1.add isR
  have hbot : Filter.Tendsto (fun u : ℝ => besselI0 (Real.exp u) ^ 3 * besselK0 (Real.exp u) ^ 7 * Real.exp (s * u))
      Filter.atBot (nhds 0) :=
    tendsto_mul_exp_atBot_of_bound
      (g := fun u : ℝ => besselI0 (Real.exp u) ^ 3 * besselK0 (Real.exp u) ^ 7)
      (A := Real.exp 1 ^ 3) (b := 7) (pow_nonneg (Real.exp_pos 1).le 3)
      (fun _ hu => besselIK_exp_abs_le_small 3 7 hu) hs0
  have htop : Filter.Tendsto (fun u : ℝ => besselI0 (Real.exp u) ^ 3 * besselK0 (Real.exp u) ^ 7 * Real.exp (s * u))
      Filter.atTop (nhds 0) :=
    tendsto_mul_exp_atTop_of_bound
      (g := fun u : ℝ => besselI0 (Real.exp u) ^ 3 * besselK0 (Real.exp u) ^ 7)
      (B := 27 / 8 * (Real.exp 1 * besselK0 1) ^ (3 + 2 + 2)) (α := 3)
      (fun _ hu => besselIK_exp_abs_le_large 3 2 hu) hs3
  have hftc0 := integral_of_hasDerivAt_of_tendsto (fun u => hasDerivAt_phi37 s u) hint hbot htop
  have hftc : ∫ u : ℝ, (10 * (besselI0 (Real.exp u) ^ 2 * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 7 * Real.exp ((s + 1) * u))
        - 7 * (besselI0 (Real.exp u) ^ 2 * besselK0 (Real.exp u) ^ 6 * Real.exp (s * u))
        + s * (besselI0 (Real.exp u) ^ 3 * besselK0 (Real.exp u) ^ 7 * Real.exp (s * u))) = 0 - 0 := hftc0
  have e1 : ∫ u : ℝ, (10 * (besselI0 (Real.exp u) ^ 2 * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 7 * Real.exp ((s + 1) * u))
        - 7 * (besselI0 (Real.exp u) ^ 2 * besselK0 (Real.exp u) ^ 6 * Real.exp (s * u))
        + s * (besselI0 (Real.exp u) ^ 3 * besselK0 (Real.exp u) ^ 7 * Real.exp (s * u)))
      = (∫ u : ℝ, (10 * (besselI0 (Real.exp u) ^ 2 * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 7 * Real.exp ((s + 1) * u))
        - 7 * (besselI0 (Real.exp u) ^ 2 * besselK0 (Real.exp u) ^ 6 * Real.exp (s * u))))
        + ∫ u : ℝ, s * (besselI0 (Real.exp u) ^ 3 * besselK0 (Real.exp u) ^ 7 * Real.exp (s * u)) :=
    integral_add i1 isR
  have e2 : ∫ u : ℝ, (10 * (besselI0 (Real.exp u) ^ 2 * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 7 * Real.exp ((s + 1) * u))
        - 7 * (besselI0 (Real.exp u) ^ 2 * besselK0 (Real.exp u) ^ 6 * Real.exp (s * u)))
      = (∫ u : ℝ, 10 * (besselI0 (Real.exp u) ^ 2 * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 7 * Real.exp ((s + 1) * u)))
        - ∫ u : ℝ, 7 * (besselI0 (Real.exp u) ^ 2 * besselK0 (Real.exp u) ^ 6 * Real.exp (s * u)) :=
    integral_sub i10P i7Q
  have e3 : ∫ u : ℝ, 10 * (besselI0 (Real.exp u) ^ 2 * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 7 * Real.exp ((s + 1) * u))
      = 10 * ∫ u : ℝ, besselI0 (Real.exp u) ^ 2 * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 7 * Real.exp ((s + 1) * u) :=
    integral_const_mul 10 _
  have e4 : ∫ u : ℝ, 7 * (besselI0 (Real.exp u) ^ 2 * besselK0 (Real.exp u) ^ 6 * Real.exp (s * u))
      = 7 * ∫ u : ℝ, besselI0 (Real.exp u) ^ 2 * besselK0 (Real.exp u) ^ 6 * Real.exp (s * u) :=
    integral_const_mul 7 _
  have e5 : ∫ u : ℝ, s * (besselI0 (Real.exp u) ^ 3 * besselK0 (Real.exp u) ^ 7 * Real.exp (s * u))
      = s * ∫ u : ℝ, besselI0 (Real.exp u) ^ 3 * besselK0 (Real.exp u) ^ 7 * Real.exp (s * u) :=
    integral_const_mul s _
  have hM26 : mellM 2 6 s = ∫ u : ℝ, besselI0 (Real.exp u) ^ 2 * besselK0 (Real.exp u) ^ 6 * Real.exp (s * u) := rfl
  have hP : mellP7 s = ∫ u : ℝ, besselI0 (Real.exp u) ^ 2 * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 7 * Real.exp ((s + 1) * u) := rfl
  have hM37 : mellM 3 7 s = ∫ u : ℝ, besselI0 (Real.exp u) ^ 3 * besselK0 (Real.exp u) ^ 7 * Real.exp (s * u) := rfl
  rw [hM26, hP, hM37]
  linear_combination (-1 / 7 : ℝ) * hftc + (1 / 7 : ℝ) * e1 + (1 / 7 : ℝ) * e2
    + (1 / 7 : ℝ) * e3 - (1 / 7 : ℝ) * e4 + (1 / 7 : ℝ) * e5

end Tower.RV6

namespace Tower.C6

open Real MeasureTheory Filter Set Topology
open Tower.RV6 (fB besselI0 besselI1 besselK0 mellU mellM mellU_eq_integral mellP7 mellM26_eq
  integrable_besselP7_exp continuous_besselP7_exp R82_integrand_pos mellM_sub_pole_bounded besselIK_le_inv_pow
  integrable_besselIK_exp a0 a0_pos a0_lt_one tendsto_of_abs_sub_le)

/-! ## The limit of `P₇` -/

/-- `(10/7) P₇(s) → R₈,₂` as `s → 0+`. -/
theorem tendsto_mellP7 :
    Filter.Tendsto (fun s : ℝ => 10 / 7 * mellP7 s) (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds R82) := by
  have h13 : (1 : ℝ) < 3 := by norm_num
  have h23 : (2 : ℝ) < 3 := by norm_num
  have ib1 : Integrable (fun u : ℝ => besselI0 (Real.exp u) ^ 2 * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 7 * Real.exp (1 * u)) :=
    integrable_besselP7_exp one_pos h13
  have ib2 : Integrable (fun u : ℝ => besselI0 (Real.exp u) ^ 2 * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 7 * Real.exp (2 * u)) :=
    integrable_besselP7_exp two_pos h23
  have ib : Integrable (fun u : ℝ =>
      besselI0 (Real.exp u) ^ 2 * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 7 * Real.exp (1 * u)
        + besselI0 (Real.exp u) ^ 2 * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 7 * Real.exp (2 * u)) := ib1.add ib2
  have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)
  have hmeas : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      AEStronglyMeasurable (fun u : ℝ => besselI0 (Real.exp u) ^ 2 * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 7 * Real.exp ((s + 1) * u)) volume := by
    refine Filter.Eventually.of_forall (fun s => ?_)
    have hc : Continuous (fun u : ℝ => Real.exp ((s + 1) * u)) := by fun_prop
    exact (continuous_besselP7_exp.mul hc).aestronglyMeasurable
  have hbound : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ᵐ u ∂(volume : Measure ℝ),
      ‖besselI0 (Real.exp u) ^ 2 * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 7 * Real.exp ((s + 1) * u)‖
        ≤ besselI0 (Real.exp u) ^ 2 * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 7 * Real.exp (1 * u)
          + besselI0 (Real.exp u) ^ 2 * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 7 * Real.exp (2 * u) := by
    filter_upwards [hmem] with s hs
    refine Filter.Eventually.of_forall (fun u => ?_)
    show ‖besselI0 (Real.exp u) ^ 2 * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 7 * Real.exp ((s + 1) * u)‖
        ≤ besselI0 (Real.exp u) ^ 2 * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 7 * Real.exp (1 * u)
          + besselI0 (Real.exp u) ^ 2 * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 7 * Real.exp (2 * u)
    have hP0 : 0 ≤ besselI0 (Real.exp u) ^ 2 * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 7 :=
      (R82_integrand_pos (Real.exp_pos u)).le
    have hE : 0 < Real.exp ((s + 1) * u) := Real.exp_pos _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hP0 hE.le)]
    have hle : Real.exp ((s + 1) * u) ≤ Real.exp (1 * u) + Real.exp (2 * u) := by
      rcases lt_or_ge 0 u with hu | hu
      · have h1 : (s + 1) * u ≤ 2 * u := by
          have h := mul_nonneg (sub_nonneg.mpr hs.2.le) hu.le
          linarith
        have h2 := Real.exp_le_exp.mpr h1
        have h3 := Real.exp_pos (1 * u)
        linarith
      · have h1 : (s + 1) * u ≤ 1 * u := by
          have h := mul_nonpos_of_nonneg_of_nonpos hs.1.le hu
          linarith
        have h2 := Real.exp_le_exp.mpr h1
        have h3 := Real.exp_pos (2 * u)
        linarith
    have h4 := mul_le_mul_of_nonneg_left hle hP0
    have e : besselI0 (Real.exp u) ^ 2 * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 7
          * (Real.exp (1 * u) + Real.exp (2 * u))
        = besselI0 (Real.exp u) ^ 2 * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 7 * Real.exp (1 * u)
          + besselI0 (Real.exp u) ^ 2 * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 7 * Real.exp (2 * u) := by ring
    rw [e] at h4
    exact h4
  have hlim : ∀ᵐ u ∂(volume : Measure ℝ), Filter.Tendsto
      (fun s : ℝ => besselI0 (Real.exp u) ^ 2 * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 7 * Real.exp ((s + 1) * u))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds (besselI0 (Real.exp u) ^ 2 * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 7 * Real.exp u)) := by
    refine Filter.Eventually.of_forall (fun u => ?_)
    have hc : Continuous
        (fun s : ℝ => besselI0 (Real.exp u) ^ 2 * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 7 * Real.exp ((s + 1) * u)) := by
      fun_prop
    have ht : Filter.Tendsto
        (fun s : ℝ => besselI0 (Real.exp u) ^ 2 * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 7 * Real.exp ((s + 1) * u))
        (nhds 0)
        (nhds (besselI0 (Real.exp u) ^ 2 * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 7 * Real.exp ((0 + 1) * u))) := hc.tendsto 0
    have e : ((0 : ℝ) + 1) * u = u := by ring
    rw [e] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  have hD := tendsto_integral_filter_of_dominated_convergence
    (fun u : ℝ => besselI0 (Real.exp u) ^ 2 * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 7 * Real.exp (1 * u)
      + besselI0 (Real.exp u) ^ 2 * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 7 * Real.exp (2 * u))
    hmeas hbound ib hlim
  have hD' : Filter.Tendsto (fun s : ℝ => mellP7 s) (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds (∫ u : ℝ, besselI0 (Real.exp u) ^ 2 * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 7 * Real.exp u)) := hD
  have h10 : Filter.Tendsto (fun s : ℝ => 10 / 7 * mellP7 s) (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds (10 / 7 * ∫ u : ℝ, besselI0 (Real.exp u) ^ 2 * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 7 * Real.exp u)) :=
    hD'.const_mul (10 / 7)
  have hval : (∫ u : ℝ, Real.exp u • (besselI0 (Real.exp u) ^ 2 * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 7))
      = ∫ t in Set.Ioi (0 : ℝ), besselI0 t ^ 2 * besselI1 t * besselK0 t ^ 7 :=
    integral_comp_exp (fun t : ℝ => besselI0 t ^ 2 * besselI1 t * besselK0 t ^ 7)
  have hfun : (fun u : ℝ => besselI0 (Real.exp u) ^ 2 * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 7 * Real.exp u)
      = fun u : ℝ => Real.exp u • (besselI0 (Real.exp u) ^ 2 * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 7) := by
    funext u
    show besselI0 (Real.exp u) ^ 2 * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 7 * Real.exp u
      = Real.exp u • (besselI0 (Real.exp u) ^ 2 * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 7)
    rw [smul_eq_mul, mul_comm (besselI0 (Real.exp u) ^ 2 * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 7) (Real.exp u)]
  have hR : (10 / 7 * ∫ u : ℝ, besselI0 (Real.exp u) ^ 2 * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 7 * Real.exp u)
      = 10 / 7 * ∫ t in Set.Ioi (0 : ℝ), besselI0 t ^ 2 * besselI1 t * besselK0 t ^ 7 := by
    rw [hfun, hval]
  have hR2 : (10 / 7 * ∫ t in Set.Ioi (0 : ℝ), besselI0 t ^ 2 * besselI1 t * besselK0 t ^ 7)
      = R82 := rfl
  rw [hR, hR2] at h10
  exact h10

/-! ## The pole of `M₃,₇` -/

theorem mellM37_pole : ∃ C : ℝ, ∀ s : ℝ, 0 < s → s ≤ 1 →
    |Real.exp (-a0 * s) * mellM 3 7 s - 5040 / s ^ 8| ≤ C := by
  have h13 : (1 : ℝ) < 3 := by norm_num
  obtain ⟨C, hC⟩ := mellM_sub_pole_bounded 2 5 (fun t ht => besselIK_le_inv_pow 3 4 ht)
    (fun s hs0 hs1 => integrable_besselIK_exp 3 2 hs0 (lt_of_le_of_lt hs1 h13))
  refine ⟨C, fun s hs0 hs1 => ?_⟩
  have h := hC s hs0 hs1
  have e0 : (5 + 1 + 1).factorial = 5040 := by decide
  have e : (((5 + 1 + 1).factorial : ℕ) : ℝ) = 5040 := by
    rw [e0]
    norm_num
  rw [e] at h
  exact h

/-! ## `T(s) - P₆(s)` -/

theorem TS_eq_mellM26 (s : ℝ) : TS s = mellM 2 6 s := by
  unfold TS mellM
  rw [mellU_eq_integral]
  refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
  show fB t ^ 2 * t ^ (s - 1) = besselI0 t ^ 2 * besselK0 t ^ 6 * t ^ (s - 1)
  unfold fB
  ring

/-- `P₆(s) = ∫₀¹ (a₀ - log t)⁶ t^{s-1} dt`. -/
noncomputable def P6 (s : ℝ) : ℝ :=
  720 / s ^ 7 + 720 * a0 / s ^ 6 + 360 * a0 ^ 2 / s ^ 5 + 120 * a0 ^ 3 / s ^ 4 + 30 * a0 ^ 4 / s ^ 3
    + 6 * a0 ^ 5 / s ^ 2 + a0 ^ 6 / s

theorem sum_range_eight (x : ℝ) :
    ∑ m ∈ Finset.range 8, x ^ m / (m.factorial : ℝ)
      = 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 + x ^ 7 / 5040 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.factorial] <;> ring

/-- `|eˣ - Σ_{j≤7} xʲ/j!| ≤ x⁸ · 9/(8!·8)` for `0 ≤ x ≤ 1` (Mathlib's `Real.exp_bound`). -/
theorem exp_sub_poly7_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 + x ^ 7 / 5040)|
      ≤ x ^ 8 * (9 / 322560) := by
  have hxa : |x| ≤ 1 := by
    rw [abs_of_nonneg hx0]
    exact hx1
  have hb := Real.exp_bound hxa (n := 8) (by norm_num)
  rw [sum_range_eight, abs_of_nonneg hx0] at hb
  exact hb.trans_eq (by norm_num [Nat.factorial])

/-- **`T(s) - P₆(s) → R₈,₂ + a₀⁷/7`** as `s → 0+`. -/
theorem tendsto_TS_sub_P6 :
    Tendsto (fun s : ℝ => TS s - P6 s) (𝓝[>] 0) (𝓝 (R82 + a0 ^ 7 / 7)) := by
  obtain ⟨C, hC⟩ := mellM37_pole
  have ha0 := a0_pos
  have ha1 := a0_lt_one
  have hg : Tendsto (fun s : ℝ => TS s - P6 s - 10 / 7 * mellP7 s) (𝓝[>] 0) (𝓝 (a0 ^ 7 / 7)) := by
    refine tendsto_of_abs_sub_le (C := |C| * Real.exp 1 / 7 + 720 * (9 / 322560)) (fun s hs0 hs1 => ?_)
    have hs : s ≠ 0 := hs0.ne'
    have hT : TS s = 10 / 7 * mellP7 s + s / 7 * mellM 3 7 s := by
      rw [TS_eq_mellM26]
      exact mellM26_eq hs0 hs1
    have hXY : Real.exp (a0 * s) * Real.exp (-a0 * s) = 1 := by
      rw [← Real.exp_add, show a0 * s + -a0 * s = 0 by ring, Real.exp_zero]
    have hx0 : 0 ≤ a0 * s := mul_nonneg ha0.le hs0.le
    have hx1 : a0 * s ≤ 1 := by nlinarith
    have key : 720 / s ^ 7 * (1 + a0 * s + (a0 * s) ^ 2 / 2 + (a0 * s) ^ 3 / 6 + (a0 * s) ^ 4 / 24
        + (a0 * s) ^ 5 / 120 + (a0 * s) ^ 6 / 720 + (a0 * s) ^ 7 / 5040) = P6 s + a0 ^ 7 / 7 := by
      unfold P6
      field_simp
      all_goals ring
    have k2 : s / 7 * Real.exp (a0 * s) * (5040 / s ^ 8) = 720 * Real.exp (a0 * s) / s ^ 7 := by
      field_simp
      all_goals ring
    have hid : TS s - P6 s - 10 / 7 * mellP7 s - a0 ^ 7 / 7
        = s / 7 * Real.exp (a0 * s) * (Real.exp (-a0 * s) * mellM 3 7 s - 5040 / s ^ 8)
          + 720 / s ^ 7 * (Real.exp (a0 * s) - (1 + a0 * s + (a0 * s) ^ 2 / 2 + (a0 * s) ^ 3 / 6
            + (a0 * s) ^ 4 / 24 + (a0 * s) ^ 5 / 120 + (a0 * s) ^ 6 / 720 + (a0 * s) ^ 7 / 5040)) := by
      linear_combination hT + (-(s / 7) * mellM 3 7 s) * hXY + k2 + key
    show |TS s - P6 s - 10 / 7 * mellP7 s - a0 ^ 7 / 7| ≤ (|C| * Real.exp 1 / 7 + 720 * (9 / 322560)) * s
    rw [hid]
    have hE := hC s hs0 hs1
    have hX : Real.exp (a0 * s) ≤ Real.exp 1 := Real.exp_le_exp.mpr hx1
    have hXp : 0 < Real.exp (a0 * s) := Real.exp_pos _
    have hs7 : 0 < s ^ 7 := pow_pos hs0 7
    have h1 : |s / 7 * Real.exp (a0 * s) * (Real.exp (-a0 * s) * mellM 3 7 s - 5040 / s ^ 8)|
        ≤ s / 7 * Real.exp 1 * |C| := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ s / 7 * Real.exp (a0 * s))]
      have hC' : |Real.exp (-a0 * s) * mellM 3 7 s - 5040 / s ^ 8| ≤ |C| := hE.trans (le_abs_self C)
      calc s / 7 * Real.exp (a0 * s) * |Real.exp (-a0 * s) * mellM 3 7 s - 5040 / s ^ 8|
          ≤ s / 7 * Real.exp 1 * |C| :=
            mul_le_mul (mul_le_mul_of_nonneg_left hX (by positivity)) hC' (abs_nonneg _)
              (by positivity)
    have h2 : |720 / s ^ 7 * (Real.exp (a0 * s) - (1 + a0 * s + (a0 * s) ^ 2 / 2 + (a0 * s) ^ 3 / 6
            + (a0 * s) ^ 4 / 24 + (a0 * s) ^ 5 / 120 + (a0 * s) ^ 6 / 720 + (a0 * s) ^ 7 / 5040))|
        ≤ 720 * (9 / 322560) * s := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 720 / s ^ 7)]
      have hb' := exp_sub_poly7_le hx0 hx1
      have has : a0 * s ≤ s := by nlinarith
      have hpow : (a0 * s) ^ 8 ≤ s ^ 8 := pow_le_pow_left₀ hx0 has 8
      calc 720 / s ^ 7 * |Real.exp (a0 * s) - (1 + a0 * s + (a0 * s) ^ 2 / 2 + (a0 * s) ^ 3 / 6
            + (a0 * s) ^ 4 / 24 + (a0 * s) ^ 5 / 120 + (a0 * s) ^ 6 / 720 + (a0 * s) ^ 7 / 5040)|
          ≤ 720 / s ^ 7 * ((a0 * s) ^ 8 * (9 / 322560)) :=
            mul_le_mul_of_nonneg_left hb' (by positivity)
        _ ≤ 720 / s ^ 7 * (s ^ 8 * (9 / 322560)) := by gcongr
        _ = 720 * (9 / 322560) * s := by
            field_simp
            all_goals ring
    calc |s / 7 * Real.exp (a0 * s) * (Real.exp (-a0 * s) * mellM 3 7 s - 5040 / s ^ 8)
          + 720 / s ^ 7 * (Real.exp (a0 * s) - (1 + a0 * s + (a0 * s) ^ 2 / 2 + (a0 * s) ^ 3 / 6
            + (a0 * s) ^ 4 / 24 + (a0 * s) ^ 5 / 120 + (a0 * s) ^ 6 / 720 + (a0 * s) ^ 7 / 5040))|
        ≤ |s / 7 * Real.exp (a0 * s) * (Real.exp (-a0 * s) * mellM 3 7 s - 5040 / s ^ 8)|
          + |720 / s ^ 7 * (Real.exp (a0 * s) - (1 + a0 * s + (a0 * s) ^ 2 / 2 + (a0 * s) ^ 3 / 6
            + (a0 * s) ^ 4 / 24 + (a0 * s) ^ 5 / 120 + (a0 * s) ^ 6 / 720 + (a0 * s) ^ 7 / 5040))| :=
          abs_add_le _ _
      _ ≤ s / 7 * Real.exp 1 * |C| + 720 * (9 / 322560) * s := add_le_add h1 h2
      _ = (|C| * Real.exp 1 / 7 + 720 * (9 / 322560)) * s := by ring
  refine (tendsto_mellP7.add hg).congr (fun s => ?_)
  ring

end Tower.C6
