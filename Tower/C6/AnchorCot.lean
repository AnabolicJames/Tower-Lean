import Mathlib
import Tower.C6.AnchorPsi2

/-!
# The anchor, Ψ-side step 3: the soft `κ₁`, `u cot u = 1 - u²/3 - u⁴/45 + O(u⁶)`

At `t = 1/3 - s` the singular letters are `κ_K(1 - 3s)`, polynomials in `κ₁(1 - 3s) = -w/(6πs)` with `w = 3πs·cot(3πs)`
(**`kap_one_soft`**), and their partners are polynomials in `s`.  The only analytic input for the constant term is the expansion
of `w`:  for `0 < u ≤ 1`,

`1 - u²/3 - u⁴/45 - u⁶/360 ≤ u cot u ≤ 1 - u²/3 - u⁴/45`  (**`ucot_ge`**, **`ucot_le`**),

from the Taylor chain `cos_le_quartic → sin_le_quintic → cos_ge_sextic → sin_ge_septic` (each by monotonicity from the previous one).
-/

namespace Tower.C6

open Real Set

/-- `f(0) = 0` and `f' ≥ 0` on `[0, ∞)` give `f ≥ 0` on `[0, ∞)`. -/
theorem nonneg_of_hasDerivAt_nonneg_of_zero {f f' : ℝ → ℝ} (hf : ∀ y, HasDerivAt f (f' y) y) (h0 : f 0 = 0)
    (hd : ∀ y, 0 ≤ y → 0 ≤ f' y) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hmono : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun y _ => (hf y).continuousAt.continuousWithinAt)
      (fun y _ => (hf y).differentiableAt.differentiableWithinAt) (fun y hy => ?_)
    rw [interior_Ici] at hy
    rw [(hf y).deriv]
    exact hd y (le_of_lt hy)
  have h := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  rw [h0] at h
  exact h

theorem cos_le_quartic {x : ℝ} (hx : 0 ≤ x) : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have hd : ∀ y : ℝ, HasDerivAt (fun y => 1 - y ^ 2 / 2 + y ^ 4 / 24 - Real.cos y) (-y + y ^ 3 / 6 + Real.sin y) y := by
    intro y
    have h := (((hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_pow 2 y).div_const 2)).add
      ((hasDerivAt_pow 4 y).div_const 24)).sub (Real.hasDerivAt_cos y)
    refine h.congr_deriv ?_
    first
      | (norm_num; done)
      | (norm_num; ring1)
      | (simp; ring1)
      | (push_cast; ring1)
  have h := nonneg_of_hasDerivAt_nonneg_of_zero hd (by norm_num)
    (fun y hy => by have := Real.sin_ge_sub_cube hy; show 0 ≤ -y + y ^ 3 / 6 + Real.sin y; linarith) hx
  have h' : 0 ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - Real.cos x := h
  linarith

theorem sin_le_quintic {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have hd : ∀ y : ℝ, HasDerivAt (fun y => y - y ^ 3 / 6 + y ^ 5 / 120 - Real.sin y)
      (1 - y ^ 2 / 2 + y ^ 4 / 24 - Real.cos y) y := by
    intro y
    have h := (((hasDerivAt_id' (x := y)).sub ((hasDerivAt_pow 3 y).div_const 6)).add
      ((hasDerivAt_pow 5 y).div_const 120)).sub (Real.hasDerivAt_sin y)
    refine h.congr_deriv ?_
    first
      | (norm_num; done)
      | (norm_num; ring1)
      | (simp; ring1)
      | (push_cast; ring1)
  have h := nonneg_of_hasDerivAt_nonneg_of_zero hd (by norm_num)
    (fun y hy => by have := cos_le_quartic hy; show 0 ≤ 1 - y ^ 2 / 2 + y ^ 4 / 24 - Real.cos y; linarith) hx
  have h' : 0 ≤ x - x ^ 3 / 6 + x ^ 5 / 120 - Real.sin x := h
  linarith

theorem cos_ge_sextic {x : ℝ} (hx : 0 ≤ x) : 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  have hd : ∀ y : ℝ, HasDerivAt (fun y => Real.cos y - 1 + y ^ 2 / 2 - y ^ 4 / 24 + y ^ 6 / 720)
      (-Real.sin y + y - y ^ 3 / 6 + y ^ 5 / 120) y := by
    intro y
    have h := ((((Real.hasDerivAt_cos y).sub (hasDerivAt_const y (1 : ℝ))).add ((hasDerivAt_pow 2 y).div_const 2)).sub
      ((hasDerivAt_pow 4 y).div_const 24)).add ((hasDerivAt_pow 6 y).div_const 720)
    refine h.congr_deriv ?_
    first
      | (norm_num; done)
      | (norm_num; ring1)
      | (simp; ring1)
      | (push_cast; ring1)
  have h := nonneg_of_hasDerivAt_nonneg_of_zero hd (by norm_num)
    (fun y hy => by
      have := sin_le_quintic hy; show 0 ≤ -Real.sin y + y - y ^ 3 / 6 + y ^ 5 / 120; linarith) hx
  have h' : 0 ≤ Real.cos x - 1 + x ^ 2 / 2 - x ^ 4 / 24 + x ^ 6 / 720 := h
  linarith

theorem sin_ge_septic {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ Real.sin x := by
  have hd : ∀ y : ℝ, HasDerivAt (fun y => Real.sin y - y + y ^ 3 / 6 - y ^ 5 / 120 + y ^ 7 / 5040)
      (Real.cos y - 1 + y ^ 2 / 2 - y ^ 4 / 24 + y ^ 6 / 720) y := by
    intro y
    have h := ((((Real.hasDerivAt_sin y).sub (hasDerivAt_id' (x := y))).add ((hasDerivAt_pow 3 y).div_const 6)).sub
      ((hasDerivAt_pow 5 y).div_const 120)).add ((hasDerivAt_pow 7 y).div_const 5040)
    refine h.congr_deriv ?_
    first
      | (norm_num; done)
      | (norm_num; ring1)
      | (simp; ring1)
      | (push_cast; ring1)
  have h := nonneg_of_hasDerivAt_nonneg_of_zero hd (by norm_num)
    (fun y hy => by
      have := cos_ge_sextic hy; show 0 ≤ Real.cos y - 1 + y ^ 2 / 2 - y ^ 4 / 24 + y ^ 6 / 720; linarith) hx
  have h' : 0 ≤ Real.sin x - x + x ^ 3 / 6 - x ^ 5 / 120 + x ^ 7 / 5040 := h
  linarith

theorem ucot_eq {u : ℝ} : u * Real.cot u = u * Real.cos u / Real.sin u := by
  rw [Real.cot_eq_cos_div_sin]
  ring

/-- **`u cot u ≤ 1 - u²/3 - u⁴/45`** for `0 < u ≤ 1`. -/
theorem ucot_le {u : ℝ} (h0 : 0 < u) (h1 : u ≤ 1) : u * Real.cot u ≤ 1 - u ^ 2 / 3 - u ^ 4 / 45 := by
  have hs : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_gt_three])
  have hu2 : u ^ 2 ≤ 1 := by nlinarith
  have hu4 : u ^ 4 ≤ u ^ 2 := by nlinarith [sq_nonneg u]
  have hW : 0 ≤ 1 - u ^ 2 / 3 - u ^ 4 / 45 := by linarith
  have hc := cos_le_quartic h0.le
  have hsn := sin_ge_septic h0.le
  have ha : u * Real.cos u ≤ u * (1 - u ^ 2 / 2 + u ^ 4 / 24) := mul_le_mul_of_nonneg_left hc h0.le
  have hb : (1 - u ^ 2 / 3 - u ^ 4 / 45) * (u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040)
      ≤ (1 - u ^ 2 / 3 - u ^ 4 / 45) * Real.sin u := mul_le_mul_of_nonneg_left hsn hW
  have hP : u * (1 - u ^ 2 / 2 + u ^ 4 / 24) - (1 - u ^ 2 / 3 - u ^ 4 / 45) * (u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040)
      ≤ 0 := by
    have e : u * (1 - u ^ 2 / 2 + u ^ 4 / 24) - (1 - u ^ 2 / 3 - u ^ 4 / 45) * (u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040)
        = -(u ^ 7 * (u ^ 4 - 27 * u ^ 2 + 165)) / 226800 := by ring
    rw [e]
    have h7 : 0 ≤ u ^ 7 := by positivity
    have hq : 0 ≤ u ^ 4 - 27 * u ^ 2 + 165 := by nlinarith [sq_nonneg u]
    have := mul_nonneg h7 hq
    linarith
  rw [ucot_eq, div_le_iff₀ hs]
  linarith

/-- **`1 - u²/3 - u⁴/45 - u⁶/360 ≤ u cot u`** for `0 < u ≤ 1`. -/
theorem ucot_ge {u : ℝ} (h0 : 0 < u) (h1 : u ≤ 1) : 1 - u ^ 2 / 3 - u ^ 4 / 45 - u ^ 6 / 360 ≤ u * Real.cot u := by
  have hs : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_gt_three])
  have hu2 : u ^ 2 ≤ 1 := by nlinarith
  have hu4 : u ^ 4 ≤ u ^ 2 := by nlinarith [sq_nonneg u]
  have hW : 0 ≤ 1 - u ^ 2 / 3 - u ^ 4 / 45 := by linarith
  have hu3 : u ^ 3 ≤ u := by nlinarith
  have hc := cos_ge_sextic h0.le
  have hsn := sin_le_quintic h0.le
  have hs3 := Real.sin_ge_sub_cube h0.le
  have ha : u * (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720) ≤ u * Real.cos u := mul_le_mul_of_nonneg_left hc h0.le
  have hb : (1 - u ^ 2 / 3 - u ^ 4 / 45) * Real.sin u ≤ (1 - u ^ 2 / 3 - u ^ 4 / 45) * (u - u ^ 3 / 6 + u ^ 5 / 120) :=
    mul_le_mul_of_nonneg_left hsn hW
  have hP : -(u ^ 7 / 432)
      ≤ u * (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720) - (1 - u ^ 2 / 3 - u ^ 4 / 45) * (u - u ^ 3 / 6 + u ^ 5 / 120) := by
    have e : u * (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720) - (1 - u ^ 2 / 3 - u ^ 4 / 45) * (u - u ^ 3 / 6 + u ^ 5 / 120)
        = u ^ 9 / 5400 - u ^ 7 / 432 := by ring
    rw [e]
    have h9 : 0 ≤ u ^ 9 := by positivity
    linarith
  have hsin56 : 5 * u / 6 ≤ Real.sin u := by linarith
  have he : u ^ 6 * (5 * u / 6) ≤ u ^ 6 * Real.sin u := mul_le_mul_of_nonneg_left hsin56 (by positivity)
  rw [ucot_eq, le_div_iff₀ hs]
  linarith

/-- `κ₁(1 - x) = -κ₁(x)`. -/
theorem kap_one_one_sub (x : ℝ) : kap 1 (1 - x) = -kap 1 x := by
  rw [kap_one, kap_one, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin]
  have e : π * (1 - x) = π - π * x := by ring
  rw [e, Real.cos_pi_sub, Real.sin_pi_sub]
  ring

/-- **`κ₁(1 - 3s) = -(3πs·cot(3πs))/(6πs)`** for `s ≠ 0`. -/
theorem kap_one_soft {s : ℝ} (hs : s ≠ 0) :
    kap 1 (1 - 3 * s) = -(3 * π * s * Real.cot (3 * π * s)) / (6 * π * s) := by
  rw [kap_one_one_sub, kap_one, show π * (3 * s) = 3 * π * s by ring]
  have h6 : (6 * π * s) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hs
  rw [eq_div_iff h6]
  ring

end Tower.C6
