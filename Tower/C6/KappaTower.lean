import Mathlib
import Tower.C6.QSeries2

/-!
# The Gram rung, step 10 (part 2): the polynomials `κ_K`, the towers, and their relation to `H_K`

* `hasDerivAt_cot_pi`: `∂ₓ cot(πx) = -π (1 + cot²(πx))`.
* `kap K`: `κ_1 = cot(πx)/2`, `κ_{K+1} = sK K · κ_K' / (2π)`; on `(0, 1)`, `∂ₓ κ_K = sK K · 2π · κ_{K+1}`
  (`hasDerivAt_kap`, a consequence of the towers), the same rule as for `H_K`; so the completed letter `2 H_K + κ_K`
  is closed under `∂ₓ`.
* The towers `GTw j x t = Σ_{n ≥ 1, J ≥ 0} n^j [e^{-2πn(J+x)t} + (-1)^{j+1} e^{-2πn(J+1-x)t}]` (`twr j 0`), with
  `∂ₓ GTw j = -2πt · GTw (j+1)` (`hasDerivAt_GTw`); the corrections `corrT` (`x - 1/2` for `j = 0`, `-1/(2πt)` for
  `j = 1`) obey the same rule.
* **`tower_eq_Hq`**: for `0 < x < 1`, `t > 0` and every `j`,
  `GTw j x t - corrT j x t = cL (j+1) · t^{-(j+1)} · (2 H_{j+1}(x, 1/t) + κ_{j+1}(x))`, `cL L = (-1)^{⌊L/2⌋}`.
  Induction on `j`: `j = 0` is the σ-map of weight one (`lO_one_eq_cot`); in the step the relation at `t = 1` gives the
  derivative of `κ_{j+1}` on `(0, 1)` (`hasDerivAt_kap_of_tower`), and both sides are differentiated in `x`.
  `Hq_eq_tower` is the same statement solved for the completed letter.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

/-! ### The derivative of `cot(πx)` -/

theorem hasDerivAt_cot_pi {x : ℝ} (hx : Real.sin (π * x) ≠ 0) :
    HasDerivAt (fun x : ℝ => Real.cot (π * x)) (-π * (1 + Real.cot (π * x) ^ 2)) x := by
  have h1 : HasDerivAt (fun x : ℝ => π * x) π x := by
    simpa using (hasDerivAt_id x).const_mul π
  have hd := h1.cos.div h1.sin hx
  have hf : (fun x : ℝ => Real.cot (π * x)) = fun x => Real.cos (π * x) / Real.sin (π * x) :=
    funext (fun y => Real.cot_eq_cos_div_sin (π * y))
  rw [hf]
  refine hd.congr_deriv ?_
  have hs2 : Real.sin (π * x) ^ 2 ≠ 0 := pow_ne_zero 2 hx
  have e : Real.cos (π * x) / Real.sin (π * x) * Real.sin (π * x) = Real.cos (π * x) := by
    rw [div_mul_eq_mul_div, mul_div_assoc, div_self hx, mul_one]
  rw [Real.cot_eq_cos_div_sin, div_eq_iff hs2]
  linear_combination
    (π * (Real.cos (π * x) / Real.sin (π * x) * Real.sin (π * x) + Real.cos (π * x))) * e

/-! ### The functions `κ_K` -/

theorem sK_mul_self (K : ℕ) : sK K * sK K = 1 := by
  by_cases h : Even K
  · rw [sK_of_even h]
    norm_num
  · rw [sK_of_odd h]
    norm_num

/-- `κ_1 = cot(πx)/2`, `κ_{K+1} = sK K · κ_K' / (2π)`.  (On `(0, 1)` these are the polynomials in `cot(πx)` of the paper;
only the recursion is used, and the derivative of `κ_K` on `(0, 1)` comes out of the towers, `hasDerivAt_kap`.) -/
noncomputable def kap : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | 1 => fun x => Real.cot (π * x) / 2
  | (K + 2) => fun x => sK (K + 1) / (2 * π) * deriv (kap (K + 1)) x

theorem kap_one (x : ℝ) : kap 1 x = Real.cot (π * x) / 2 := rfl

theorem kap_succ_succ (j : ℕ) (x : ℝ) : kap (j + 1 + 1) x = sK (j + 1) / (2 * π) * deriv (kap (j + 1)) x := rfl

/-- If `κ_K` is differentiable at `x`, its derivative is `sK K · 2π · κ_{K+1}(x)`. -/
theorem hasDerivAt_kap_of {j : ℕ} {x d : ℝ} (h : HasDerivAt (kap (j + 1)) d x) :
    HasDerivAt (kap (j + 1)) (sK (j + 1) * (2 * π) * kap (j + 1 + 1) x) x := by
  have hs := sK_mul_self (j + 1)
  have hb : 2 * π * (2 * π)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  refine h.congr_deriv ?_
  rw [kap_succ_succ, h.deriv]
  linear_combination (-(sK (j + 1) * sK (j + 1) * d)) * hb - d * hs

/-! ### The towers -/

/-- The towers of weight `j + 1`: `Σ_{n ≥ 1, J ≥ 0} n^j [e^{-2πn(J+x)t} + (-1)^{j+1} e^{-2πn(J+1-x)t}]`. -/
noncomputable def GTw (j : ℕ) (x t : ℝ) : ℝ := twr j 0 x t + (-1) ^ (j + 1) * twr j 0 (1 - x) t

theorem twrx_zero (a : ℕ) (x Y : ℝ) : twrx a 0 x Y = -(2 * π * Y) * twr (a + 1) 0 x Y := by
  have e : ∀ p : ℕ × ℕ,
      ((p.1 : ℝ) + 1) ^ a * ((((0 : ℕ) : ℝ) * ((p.2 : ℝ) + x) ^ (0 - 1)
        - 2 * π * ((p.1 : ℝ) + 1) * Y * ((p.2 : ℝ) + x) ^ 0)
        * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * Y * ((p.2 : ℝ) + x))))
      = -(2 * π * Y) * (((p.1 : ℝ) + 1) ^ (a + 1)
        * (((p.2 : ℝ) + x) ^ 0 * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * Y * ((p.2 : ℝ) + x))))) := by
    intro p
    rw [Nat.cast_zero, zero_mul, pow_zero]
    ring
  unfold twrx twr
  exact (tsum_congr e).trans tsum_mul_left

/-- **`∂ₓ GTw j = -2πt · GTw (j+1)`** on `0 < x < 1`. -/
theorem hasDerivAt_GTw (j : ℕ) {x t : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (ht : 0 < t) :
    HasDerivAt (fun x => GTw j x t) (-(2 * π * t) * GTw (j + 1) x t) x := by
  have h1 := hasDerivAt_tw j 0 hx0 hx1 ht
  have h2 := (hasDerivAt_tw j 0 (x := 1 - x) (by linarith) (by linarith) ht).comp x
    ((hasDerivAt_id' x).const_sub 1)
  have h5 := h1.fun_add (h2.const_mul ((-1 : ℝ) ^ (j + 1)))
  have h6 : HasDerivAt (fun x => GTw j x t)
      (twrx j 0 x t + (-1 : ℝ) ^ (j + 1) * (twrx j 0 (1 - x) t * -1)) x := h5
  refine h6.congr_deriv ?_
  rw [twrx_zero, twrx_zero]
  unfold GTw
  ring

/-- The polynomial corrections of the towers of weight one and two. -/
noncomputable def corrT : ℕ → ℝ → ℝ → ℝ
  | 0, x, _ => x - 1 / 2
  | 1, _, t => -(2 * π * t)⁻¹
  | (_ + 2), _, _ => 0

theorem corrT_zero (x t : ℝ) : corrT 0 x t = x - 1 / 2 := rfl

theorem hasDerivAt_corrT (j : ℕ) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x => corrT j x t) (-(2 * π * t) * corrT (j + 1) x t) x := by
  have h2 : 2 * π * t ≠ 0 := by positivity
  match j with
  | 0 =>
    show HasDerivAt (fun x : ℝ => x - 1 / 2) (-(2 * π * t) * -(2 * π * t)⁻¹) x
    rw [neg_mul_neg, mul_inv_cancel₀ h2]
    exact (hasDerivAt_id' x).sub_const (1 / 2)
  | 1 =>
    show HasDerivAt (fun _ : ℝ => -(2 * π * t)⁻¹) (-(2 * π * t) * 0) x
    rw [mul_zero]
    exact hasDerivAt_const x _
  | (n + 2) =>
    show HasDerivAt (fun _ : ℝ => (0 : ℝ)) (-(2 * π * t) * 0) x
    rw [mul_zero]
    exact hasDerivAt_const x _

/-- The signs `c_L = (-1)^{⌊L/2⌋}`: `c_1 = 1`, `c_{L+1} = -sK L · c_L`. -/
noncomputable def cL : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | (L + 2) => -sK (L + 1) * cL (L + 1)

theorem cL_one : cL 1 = 1 := rfl

theorem cL_succ_succ (L : ℕ) : cL (L + 1 + 1) = -sK (L + 1) * cL (L + 1) := by
  rfl

theorem cL_mul_self (L : ℕ) : cL (L + 1) * cL (L + 1) = 1 := by
  induction L with
  | zero =>
    show cL 1 * cL 1 = 1
    rw [cL_one]
    norm_num
  | succ L ih =>
    have hs := sK_mul_self (L + 1)
    rw [cL_succ_succ]
    linear_combination (cL (L + 1) * cL (L + 1)) * hs + ih

/-! ### The towers and the letters `H_K` -/

/-- At `t = 1` the relation of weight `j + 1` solves for `κ_{j+1}` on `(0, 1)`. -/
theorem kap_eq_of_tower (j : ℕ)
    (ih : ∀ t : ℝ, 0 < t → ∀ x : ℝ, 0 < x → x < 1 →
      GTw j x t - corrT j x t = cL (j + 1) * t⁻¹ ^ (j + 1) * (2 * Hq (j + 1) x t⁻¹ + kap (j + 1) x))
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    kap (j + 1) x = cL (j + 1) * (GTw j x 1 - corrT j x 1) - 2 * Hq (j + 1) x 1 := by
  have e := ih 1 one_pos x hx0 hx1
  have hc := cL_mul_self j
  simp only [inv_one, one_pow, mul_one] at e
  linear_combination (-cL (j + 1)) * e - (2 * Hq (j + 1) x 1 + kap (j + 1) x) * hc

/-- The relation of weight `j + 1` makes `κ_{j+1}` differentiable on `(0, 1)`, with derivative `sK · 2π · κ_{j+2}`. -/
theorem hasDerivAt_kap_of_tower (j : ℕ)
    (ih : ∀ t : ℝ, 0 < t → ∀ x : ℝ, 0 < x → x < 1 →
      GTw j x t - corrT j x t = cL (j + 1) * t⁻¹ ^ (j + 1) * (2 * Hq (j + 1) x t⁻¹ + kap (j + 1) x))
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (kap (j + 1)) (sK (j + 1) * (2 * π) * kap (j + 1 + 1) x) x := by
  have hf := (((hasDerivAt_GTw j hx0 hx1 one_pos).fun_sub (hasDerivAt_corrT j x one_pos)).const_mul
    (cL (j + 1))).fun_sub ((hasDerivAt_Hq_x j one_pos x).const_mul 2)
  have hev : kap (j + 1) =ᶠ[𝓝 x]
      (fun x' => cL (j + 1) * (GTw j x' 1 - corrT j x' 1) - 2 * Hq (j + 1) x' 1) :=
    Filter.eventually_of_mem (Ioo_mem_nhds hx0 hx1) (fun x' hx' => kap_eq_of_tower j ih hx'.1 hx'.2)
  exact hasDerivAt_kap_of (hf.congr_of_eventuallyEq hev)

/-- **The towers in terms of the completed letters** (Lemma 60′): for `0 < x < 1`, `t > 0`,
`GT_{j+1}(x, t) - corr = c_{j+1} t^{-(j+1)} (2 H_{j+1}(x, 1/t) + κ_{j+1}(x))`. -/
theorem tower_eq_Hq (j : ℕ) : ∀ t : ℝ, 0 < t → ∀ x : ℝ, 0 < x → x < 1 →
    GTw j x t - corrT j x t
      = cL (j + 1) * t⁻¹ ^ (j + 1) * (2 * Hq (j + 1) x t⁻¹ + kap (j + 1) x) := by
  induction j with
  | zero =>
    intro t ht x hx0 hx1
    have hy : 0 < t⁻¹ := inv_pos.mpr ht
    have hti : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
    have h := lO_one_eq_cot hx0 hx1 hy
    have hH : Hq (0 + 1) x t⁻¹ = qs 0 0 x t⁻¹ := Hq_succ_of_odd (j := 0) (by decide) x t⁻¹
    have hl : lO 1 x t⁻¹ = -2 * qs 0 0 x t⁻¹ := congrArg (fun v => -2 * v) (ls_eq_qs 1 x t⁻¹)
    have hG : lO1G x t⁻¹ = t * (bernoulliFun 1 x - twr 0 0 x t + twr 0 0 (1 - x) t) := by
      unfold lO1G
      rw [inv_inv]
    have hB := bernoulliFun_one x
    have hk : kap (0 + 1) x = Real.cot (π * x) / 2 := kap_one x
    have hc : cL (0 + 1) = 1 := cL_one
    unfold GTw
    rw [corrT_zero, hc, hH, hk]
    linear_combination hB - t⁻¹ * hl + t⁻¹ * h + t⁻¹ * hG
      + (bernoulliFun 1 x - twr 0 0 x t + twr 0 0 (1 - x) t) * hti
  | succ j ih =>
    intro t ht x hx0 hx1
    have hy : 0 < t⁻¹ := inv_pos.mpr ht
    have hti : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
    have hk := hasDerivAt_kap_of_tower j ih hx0 hx1
    have hL := (hasDerivAt_GTw j hx0 hx1 ht).fun_sub (hasDerivAt_corrT j x ht)
    have hR1 := ((hasDerivAt_Hq_x j hy x).const_mul 2).fun_add hk
    have hR := hR1.const_mul (cL (j + 1) * t⁻¹ ^ (j + 1))
    have hev : (fun x' => GTw j x' t - corrT j x' t)
        =ᶠ[𝓝 x] (fun x' => cL (j + 1) * t⁻¹ ^ (j + 1) * (2 * Hq (j + 1) x' t⁻¹ + kap (j + 1) x')) :=
      Filter.eventually_of_mem (Ioo_mem_nhds hx0 hx1) (fun x' hx' => ih t ht x' hx'.1 hx'.2)
    have hL' := hR.congr_of_eventuallyEq hev
    have key := hL.unique hL'
    have h2 : 2 * π * t ≠ 0 := by positivity
    rw [cL_succ_succ]
    apply mul_left_cancel₀ (neg_ne_zero.mpr h2)
    linear_combination key
      - (cL (j + 1) * t⁻¹ ^ (j + 1) * (2 * π) * sK (j + 1)
        * (2 * Hq (j + 1 + 1) x t⁻¹ + kap (j + 1 + 1) x)) * hti

/-- **`∂ₓ κ_K = sK K · 2π · κ_{K+1}`** on `(0, 1)` (`K = j + 1`), the rule of `H_K`. -/
theorem hasDerivAt_kap (j : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (kap (j + 1)) (sK (j + 1) * (2 * π) * kap (j + 1 + 1) x) x :=
  hasDerivAt_kap_of_tower j (tower_eq_Hq j) hx0 hx1

/-- The completed letter through the tower: `2 H_K(x, Z) + κ_K(x) = c_K Z^{-K} (GT_K(x, 1/Z) - corr)`, `K = j + 1`. -/
theorem Hq_eq_tower (j : ℕ) {x Z : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hZ : 0 < Z) :
    2 * Hq (j + 1) x Z + kap (j + 1) x
      = cL (j + 1) * Z⁻¹ ^ (j + 1) * (GTw j x Z⁻¹ - corrT j x Z⁻¹) := by
  have h := tower_eq_Hq j Z⁻¹ (inv_pos.mpr hZ) x hx0 hx1
  rw [inv_inv] at h
  have hc := cL_mul_self j
  have hz : Z⁻¹ ^ (j + 1) * Z ^ (j + 1) = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hZ.ne', one_pow]
  rw [h]
  linear_combination (-(2 * Hq (j + 1) x Z + kap (j + 1) x) * (Z⁻¹ ^ (j + 1) * Z ^ (j + 1))) * hc
    - (2 * Hq (j + 1) x Z + kap (j + 1) x) * hz

end Tower.C6
