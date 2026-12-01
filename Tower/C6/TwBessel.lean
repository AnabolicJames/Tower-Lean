import Mathlib
import Tower.RV6.Defs
import Tower.RV6.BesselI
import Tower.RV6.BesselK
import Tower.RV6.BesselW
import Tower.RV6.BesselR
import Tower.RV6.KZero

/-!
# The Casoratian route to `RungR2`: pointwise bounds for products of eight Bessel factors

`TwMax.lean` reduces `RungR2` to one instance of `TwHyp`.  This file proves the pointwise bounds
that instance needs.  With `X = I₀`, `Y = t I₁`, `Z = K₀`, `V = t K₁` and
`twMono a b c d = X^a Y^b Z^c V^d`:

* large `t`: `t K₁(t) ≤ 8 K₀(7t/8)` (`mul_besselK1_le_besselK0`, from `y e^{-ty} ≤ (8/t) e^{-7ty/8}` under the
  integral), `K₀(x) ≤ 2 e^{-x}` for `x ≥ 7/8`, `t I₁(t) ≤ 8 e^{9t/8}`; hence `twMono a b c d t ≤ C e^{-t}` for
  `t ≥ 1` whenever `9(a+b) + 8 ≤ 7(c+d)` (`twMono_le_exp`);
* small `t`: `twMono a b c d t ≤ e^{a+b} t^b λ(t)^c` on `(0, 1]`, with `λ(t) = 1 + log(2/t)` (`twLam`), and
  `λ(t)^m ≤ C t^{-δ}` for every `δ > 0` (`twLam_pow_le`);
* `K₀` to second order at `0`: with `a₀ = log 2 + eulerW` (`twKap`),
  `0 ≤ K₀(t) - (a₀ - log t) ≤ t² (1/2 + log(2/t)/4)` on `(0, 1]` (`besselK0_sub_log_nonneg`,
  `besselK0_sub_log_le`).  The repository's `abs_besselK0_add_log_le` is the first-order statement
  `|K₀(t) - (a₀ - log t)| ≤ t/2`; the second order comes from `(K₀ + log t)' = (1 - t K₁)/t`,
  `(t K₁)' = -t K₀` and three monotonicity arguments (`nonneg_of_hasDerivAt_nonneg`);
* hence, with the truncated logarithm `twLg t = max (a₀ - log t) 0`:
  `|I₀(t)^a K₀(t)^n - twLg(t)^n| ≤ C t² λ(t)^{n+1}` on `(0, 1]` (`abs_besselIK_sub_twLg_le`).  This is what makes
  the Mellin transform of `I₀^a K₀^n` minus its pole `n! e^{a₀ s}/s^{n+1}` analytic on `Re s > -2`.
-/

namespace Tower.C6

open Real MeasureTheory
open Tower.RV6 (besselI0 besselI1 besselK0 besselK1 eulerW)

/-! ## Large arguments -/

/-- `t K₁(t) ≤ 8 K₀(7t/8)`: under the integral, `y e^{-ty} ≤ (8/t) e^{-7ty/8}` for `y = cosh u`. -/
theorem mul_besselK1_le_besselK0 {t : ℝ} (ht : 0 < t) :
    t * besselK1 t ≤ 8 * besselK0 (7 * t / 8) := by
  have h78 : 0 < 7 * t / 8 := by positivity
  rw [Tower.RV6.besselK1_eq, Tower.RV6.besselK0_eq, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_mono_on ((Tower.RV6.integrable_kf ht 1 (by norm_num)).const_mul t)
    ((Tower.RV6.integrable_kf h78 0 (by norm_num)).const_mul 8) measurableSet_Ioi (fun u _ => ?_)
  have hz : t * Real.cosh u / 8 ≤ Real.exp (t * Real.cosh u / 8) := by
    have h := Real.add_one_le_exp (t * Real.cosh u / 8)
    linarith
  show t * (Real.exp (-t * Real.cosh u) * Real.cosh u ^ 1)
      ≤ 8 * (Real.exp (-(7 * t / 8) * Real.cosh u) * Real.cosh u ^ 0)
  rw [pow_one, pow_zero, mul_one]
  have e : Real.exp (-t * Real.cosh u)
      = Real.exp (-(7 * t / 8) * Real.cosh u) * Real.exp (-(t * Real.cosh u / 8)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [e]
  have hE : 0 < Real.exp (-(7 * t / 8) * Real.cosh u) := Real.exp_pos _
  have h1 : t * Real.cosh u * Real.exp (-(t * Real.cosh u / 8)) ≤ 8 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith
  calc t * (Real.exp (-(7 * t / 8) * Real.cosh u) * Real.exp (-(t * Real.cosh u / 8)) * Real.cosh u)
      = Real.exp (-(7 * t / 8) * Real.cosh u)
          * (t * Real.cosh u * Real.exp (-(t * Real.cosh u / 8))) := by ring
    _ ≤ Real.exp (-(7 * t / 8) * Real.cosh u) * 8 := mul_le_mul_of_nonneg_left h1 hE.le
    _ = 8 * Real.exp (-(7 * t / 8) * Real.cosh u) := by ring

/-- `K₀(x) ≤ 2 e^{-x}` for `x ≥ 7/8`. -/
theorem besselK0_le_two_exp {x : ℝ} (hx : 7 / 8 ≤ x) : besselK0 x ≤ 2 * Real.exp (-x) := by
  have hx0 : 0 < x := by linarith
  have h := Tower.RV6.besselK0_le_exp_mul_sqrt hx0
  have hs : Real.sqrt (π / (2 * x)) ≤ 2 := by
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    rw [div_le_iff₀ (by positivity)]
    have h4 := Real.pi_le_four
    have e : (2 : ℝ) ^ 2 * (2 * x) = 8 * x := by ring
    rw [e]
    linarith
  calc besselK0 x ≤ Real.exp (-x) * Real.sqrt (π / (2 * x)) := h
    _ ≤ Real.exp (-x) * 2 := mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le
    _ = 2 * Real.exp (-x) := by ring

/-- `t K₁(t) ≤ 16 e^{-7t/8}` for `t ≥ 1`. -/
theorem mul_besselK1_le_exp {t : ℝ} (ht : 1 ≤ t) :
    t * besselK1 t ≤ 16 * Real.exp (-(7 * t / 8)) := by
  have h0 : 0 < t := by linarith
  have h1 := mul_besselK1_le_besselK0 h0
  have h2 := besselK0_le_two_exp (x := 7 * t / 8) (by linarith)
  linarith

/-- `sinh t ≤ e^t`. -/
theorem sinh_le_exp (t : ℝ) : Real.sinh t ≤ Real.exp t := by
  rw [Real.sinh_eq]
  have h1 := Real.exp_pos (-t)
  have h2 := Real.exp_pos t
  linarith

/-- `t I₁(t) ≤ 8 e^{9t/8}` for `t ≥ 0`. -/
theorem mul_besselI1_le_exp {t : ℝ} (ht : 0 ≤ t) :
    t * besselI1 t ≤ 8 * Real.exp (9 * t / 8) := by
  have h1 : besselI1 t ≤ Real.exp t := (Tower.RV6.besselI1_le_sinh ht).trans (sinh_le_exp t)
  have h3 : t ≤ 8 * Real.exp (t / 8) := by
    have h := Real.add_one_le_exp (t / 8)
    linarith
  have h4 : Real.exp (9 * t / 8) = Real.exp (t / 8) * Real.exp t := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h4]
  have hI : 0 ≤ besselI1 t := Tower.RV6.besselI1_nonneg ht
  calc t * besselI1 t ≤ 8 * Real.exp (t / 8) * Real.exp t :=
        mul_le_mul h3 h1 hI (mul_nonneg (by norm_num) (Real.exp_pos _).le)
    _ = 8 * (Real.exp (t / 8) * Real.exp t) := by ring

/-! ## The monomials `I₀^a (t I₁)^b K₀^c (t K₁)^d` -/

/-- `I₀(t)^a (t I₁(t))^b K₀(t)^c (t K₁(t))^d`. -/
noncomputable def twMono (a b c d : ℕ) (t : ℝ) : ℝ :=
  besselI0 t ^ a * (t * besselI1 t) ^ b * besselK0 t ^ c * (t * besselK1 t) ^ d

theorem twMono_nonneg (a b c d : ℕ) {t : ℝ} (ht : 0 < t) : 0 ≤ twMono a b c d t := by
  have h1 : 0 ≤ besselI0 t := (Tower.RV6.besselI0_pos t).le
  have h2 : 0 ≤ t * besselI1 t := mul_nonneg ht.le (Tower.RV6.besselI1_nonneg ht.le)
  have h3 : 0 ≤ besselK0 t := Tower.RV6.besselK0_nonneg t
  have h4 : 0 ≤ t * besselK1 t := mul_nonneg ht.le (Tower.RV6.besselK1_pos ht).le
  exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h1 a) (pow_nonneg h2 b)) (pow_nonneg h3 c))
    (pow_nonneg h4 d)

/-- For `t ≥ 1` and `9(a+b) + 8 ≤ 7(c+d)`: `I₀^a (tI₁)^b K₀^c (tK₁)^d ≤ 8^b 2^c 16^d e^{-t}`. -/
theorem twMono_le_exp {a b c d : ℕ} (h : 9 * (a + b) + 8 ≤ 7 * (c + d)) {t : ℝ} (ht : 1 ≤ t) :
    twMono a b c d t ≤ 8 ^ b * 2 ^ c * 16 ^ d * Real.exp (-t) := by
  have h0 : 0 < t := by linarith
  have hX : besselI0 t ≤ Real.exp t := Tower.RV6.besselI0_le_exp h0
  have hY := mul_besselI1_le_exp h0.le
  have hZ := besselK0_le_two_exp (x := t) (by linarith)
  have hV := mul_besselK1_le_exp ht
  have hX0 : 0 ≤ besselI0 t := (Tower.RV6.besselI0_pos t).le
  have hY0 : 0 ≤ t * besselI1 t := mul_nonneg h0.le (Tower.RV6.besselI1_nonneg h0.le)
  have hZ0 : 0 ≤ besselK0 t := Tower.RV6.besselK0_nonneg t
  have hV0 : 0 ≤ t * besselK1 t := mul_nonneg h0.le (Tower.RV6.besselK1_pos h0).le
  have e1 : besselI0 t ^ a ≤ Real.exp ((a : ℝ) * t) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ hX0 hX a
  have e2 : (t * besselI1 t) ^ b ≤ 8 ^ b * Real.exp ((b : ℝ) * (9 * t / 8)) := by
    rw [Real.exp_nat_mul, ← mul_pow]
    exact pow_le_pow_left₀ hY0 hY b
  have e3 : besselK0 t ^ c ≤ 2 ^ c * Real.exp ((c : ℝ) * (-t)) := by
    rw [Real.exp_nat_mul, ← mul_pow]
    exact pow_le_pow_left₀ hZ0 hZ c
  have e4 : (t * besselK1 t) ^ d ≤ 16 ^ d * Real.exp ((d : ℝ) * (-(7 * t / 8))) := by
    rw [Real.exp_nat_mul, ← mul_pow]
    exact pow_le_pow_left₀ hV0 hV d
  have hr : (9 : ℝ) * ((a : ℝ) + b) + 8 ≤ 7 * ((c : ℝ) + d) := by exact_mod_cast h
  have hexp : (a : ℝ) * t + (b : ℝ) * (9 * t / 8) + (c : ℝ) * (-t) + (d : ℝ) * (-(7 * t / 8)) ≤ -t := by
    have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    nlinarith [mul_nonneg h0.le (sub_nonneg.mpr hr), mul_nonneg h0.le ha, mul_nonneg h0.le hc]
  have hC : (0 : ℝ) ≤ 8 ^ b * 2 ^ c * 16 ^ d := by positivity
  unfold twMono
  calc besselI0 t ^ a * (t * besselI1 t) ^ b * besselK0 t ^ c * (t * besselK1 t) ^ d
      ≤ Real.exp ((a : ℝ) * t) * (8 ^ b * Real.exp ((b : ℝ) * (9 * t / 8)))
          * (2 ^ c * Real.exp ((c : ℝ) * (-t))) * (16 ^ d * Real.exp ((d : ℝ) * (-(7 * t / 8)))) :=
        mul_le_mul (mul_le_mul (mul_le_mul e1 e2 (pow_nonneg hY0 b) (Real.exp_pos _).le) e3
          (pow_nonneg hZ0 c) (by positivity)) e4 (pow_nonneg hV0 d) (by positivity)
    _ = 8 ^ b * 2 ^ c * 16 ^ d * Real.exp ((a : ℝ) * t + (b : ℝ) * (9 * t / 8) + (c : ℝ) * (-t)
          + (d : ℝ) * (-(7 * t / 8))) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_add]
        ring
    _ ≤ 8 ^ b * 2 ^ c * 16 ^ d * Real.exp (-t) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hC

/-! ## Small arguments -/

/-- `λ(t) = 1 + log(2/t)`: the size of `K₀` on `(0, 1]`. -/
noncomputable def twLam (t : ℝ) : ℝ := 1 + Real.log (2 / t)

theorem twLam_eq {t : ℝ} (ht : 0 < t) : twLam t = 1 + (Real.log 2 - Real.log t) := by
  unfold twLam
  rw [Real.log_div (by norm_num) ht.ne']

theorem log_two_sub_log_nonneg {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    0 ≤ Real.log 2 - Real.log t := by
  have h1 : Real.log t ≤ 0 := Real.log_nonpos ht.le ht1
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  linarith

theorem one_le_twLam {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) : 1 ≤ twLam t := by
  rw [twLam_eq ht]
  have h := log_two_sub_log_nonneg ht ht1
  linarith

theorem besselK0_le_twLam {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) : besselK0 t ≤ twLam t :=
  Tower.RV6.besselK0_le_one_add_log ht ht1

/-- On `(0, 1]`: `I₀^a (tI₁)^b K₀^c (tK₁)^d ≤ e^{a+b} t^b λ(t)^c`. -/
theorem twMono_le_small (a b c d : ℕ) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    twMono a b c d t ≤ Real.exp 1 ^ (a + b) * t ^ b * twLam t ^ c := by
  have he : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  have hX : besselI0 t ≤ Real.exp 1 :=
    (Tower.RV6.besselI0_le_exp ht).trans (Real.exp_le_exp.mpr ht1)
  have hI1 : besselI1 t ≤ Real.exp 1 :=
    ((Tower.RV6.besselI1_le_sinh ht.le).trans (sinh_le_exp t)).trans (Real.exp_le_exp.mpr ht1)
  have hY : t * besselI1 t ≤ t * Real.exp 1 := mul_le_mul_of_nonneg_left hI1 ht.le
  have hZ : besselK0 t ≤ twLam t := besselK0_le_twLam ht ht1
  have hV : t * besselK1 t ≤ 1 := Tower.RV6.mul_besselK1_le_one ht
  have hX0 : 0 ≤ besselI0 t := (Tower.RV6.besselI0_pos t).le
  have hY0 : 0 ≤ t * besselI1 t := mul_nonneg ht.le (Tower.RV6.besselI1_nonneg ht.le)
  have hZ0 : 0 ≤ besselK0 t := Tower.RV6.besselK0_nonneg t
  have hV0 : 0 ≤ t * besselK1 t := mul_nonneg ht.le (Tower.RV6.besselK1_pos ht).le
  have hL0 : 0 ≤ twLam t := by
    have h := one_le_twLam ht ht1
    linarith
  have hte : 0 ≤ t * Real.exp 1 := mul_nonneg ht.le he
  unfold twMono
  calc besselI0 t ^ a * (t * besselI1 t) ^ b * besselK0 t ^ c * (t * besselK1 t) ^ d
      ≤ Real.exp 1 ^ a * (t * Real.exp 1) ^ b * twLam t ^ c * 1 ^ d :=
        mul_le_mul (mul_le_mul (mul_le_mul (pow_le_pow_left₀ hX0 hX a) (pow_le_pow_left₀ hY0 hY b)
          (pow_nonneg hY0 b) (pow_nonneg he a)) (pow_le_pow_left₀ hZ0 hZ c) (pow_nonneg hZ0 c)
          (mul_nonneg (pow_nonneg he a) (pow_nonneg hte b))) (pow_le_pow_left₀ hV0 hV d)
          (pow_nonneg hV0 d)
          (mul_nonneg (mul_nonneg (pow_nonneg he a) (pow_nonneg hte b)) (pow_nonneg hL0 c))
    _ = Real.exp 1 ^ (a + b) * t ^ b * twLam t ^ c := by
        rw [mul_pow, pow_add, one_pow]
        ring

/-- `λ(t)^m ≤ C t^{-δ}` on `(0, 1]`, for every `δ > 0`. -/
theorem twLam_pow_le (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → twLam t ^ m ≤ C * t ^ (-δ) := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hε0 : 0 < δ / ((m : ℝ) + 1) := div_pos hδ hm
  have hεm : δ / ((m : ℝ) + 1) * (m : ℝ) ≤ δ := by
    have e : δ / ((m : ℝ) + 1) * ((m : ℝ) + 1) = δ := div_mul_cancel₀ δ hm.ne'
    nlinarith
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hK : 0 ≤ 1 + Real.log 2 + 1 / (δ / ((m : ℝ) + 1)) := by
    have h := (one_div_pos.mpr hε0).le
    linarith
  refine ⟨(1 + Real.log 2 + 1 / (δ / ((m : ℝ) + 1))) ^ m, pow_nonneg hK m, fun t ht ht1 => ?_⟩
  have h1 : 1 ≤ t ^ (-(δ / ((m : ℝ) + 1))) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht ht1 (by linarith)
  have h2 : -Real.log t ≤ t ^ (-(δ / ((m : ℝ) + 1))) / (δ / ((m : ℝ) + 1)) := by
    have h := Real.log_le_rpow_div (inv_nonneg.mpr ht.le) hε0
    rw [Real.log_inv, Real.inv_rpow ht.le, ← Real.rpow_neg ht.le] at h
    exact h
  have h3 : twLam t
      ≤ (1 + Real.log 2 + 1 / (δ / ((m : ℝ) + 1))) * t ^ (-(δ / ((m : ℝ) + 1))) := by
    rw [twLam_eq ht]
    have e : t ^ (-(δ / ((m : ℝ) + 1))) / (δ / ((m : ℝ) + 1))
        = 1 / (δ / ((m : ℝ) + 1)) * t ^ (-(δ / ((m : ℝ) + 1))) := by ring
    rw [e] at h2
    nlinarith [mul_nonneg (add_nonneg zero_le_one hlog2) (sub_nonneg.mpr h1)]
  have hL0 : 0 ≤ twLam t := by
    have h := one_le_twLam ht ht1
    linarith
  calc twLam t ^ m
      ≤ ((1 + Real.log 2 + 1 / (δ / ((m : ℝ) + 1))) * t ^ (-(δ / ((m : ℝ) + 1)))) ^ m :=
        pow_le_pow_left₀ hL0 h3 m
    _ = (1 + Real.log 2 + 1 / (δ / ((m : ℝ) + 1))) ^ m * t ^ (-(δ / ((m : ℝ) + 1)) * (m : ℝ)) := by
        rw [mul_pow, Real.rpow_mul_natCast ht.le]
    _ ≤ (1 + Real.log 2 + 1 / (δ / ((m : ℝ) + 1))) ^ m * t ^ (-δ) := by
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hK m)
        exact Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith)

/-! ## `K₀` to second order at `0` -/

/-- A function on `(0, 1]` whose derivative is nonnegative and which is `≥ -u` is nonnegative. -/
theorem nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ}
    (hd : ∀ u : ℝ, 0 < u → u ≤ 1 → HasDerivAt f (f' u) u)
    (hf' : ∀ u : ℝ, 0 < u → u ≤ 1 → 0 ≤ f' u)
    (hlow : ∀ u : ℝ, 0 < u → u ≤ 1 → -u ≤ f u) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) : 0 ≤ f t := by
  have hmono : MonotoneOn f (Set.Ioc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Ioc 0 1)
      (fun u hu => (hd u hu.1 hu.2).continuousAt.continuousWithinAt) ?_ ?_
    · intro u hu
      rw [interior_Ioc] at hu
      exact (hd u hu.1 hu.2.le).hasDerivWithinAt
    · intro u hu
      rw [interior_Ioc] at hu
      exact hf' u hu.1 hu.2.le
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  have hu0 : 0 < min ε t := lt_min hε ht
  have hut : min ε t ≤ t := min_le_right _ _
  have h1 := hmono ⟨hu0, hut.trans ht1⟩ ⟨ht, ht1⟩ hut
  have h2 := hlow (min ε t) hu0 (hut.trans ht1)
  have h3 : min ε t ≤ ε := min_le_left _ _
  linarith

theorem hasDerivAt_sq_mul_log (c0 c1 : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun x : ℝ => x ^ 2 * (c0 + (Real.log 2 - Real.log x) / c1))
      (2 * u * (c0 + (Real.log 2 - Real.log u) / c1) - u / c1) u := by
  have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u) u :=
    (hasDerivAt_pow 2 u).congr_deriv (by norm_num)
  have hg : HasDerivAt (fun x : ℝ => c0 + (Real.log 2 - Real.log x) / c1) ((0 - u⁻¹) / c1) u :=
    (((hasDerivAt_const u (Real.log 2)).sub (Real.hasDerivAt_log hu.ne')).div_const c1).const_add c0
  refine (h2.mul hg).congr_deriv ?_
  have e1 : u ^ 2 * u⁻¹ = u := by
    rw [pow_two, mul_assoc, mul_inv_cancel₀ hu.ne', mul_one]
  have e : u ^ 2 * ((0 - u⁻¹) / c1) = -(u / c1) := by
    rw [zero_sub, neg_div, mul_neg, ← mul_div_assoc, e1]
  rw [e]
  ring

/-- `1 - t K₁(t) ≤ t² (3/4 + log(2/t)/2)` on `(0, 1]`: the function
`u² (3/4 + log(2/u)/2) + u K₁(u)` has derivative `u (1 + log(2/u) - K₀(u)) ≥ 0` and is `≥ e^{-u}`. -/
theorem one_sub_mul_besselK1_le {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    1 - t * besselK1 t ≤ t ^ 2 * (3 / 4 + (Real.log 2 - Real.log t) / 2) := by
  have hd : ∀ u : ℝ, 0 < u → u ≤ 1 → HasDerivAt
      (fun x : ℝ => x ^ 2 * (3 / 4 + (Real.log 2 - Real.log x) / 2) + x * besselK1 x - 1)
      (u * (1 + (Real.log 2 - Real.log u) - besselK0 u)) u := by
    intro u hu _
    refine (((hasDerivAt_sq_mul_log (3 / 4) 2 hu).add
      (Tower.RV6.hasDerivAt_mul_besselK1 hu)).sub_const 1).congr_deriv ?_
    ring
  have hf' : ∀ u : ℝ, 0 < u → u ≤ 1 → 0 ≤ u * (1 + (Real.log 2 - Real.log u) - besselK0 u) := by
    intro u hu hu1
    have h := besselK0_le_twLam hu hu1
    rw [twLam_eq hu] at h
    exact mul_nonneg hu.le (by linarith)
  have hlow : ∀ u : ℝ, 0 < u → u ≤ 1 →
      -u ≤ u ^ 2 * (3 / 4 + (Real.log 2 - Real.log u) / 2) + u * besselK1 u - 1 := by
    intro u hu hu1
    have h1 := Tower.RV6.exp_neg_le_mul_besselK1 hu
    have h2 := Real.add_one_le_exp (-u)
    have h3 := log_two_sub_log_nonneg hu hu1
    have h4 : 0 ≤ u ^ 2 * (3 / 4 + (Real.log 2 - Real.log u) / 2) :=
      mul_nonneg (sq_nonneg u) (by linarith)
    linarith
  have key := nonneg_of_hasDerivAt_nonneg hd hf' hlow ht ht1
  linarith

/-- The constant of `K₀(t) = a₀ - log t + O(t² log t)`: `a₀ = log 2 + eulerW` (`eulerW` is `-γ`). -/
noncomputable def twKap : ℝ := Real.log 2 + eulerW

theorem hasDerivAt_besselK0_sub_log {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun x : ℝ => besselK0 x - (twKap - Real.log x)) (u⁻¹ - besselK1 u) u := by
  refine ((Tower.RV6.hasDerivAt_besselK0 hu).sub
    ((hasDerivAt_const u twKap).sub (Real.hasDerivAt_log hu.ne'))).congr_deriv ?_
  ring

theorem abs_besselK0_sub_log_le {u : ℝ} (hu : 0 < u) :
    |besselK0 u - (twKap - Real.log u)| ≤ u / 2 := by
  have h := Tower.RV6.abs_besselK0_add_log_le hu
  rw [Real.log_div hu.ne' (by norm_num)] at h
  have e : besselK0 u - (twKap - Real.log u) = besselK0 u + (Real.log u - Real.log 2) - eulerW := by
    unfold twKap
    ring
  rw [e]
  exact h

theorem inv_sub_besselK1_nonneg {u : ℝ} (hu : 0 < u) : 0 ≤ u⁻¹ - besselK1 u := by
  have h := Tower.RV6.mul_besselK1_le_one hu
  have e : u⁻¹ - besselK1 u = (1 - u * besselK1 u) / u := by
    field_simp
  rw [e]
  exact div_nonneg (by linarith) hu.le

/-- `K₀(t) ≥ a₀ - log t` on `(0, 1]`. -/
theorem besselK0_sub_log_nonneg {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    0 ≤ besselK0 t - (twKap - Real.log t) := by
  have hlow : ∀ u : ℝ, 0 < u → u ≤ 1 → -u ≤ besselK0 u - (twKap - Real.log u) := by
    intro u hu _
    have h := (abs_le.mp (abs_besselK0_sub_log_le hu)).1
    linarith
  have key := nonneg_of_hasDerivAt_nonneg (fun u hu _ => hasDerivAt_besselK0_sub_log hu)
    (fun u hu _ => inv_sub_besselK1_nonneg hu) hlow ht ht1
  exact key

/-- `K₀(t) - (a₀ - log t) ≤ t² (1/2 + log(2/t)/4)` on `(0, 1]`. -/
theorem besselK0_sub_log_le {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    besselK0 t - (twKap - Real.log t) ≤ t ^ 2 * (1 / 2 + (Real.log 2 - Real.log t) / 4) := by
  have hd : ∀ u : ℝ, 0 < u → u ≤ 1 → HasDerivAt
      (fun x : ℝ => x ^ 2 * (1 / 2 + (Real.log 2 - Real.log x) / 4)
        - (besselK0 x - (twKap - Real.log x)))
      (u * (3 / 4 + (Real.log 2 - Real.log u) / 2) - (u⁻¹ - besselK1 u)) u := by
    intro u hu _
    refine ((hasDerivAt_sq_mul_log (1 / 2) 4 hu).sub
      (hasDerivAt_besselK0_sub_log hu)).congr_deriv ?_
    ring
  have hf' : ∀ u : ℝ, 0 < u → u ≤ 1 →
      0 ≤ u * (3 / 4 + (Real.log 2 - Real.log u) / 2) - (u⁻¹ - besselK1 u) := by
    intro u hu hu1
    have h4 := one_sub_mul_besselK1_le hu hu1
    have e : u⁻¹ - besselK1 u = (1 - u * besselK1 u) / u := by
      field_simp
    rw [e, sub_nonneg, div_le_iff₀ hu]
    nlinarith
  have hlow : ∀ u : ℝ, 0 < u → u ≤ 1 →
      -u ≤ u ^ 2 * (1 / 2 + (Real.log 2 - Real.log u) / 4)
        - (besselK0 u - (twKap - Real.log u)) := by
    intro u hu hu1
    have h1 := (abs_le.mp (abs_besselK0_sub_log_le hu)).2
    have h3 := log_two_sub_log_nonneg hu hu1
    have h4 : 0 ≤ u ^ 2 * (1 / 2 + (Real.log 2 - Real.log u) / 4) :=
      mul_nonneg (sq_nonneg u) (by linarith)
    linarith
  have key := nonneg_of_hasDerivAt_nonneg hd hf' hlow ht ht1
  linarith

/-! ## The truncated logarithm and the difference `I₀^a K₀^n - twLg^n` -/

/-- The truncated logarithm `max (a₀ - log t) 0`: it is `a₀ - log t` for `t ≤ e^{a₀}` and `0` beyond. -/
noncomputable def twLg (t : ℝ) : ℝ := max (twKap - Real.log t) 0

theorem twLg_nonneg (t : ℝ) : 0 ≤ twLg t := le_max_right _ _

theorem twLg_le_besselK0 {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) : twLg t ≤ besselK0 t := by
  have h := besselK0_sub_log_nonneg ht ht1
  exact max_le (by linarith) (Tower.RV6.besselK0_nonneg t)

/-- `0 ≤ K₀(t) - twLg(t) ≤ t² λ(t)/2` on `(0, 1]`. -/
theorem besselK0_sub_twLg_le {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    besselK0 t - twLg t ≤ t ^ 2 * twLam t / 2 := by
  have h1 := besselK0_sub_log_le ht ht1
  have h2 : twKap - Real.log t ≤ twLg t := le_max_left _ _
  have h3 := log_two_sub_log_nonneg ht ht1
  rw [twLam_eq ht]
  nlinarith [mul_nonneg (sq_nonneg t) h3]

/-- `I₀(t) - 1 ≤ t²` on `[0, 1]`. -/
theorem besselI0_sub_one_le_sq {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) : besselI0 t - 1 ≤ t ^ 2 := by
  have h1 : besselI0 t ≤ Real.exp (t ^ 2 / 2) :=
    (Tower.RV6.besselI0_le_cosh t).trans (Real.cosh_le_exp_half_sq t)
  have hy1 : t ^ 2 / 2 ≤ 1 / 2 := by nlinarith
  have hy0 : 0 ≤ t ^ 2 / 2 := by positivity
  have h2 : Real.exp (t ^ 2 / 2) ≤ 1 + t ^ 2 := by
    rcases hy0.eq_or_lt with h0 | h0
    · rw [← h0, Real.exp_zero]
      nlinarith
    · have h := (Real.exp_bound_div_one_sub_of_interval' h0 (by linarith)).le
      refine h.trans ?_
      rw [div_le_iff₀ (by linarith)]
      nlinarith
  linarith

/-- `|x^n - y^n| ≤ n M^n |x - y|` for `|x|, |y| ≤ M`, `M ≥ 1`. -/
theorem abs_pow_sub_pow_le {x y M : ℝ} (hM : 1 ≤ M) (hx : |x| ≤ M) (hy : |y| ≤ M) (n : ℕ) :
    |x ^ n - y ^ n| ≤ (n : ℝ) * M ^ n * |x - y| := by
  have hM0 : 0 ≤ M := by linarith
  induction n with
  | zero => simp
  | succ n ih =>
    have e : x ^ (n + 1) - y ^ (n + 1) = x * (x ^ n - y ^ n) + (x - y) * y ^ n := by ring
    have h1 : |x * (x ^ n - y ^ n)| ≤ M * ((n : ℝ) * M ^ n * |x - y|) := by
      rw [abs_mul]
      exact mul_le_mul hx ih (abs_nonneg _) hM0
    have h2 : |(x - y) * y ^ n| ≤ |x - y| * M ^ n := by
      rw [abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) hy n) (abs_nonneg _)
    have h3 : M ^ n ≤ M ^ (n + 1) := pow_le_pow_right₀ hM (Nat.le_succ n)
    have h4 : |x - y| * M ^ n ≤ |x - y| * M ^ (n + 1) :=
      mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
    calc |x ^ (n + 1) - y ^ (n + 1)|
        = |x * (x ^ n - y ^ n) + (x - y) * y ^ n| := by rw [e]
      _ ≤ |x * (x ^ n - y ^ n)| + |(x - y) * y ^ n| := abs_add_le _ _
      _ ≤ M * ((n : ℝ) * M ^ n * |x - y|) + |x - y| * M ^ (n + 1) := add_le_add h1 (h2.trans h4)
      _ = ((n + 1 : ℕ) : ℝ) * M ^ (n + 1) * |x - y| := by
          push_cast
          ring

/-- On `(0, 1]`: `|I₀(t)^a K₀(t)^n - twLg(t)^n| ≤ (a e^a + n) t² λ(t)^{n+1}`. -/
theorem abs_besselIK_sub_twLg_le (a n : ℕ) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    |besselI0 t ^ a * besselK0 t ^ n - twLg t ^ n|
      ≤ ((a : ℝ) * Real.exp 1 ^ a + n) * (t ^ 2 * twLam t ^ (n + 1)) := by
  have hL1 : 1 ≤ twLam t := one_le_twLam ht ht1
  have hL0 : 0 ≤ twLam t := by linarith
  have hK0 : 0 ≤ besselK0 t := Tower.RV6.besselK0_nonneg t
  have hKL : besselK0 t ≤ twLam t := besselK0_le_twLam ht ht1
  have hP0 : 0 ≤ twLg t := twLg_nonneg t
  have hPK : twLg t ≤ besselK0 t := twLg_le_besselK0 ht ht1
  have hI1 : 1 ≤ besselI0 t := Tower.RV6.one_le_besselI0 t
  have hIe : besselI0 t ≤ Real.exp 1 :=
    (Tower.RV6.besselI0_le_exp ht).trans (Real.exp_le_exp.mpr ht1)
  have he1 : 1 ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp 1
    linarith
  have hI : |besselI0 t ^ a - 1| ≤ (a : ℝ) * Real.exp 1 ^ a * t ^ 2 := by
    have h := abs_pow_sub_pow_le (x := besselI0 t) (y := 1) he1
      (by rw [abs_of_nonneg (by linarith)]; exact hIe) (by rw [abs_one]; exact he1) a
    rw [one_pow] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [abs_of_nonneg (by linarith)]
    exact besselI0_sub_one_le_sq ht.le ht1
  have hKn : besselK0 t ^ n ≤ twLam t ^ (n + 1) :=
    (pow_le_pow_left₀ hK0 hKL n).trans (pow_le_pow_right₀ hL1 (Nat.le_succ n))
  have hKP : |besselK0 t ^ n - twLg t ^ n| ≤ (n : ℝ) * (t ^ 2 * twLam t ^ (n + 1)) := by
    have h := abs_pow_sub_pow_le (x := besselK0 t) (y := twLg t) hL1
      (by rw [abs_of_nonneg hK0]; exact hKL) (by rw [abs_of_nonneg hP0]; exact hPK.trans hKL) n
    have h5 : |besselK0 t - twLg t| ≤ t ^ 2 * twLam t := by
      rw [abs_of_nonneg (by linarith)]
      have h6 := besselK0_sub_twLg_le ht ht1
      have h7 : 0 ≤ t ^ 2 * twLam t := mul_nonneg (sq_nonneg t) hL0
      linarith
    calc |besselK0 t ^ n - twLg t ^ n| ≤ (n : ℝ) * twLam t ^ n * |besselK0 t - twLg t| := h
      _ ≤ (n : ℝ) * twLam t ^ n * (t ^ 2 * twLam t) :=
          mul_le_mul_of_nonneg_left h5 (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hL0 n))
      _ = (n : ℝ) * (t ^ 2 * twLam t ^ (n + 1)) := by ring
  have e : besselI0 t ^ a * besselK0 t ^ n - twLg t ^ n
      = (besselI0 t ^ a - 1) * besselK0 t ^ n + (besselK0 t ^ n - twLg t ^ n) := by ring
  have h8 : |(besselI0 t ^ a - 1) * besselK0 t ^ n|
      ≤ (a : ℝ) * Real.exp 1 ^ a * t ^ 2 * twLam t ^ (n + 1) := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hK0 n)]
    exact mul_le_mul hI hKn (pow_nonneg hK0 n) (by positivity)
  calc |besselI0 t ^ a * besselK0 t ^ n - twLg t ^ n|
      = |(besselI0 t ^ a - 1) * besselK0 t ^ n + (besselK0 t ^ n - twLg t ^ n)| := by rw [e]
    _ ≤ |(besselI0 t ^ a - 1) * besselK0 t ^ n| + |besselK0 t ^ n - twLg t ^ n| := abs_add_le _ _
    _ ≤ (a : ℝ) * Real.exp 1 ^ a * t ^ 2 * twLam t ^ (n + 1)
          + (n : ℝ) * (t ^ 2 * twLam t ^ (n + 1)) := add_le_add h8 hKP
    _ = ((a : ℝ) * Real.exp 1 ^ a + n) * (t ^ 2 * twLam t ^ (n + 1)) := by ring

end Tower.C6
