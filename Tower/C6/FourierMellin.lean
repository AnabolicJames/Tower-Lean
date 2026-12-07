import Mathlib
import Tower.C6.WordSplit

/-!
# The Gram rung, step 14 (part 2): Mellin transforms of the single `q`-series

The single-letter terms of `ρ̃` are Mellin transforms of the series `qc a b`, `qs a b`.  Termwise (`integral_pow_mul_exp_neg`:
`∫₀^∞ Z^n e^{-cZ} dZ = n!/c^{n+1}`) and by `integral_tsum_of_summable_integral_norm`, for a bounded coefficient `T`,

`∫₀^∞ Z^n Σ_{m,ν ≥ 1} m^a ν^b T(m) e^{-2πmνZ} dZ = n!/(2π)^{n+1} · zr(n+1-b) · Σ_m T(m)/m^{n+1-a}`   (**`mellin_gen`**,
`a + 2 ≤ n + 1`, `b + 2 ≤ n + 1`), with `zr s = Σ m^{-s}`.  Instances: `mellin_qc`, `mellin_qs` (the Fourier series `fC`, `fS`), and the
Fay columns **`Ifay3_eq`**, **`Ifay5_eq`** (`I_j = (j+1)!/(2π)^{j+2} ζ(j+1) · 2 (S₂(3t) + S₂(2t))`).
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

/-- `zr s = Σ_{m ≥ 1} m^{-s}`. -/
noncomputable def zr (s : ℕ) : ℝ := ∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ s

/-- `fS s x = Σ_{m ≥ 1} sin(2πmx)/m^s`. -/
noncomputable def fS (s : ℕ) (x : ℝ) : ℝ := ∑' m : ℕ, Real.sin (2 * π * ((m : ℝ) + 1) * x) / ((m : ℝ) + 1) ^ s

/-- `fC s x = Σ_{m ≥ 1} cos(2πmx)/m^s`. -/
noncomputable def fC (s : ℕ) (x : ℝ) : ℝ := ∑' m : ℕ, Real.cos (2 * π * ((m : ℝ) + 1) * x) / ((m : ℝ) + 1) ^ s

theorem summable_one_div_succ_pow {s : ℕ} (hs : 2 ≤ s) : Summable (fun m : ℕ => 1 / ((m : ℝ) + 1) ^ s) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by omega : 1 < s))
  refine h.congr (fun m => ?_)
  simp only [Nat.cast_add, Nat.cast_one]

theorem summable_bdd_div_succ_pow {s : ℕ} (hs : 2 ≤ s) {T : ℕ → ℝ} {C : ℝ} (hT : ∀ m, |T m| ≤ C) :
    Summable (fun m : ℕ => T m / ((m : ℝ) + 1) ^ s) := by
  refine Summable.of_norm_bounded ((summable_one_div_succ_pow hs).mul_left C) (fun m => ?_)
  have hp : 0 < ((m : ℝ) + 1) ^ s := by positivity
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hp, div_eq_mul_one_div (|T m|)]
  exact mul_le_mul_of_nonneg_right (hT m) (by positivity)

theorem integrableOn_pow_mul_exp_neg {c : ℝ} (hc : 0 < c) (n : ℕ) :
    IntegrableOn (fun Z : ℝ => Z ^ n * Real.exp (-(c * Z))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (n : ℝ)) (p := 1) (b := c)
    (by have := Nat.cast_nonneg (α := ℝ) n; linarith) one_pos hc
  refine h.congr_fun (fun Z _ => ?_) measurableSet_Ioi
  simp only [Real.rpow_natCast, Real.rpow_one, neg_mul]

/-- `∫₀^∞ Z^n e^{-cZ} dZ = n!/c^{n+1}`. -/
theorem integral_pow_mul_exp_neg {c : ℝ} (hc : 0 < c) (n : ℕ) :
    ∫ Z in Ioi (0 : ℝ), Z ^ n * Real.exp (-(c * Z)) = (n.factorial : ℝ) / c ^ (n + 1) := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi (a := (n : ℝ) + 1) (r := c) (by positivity) hc
  have e1 : ∫ Z in Ioi (0 : ℝ), Z ^ n * Real.exp (-(c * Z))
      = ∫ Z in Ioi (0 : ℝ), Z ^ ((n : ℝ) + 1 - 1) * Real.exp (-(c * Z)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun Z _ => ?_)
    simp only [add_sub_cancel_right, Real.rpow_natCast]
  have e2 : (1 / c) ^ ((n : ℝ) + 1) = 1 / c ^ (n + 1) := by
    rw [← Nat.cast_succ, Real.rpow_natCast, one_div_pow]
  rw [e1, h, e2, Real.Gamma_nat_eq_factorial]
  ring

theorem term_alg (a b n : ℕ) (ha : a ≤ n + 1) (hb : b ≤ n + 1) {u v w T N : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hw : 0 < w) :
    u ^ a * v ^ b * T * (N / (w * u * v) ^ (n + 1))
      = N / w ^ (n + 1) * (T / u ^ (n + 1 - a)) * (1 / v ^ (n + 1 - b)) := by
  have hu' : u ^ (n + 1) = u ^ a * u ^ (n + 1 - a) := by rw [← pow_add, Nat.add_sub_cancel' ha]
  have hv' : v ^ (n + 1) = v ^ b * v ^ (n + 1 - b) := by rw [← pow_add, Nat.add_sub_cancel' hb]
  have h1 := hu.ne'
  have h2 := hv.ne'
  have h3 := hw.ne'
  rw [mul_pow, mul_pow, hu', hv']
  field_simp

/-- **Termwise Mellin transform** of a double series with a bounded coefficient. -/
theorem mellin_gen (a b n : ℕ) (ha : a + 2 ≤ n + 1) (hb : b + 2 ≤ n + 1) {T : ℕ → ℝ} {C : ℝ}
    (hT : ∀ m, |T m| ≤ C) :
    ∫ Z in Ioi (0 : ℝ), Z ^ n * ∑' p : ℕ × ℕ, ((p.1 : ℝ) + 1) ^ a * ((p.2 : ℝ) + 1) ^ b * T p.1 * ew Z p
      = (n.factorial : ℝ) / (2 * π) ^ (n + 1) * zr (n + 1 - b) * ∑' m : ℕ, T m / ((m : ℝ) + 1) ^ (n + 1 - a) := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hT 0)
  have hpi : 0 < 2 * π := by positivity
  -- the terms
  have hcp : ∀ p : ℕ × ℕ, 0 < 2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) := fun p => by positivity
  have hew : ∀ (p : ℕ × ℕ) (Z : ℝ),
      ew Z p = Real.exp (-((2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) * Z)) := fun p Z => rfl
  have hint : ∀ p : ℕ × ℕ, Integrable
      (fun Z => Z ^ n * (((p.1 : ℝ) + 1) ^ a * ((p.2 : ℝ) + 1) ^ b * T p.1 * ew Z p)) (volume.restrict (Ioi 0)) := by
    intro p
    have h := Integrable.const_mul (integrableOn_pow_mul_exp_neg (hcp p) n)
      (((p.1 : ℝ) + 1) ^ a * ((p.2 : ℝ) + 1) ^ b * T p.1)
    refine h.congr (Eventually.of_forall (fun Z => ?_))
    show ((p.1 : ℝ) + 1) ^ a * ((p.2 : ℝ) + 1) ^ b * T p.1
        * (Z ^ n * Real.exp (-((2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) * Z)))
      = Z ^ n * (((p.1 : ℝ) + 1) ^ a * ((p.2 : ℝ) + 1) ^ b * T p.1 * ew Z p)
    rw [hew]
    ring
  have hval : ∀ p : ℕ × ℕ,
      ∫ Z in Ioi (0 : ℝ), Z ^ n * (((p.1 : ℝ) + 1) ^ a * ((p.2 : ℝ) + 1) ^ b * T p.1 * ew Z p)
        = ((p.1 : ℝ) + 1) ^ a * ((p.2 : ℝ) + 1) ^ b * T p.1
          * ((n.factorial : ℝ) / (2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) ^ (n + 1)) := by
    intro p
    have e : ∀ Z : ℝ, Z ^ n * (((p.1 : ℝ) + 1) ^ a * ((p.2 : ℝ) + 1) ^ b * T p.1 * ew Z p)
        = ((p.1 : ℝ) + 1) ^ a * ((p.2 : ℝ) + 1) ^ b * T p.1
          * (Z ^ n * Real.exp (-((2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) * Z))) := by
      intro Z
      rw [hew]
      ring
    simp_rw [e]
    rw [integral_const_mul, integral_pow_mul_exp_neg (hcp p) n]
  have hnorm : ∀ p : ℕ × ℕ,
      ∫ Z in Ioi (0 : ℝ), ‖Z ^ n * (((p.1 : ℝ) + 1) ^ a * ((p.2 : ℝ) + 1) ^ b * T p.1 * ew Z p)‖
        = ((p.1 : ℝ) + 1) ^ a * ((p.2 : ℝ) + 1) ^ b * |T p.1|
          * ((n.factorial : ℝ) / (2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) ^ (n + 1)) := by
    intro p
    have e : ∀ Z ∈ Ioi (0 : ℝ), ‖Z ^ n * (((p.1 : ℝ) + 1) ^ a * ((p.2 : ℝ) + 1) ^ b * T p.1 * ew Z p)‖
        = ((p.1 : ℝ) + 1) ^ a * ((p.2 : ℝ) + 1) ^ b * |T p.1|
          * (Z ^ n * Real.exp (-((2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) * Z))) := by
      intro Z hZ
      have hZ0 : (0 : ℝ) ≤ Z := le_of_lt hZ
      rw [Real.norm_eq_abs, hew, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hZ0 n),
        abs_of_pos (by positivity : (0 : ℝ) < ((p.1 : ℝ) + 1) ^ a),
        abs_of_pos (by positivity : (0 : ℝ) < ((p.2 : ℝ) + 1) ^ b), abs_of_pos (Real.exp_pos _)]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul, integral_pow_mul_exp_neg (hcp p) n]
  -- summability of the integral norms
  have hS1 := summable_one_div_succ_pow (s := n + 1 - a) (by omega)
  have hS2 := summable_one_div_succ_pow (s := n + 1 - b) (by omega)
  have hprod : Summable (fun p : ℕ × ℕ => (1 / ((p.1 : ℝ) + 1) ^ (n + 1 - a)) * (1 / ((p.2 : ℝ) + 1) ^ (n + 1 - b))) := by
    have h := summable_mul_of_summable_norm (f := fun m : ℕ => 1 / ((m : ℝ) + 1) ^ (n + 1 - a))
      (g := fun m : ℕ => 1 / ((m : ℝ) + 1) ^ (n + 1 - b)) (summable_norm_iff.mpr hS1) (summable_norm_iff.mpr hS2)
    exact h
  have hsum : Summable (fun p : ℕ × ℕ =>
      ∫ Z in Ioi (0 : ℝ), ‖Z ^ n * (((p.1 : ℝ) + 1) ^ a * ((p.2 : ℝ) + 1) ^ b * T p.1 * ew Z p)‖) := by
    refine Summable.of_nonneg_of_le (fun p => integral_nonneg (fun Z => norm_nonneg _)) (fun p => ?_)
      (hprod.mul_left ((n.factorial : ℝ) / (2 * π) ^ (n + 1) * C))
    rw [hnorm p, term_alg a b n (u := (p.1 : ℝ) + 1) (v := (p.2 : ℝ) + 1) (by omega) (by omega) (by positivity)
      (by positivity) hpi]
    have hT' := hT p.1
    have h1 : (0 : ℝ) ≤ (n.factorial : ℝ) / (2 * π) ^ (n + 1) := by positivity
    have h2 : (0 : ℝ) ≤ 1 / ((p.2 : ℝ) + 1) ^ (n + 1 - b) := by positivity
    have h3 : |T p.1| / ((p.1 : ℝ) + 1) ^ (n + 1 - a) ≤ C * (1 / ((p.1 : ℝ) + 1) ^ (n + 1 - a)) := by
      rw [div_eq_mul_one_div (|T p.1|)]
      exact mul_le_mul_of_nonneg_right hT' (by positivity)
    calc (n.factorial : ℝ) / (2 * π) ^ (n + 1) * (|T p.1| / ((p.1 : ℝ) + 1) ^ (n + 1 - a))
          * (1 / ((p.2 : ℝ) + 1) ^ (n + 1 - b))
        ≤ (n.factorial : ℝ) / (2 * π) ^ (n + 1) * (C * (1 / ((p.1 : ℝ) + 1) ^ (n + 1 - a)))
          * (1 / ((p.2 : ℝ) + 1) ^ (n + 1 - b)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 h1) h2
      _ = (n.factorial : ℝ) / (2 * π) ^ (n + 1) * C
          * ((1 / ((p.1 : ℝ) + 1) ^ (n + 1 - a)) * (1 / ((p.2 : ℝ) + 1) ^ (n + 1 - b))) := by ring
  have hswap := integral_tsum_of_summable_integral_norm hint hsum
  -- the left side as the integral of the tsum of the terms
  have hL : ∫ Z in Ioi (0 : ℝ), Z ^ n * ∑' p : ℕ × ℕ, ((p.1 : ℝ) + 1) ^ a * ((p.2 : ℝ) + 1) ^ b * T p.1 * ew Z p
      = ∫ Z in Ioi (0 : ℝ), ∑' p : ℕ × ℕ, Z ^ n * (((p.1 : ℝ) + 1) ^ a * ((p.2 : ℝ) + 1) ^ b * T p.1 * ew Z p) :=
    setIntegral_congr_fun measurableSet_Ioi (fun Z _ => tsum_mul_left.symm)
  rw [hL, ← hswap, tsum_congr hval]
  -- the double sum of the closed-form terms
  have e3 : ∀ p : ℕ × ℕ, ((p.1 : ℝ) + 1) ^ a * ((p.2 : ℝ) + 1) ^ b * T p.1
      * ((n.factorial : ℝ) / (2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) ^ (n + 1))
        = (n.factorial : ℝ) / (2 * π) ^ (n + 1)
          * ((T p.1 / ((p.1 : ℝ) + 1) ^ (n + 1 - a)) * (1 / ((p.2 : ℝ) + 1) ^ (n + 1 - b))) := by
    intro p
    rw [term_alg a b n (u := (p.1 : ℝ) + 1) (v := (p.2 : ℝ) + 1) (by omega) (by omega) (by positivity) (by positivity) hpi]
    ring
  rw [tsum_congr e3, tsum_mul_left]
  have hA := summable_bdd_div_succ_pow (s := n + 1 - a) (by omega) hT
  have hmul := tsum_mul_tsum_of_summable_norm (summable_norm_iff.mpr hA) (summable_norm_iff.mpr hS2)
  rw [← hmul]
  unfold zr
  ring

/-- `∫ Z^n qc a b x = n!/(2π)^{n+1} zr(n+1-b) fC(n+1-a) x`. -/
theorem mellin_qc (a b n : ℕ) (ha : a + 2 ≤ n + 1) (hb : b + 2 ≤ n + 1) (x : ℝ) :
    ∫ Z in Ioi (0 : ℝ), Z ^ n * qc a b x Z
      = (n.factorial : ℝ) / (2 * π) ^ (n + 1) * zr (n + 1 - b) * fC (n + 1 - a) x := by
  have h := mellin_gen a b n ha hb (T := fun m => Real.cos (2 * π * ((m : ℝ) + 1) * x)) (C := 1)
    (fun m => Real.abs_cos_le_one _)
  exact h

/-- `∫ Z^n qs a b x = n!/(2π)^{n+1} zr(n+1-b) fS(n+1-a) x`. -/
theorem mellin_qs (a b n : ℕ) (ha : a + 2 ≤ n + 1) (hb : b + 2 ≤ n + 1) (x : ℝ) :
    ∫ Z in Ioi (0 : ℝ), Z ^ n * qs a b x Z
      = (n.factorial : ℝ) / (2 * π) ^ (n + 1) * zr (n + 1 - b) * fS (n + 1 - a) x := by
  have h := mellin_gen a b n ha hb (T := fun m => Real.sin (2 * π * ((m : ℝ) + 1) * x)) (C := 1)
    (fun m => Real.abs_sin_le_one _)
  exact h

/-- The Mellin transform of `2 (qs j 1 x₁ + qs j 1 x₂)`. -/
theorem mellin_qs_pair (j n : ℕ) (hj : j + 2 ≤ n + 1) (hn : 3 ≤ n + 1) (x1 x2 : ℝ) :
    ∫ Z in Ioi (0 : ℝ), Z ^ n * (2 * (qs j 1 x1 Z + qs j 1 x2 Z))
      = (n.factorial : ℝ) / (2 * π) ^ (n + 1) * zr n * (2 * fS (n + 1 - j) x1 + 2 * fS (n + 1 - j) x2) := by
  have hT : ∀ m : ℕ, |2 * Real.sin (2 * π * ((m : ℝ) + 1) * x1) + 2 * Real.sin (2 * π * ((m : ℝ) + 1) * x2)| ≤ 4 := by
    intro m
    have h1 := Real.abs_sin_le_one (2 * π * ((m : ℝ) + 1) * x1)
    have h2 := Real.abs_sin_le_one (2 * π * ((m : ℝ) + 1) * x2)
    calc |2 * Real.sin (2 * π * ((m : ℝ) + 1) * x1) + 2 * Real.sin (2 * π * ((m : ℝ) + 1) * x2)|
        ≤ |2 * Real.sin (2 * π * ((m : ℝ) + 1) * x1)| + |2 * Real.sin (2 * π * ((m : ℝ) + 1) * x2)| := abs_add_le _ _
      _ = 2 * |Real.sin (2 * π * ((m : ℝ) + 1) * x1)| + 2 * |Real.sin (2 * π * ((m : ℝ) + 1) * x2)| := by
          rw [abs_mul, abs_mul, abs_two]
      _ ≤ 4 := by linarith
  have h := mellin_gen j 1 n hj (by omega) hT
  have hL : ∫ Z in Ioi (0 : ℝ), Z ^ n * (2 * (qs j 1 x1 Z + qs j 1 x2 Z))
      = ∫ Z in Ioi (0 : ℝ), Z ^ n * ∑' p : ℕ × ℕ, ((p.1 : ℝ) + 1) ^ j * ((p.2 : ℝ) + 1) ^ 1
          * (2 * Real.sin (2 * π * ((p.1 : ℝ) + 1) * x1) + 2 * Real.sin (2 * π * ((p.1 : ℝ) + 1) * x2)) * ew Z p := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun Z hZ => ?_)
    have hs1 := summable_qs_term j 1 hZ x1
    have hs2 := summable_qs_term j 1 hZ x2
    have e : ∀ p : ℕ × ℕ, ((p.1 : ℝ) + 1) ^ j * ((p.2 : ℝ) + 1) ^ 1
        * (2 * Real.sin (2 * π * ((p.1 : ℝ) + 1) * x1) + 2 * Real.sin (2 * π * ((p.1 : ℝ) + 1) * x2)) * ew Z p
        = 2 * (((p.1 : ℝ) + 1) ^ j * ((p.2 : ℝ) + 1) ^ 1 * Real.sin (2 * π * ((p.1 : ℝ) + 1) * x1) * ew Z p)
          + 2 * (((p.1 : ℝ) + 1) ^ j * ((p.2 : ℝ) + 1) ^ 1 * Real.sin (2 * π * ((p.1 : ℝ) + 1) * x2) * ew Z p) := by
      intro p
      ring
    rw [tsum_congr e, Summable.tsum_add (hs1.mul_left 2) (hs2.mul_left 2), tsum_mul_left, tsum_mul_left]
    unfold qs
    ring
  have hS1 := summable_bdd_div_succ_pow (s := n + 1 - j) (by omega)
    (T := fun m : ℕ => Real.sin (2 * π * ((m : ℝ) + 1) * x1)) (C := 1) (fun m => Real.abs_sin_le_one _)
  have hS2 := summable_bdd_div_succ_pow (s := n + 1 - j) (by omega)
    (T := fun m : ℕ => Real.sin (2 * π * ((m : ℝ) + 1) * x2)) (C := 1) (fun m => Real.abs_sin_le_one _)
  have hR : ∑' m : ℕ, (2 * Real.sin (2 * π * ((m : ℝ) + 1) * x1) + 2 * Real.sin (2 * π * ((m : ℝ) + 1) * x2))
        / ((m : ℝ) + 1) ^ (n + 1 - j)
      = 2 * fS (n + 1 - j) x1 + 2 * fS (n + 1 - j) x2 := by
    have e : ∀ m : ℕ, (2 * Real.sin (2 * π * ((m : ℝ) + 1) * x1) + 2 * Real.sin (2 * π * ((m : ℝ) + 1) * x2))
        / ((m : ℝ) + 1) ^ (n + 1 - j)
        = 2 * (Real.sin (2 * π * ((m : ℝ) + 1) * x1) / ((m : ℝ) + 1) ^ (n + 1 - j))
          + 2 * (Real.sin (2 * π * ((m : ℝ) + 1) * x2) / ((m : ℝ) + 1) ^ (n + 1 - j)) := by
      intro m
      ring
    rw [tsum_congr e, Summable.tsum_add (hS1.mul_left 2) (hS2.mul_left 2), tsum_mul_left, tsum_mul_left]
    rfl
  rw [hL, h, hR, show n + 1 - 1 = n by omega]

/-- **The Fay column `I₃` in closed form.** -/
theorem Ifay3_eq (t : ℝ) :
    Ifay3 t = ((4 : ℕ).factorial : ℝ) / (2 * π) ^ (4 + 1) * zr 4 * (2 * fS 2 (3 * t) + 2 * fS 2 (2 * t)) :=
  mellin_qs_pair 3 4 (by norm_num) (by norm_num) (3 * t) (2 * t)

/-- **The Fay column `I₅` in closed form.** -/
theorem Ifay5_eq (t : ℝ) :
    Ifay5 t = ((6 : ℕ).factorial : ℝ) / (2 * π) ^ (6 + 1) * zr 6 * (2 * fS 2 (3 * t) + 2 * fS 2 (2 * t)) :=
  mellin_qs_pair 5 6 (by norm_num) (by norm_num) (3 * t) (2 * t)

end Tower.C6
