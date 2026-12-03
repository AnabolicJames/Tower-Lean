import Mathlib
import Tower.C6.CurveSigma

/-!
# The Gram rung, step 7 (part 6): the letters as curves differentiable in size

`x ↦ lE k x` (even `k ≥ 2`) and `x ↦ lO k x` (odd `k ≥ 3`) are curves of letters differentiable in size at every
`x ∈ (0, 1)` (`ldx_lE_x`, `ldx_lO_x`), with derivative letters `-2 dS (k-1) x` and `-2 dC (k-1) x`; by a linear change of
parameter (`LD.comp_mul`) so are `s ↦ lE k (c s)` and `s ↦ lO k (c s)` at `t` with `0 < c t < 1` (`ldx_lE`, `ldx_lO`).

At `∞` the Taylor remainder is bounded termwise (`lc_taylor`, `ls_taylor`); at `0` the σ-map and its `x`-derivative turn it
into the Taylor remainders of the Bernoulli coefficient (`bernoulli_taylor`) and of the towers (`tw_taylor_soft`), see
`rem_even_eq`, `rem_odd_eq`.  This file is written by `tools/gen_curve_letter.py`.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

/-! ### Sizes from bounds with different powers -/

/-- `ppb_of_bounds` with a remainder power `m` different from the power `k` of the leading term. -/
theorem ppb_of_bounds2 {f : ℝ → ℝ} {a b c d β : ℝ} {k m : ℕ} (hc : ContinuousOn f (Ioi 0)) (hc0 : 0 ≤ c)
    (hd0 : 0 ≤ d) (hβ : 0 < β) (hβπ : β ≤ π)
    (h0 : ∀ y, 0 < y → y ≤ 1 → |f y - a * y⁻¹ ^ k| ≤ c * (y⁻¹ ^ m * Real.exp (-(β * y⁻¹))))
    (hinf : ∀ y, 1 ≤ y → |f y - b| ≤ d * Real.exp (-(π * y))) :
    PPB f (Polynomial.C a * Polynomial.X ^ k) (Polynomial.C b)
      (c * ((2 / β) ^ m * m.factorial) + d + |a| + |b|) (β / 2) k := by
  have hq : 0 ≤ c * ((2 / β) ^ m * m.factorial) :=
    mul_nonneg hc0 (mul_nonneg (pow_nonneg (div_pos two_pos hβ).le m) (Nat.cast_nonneg _))
  have ha := abs_nonneg a
  have hb := abs_nonneg b
  refine ⟨hc, by linarith, half_pos hβ, fun y hy hy1 => ?_, fun y hy => ?_,
    Polynomial.natDegree_C_mul_X_pow_le a k, ?_, fun j => ?_, fun j => ?_⟩
  · have hu : 0 ≤ y⁻¹ := (inv_pos.mpr hy).le
    have hp := pow_mul_exp_neg_le m hβ hu
    have e : Real.exp (-(β / 2 * y⁻¹)) = Real.exp (-(β / 2 / y)) := by rw [div_eq_mul_inv (β / 2) y]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have h1 := h0 y hy hy1
    have h2 : c * (y⁻¹ ^ m * Real.exp (-(β * y⁻¹)))
        ≤ c * ((2 / β) ^ m * m.factorial * Real.exp (-(β / 2 * y⁻¹))) :=
      mul_le_mul_of_nonneg_left hp hc0
    rw [e] at h2
    have hE := (Real.exp_pos (-(β / 2 / y))).le
    have h3 : c * ((2 / β) ^ m * m.factorial * Real.exp (-(β / 2 / y)))
        = c * ((2 / β) ^ m * m.factorial) * Real.exp (-(β / 2 / y)) := by ring
    have h4 : (c * ((2 / β) ^ m * m.factorial) + d + |a| + |b|) * Real.exp (-(β / 2 / y))
        = c * ((2 / β) ^ m * m.factorial) * Real.exp (-(β / 2 / y)) + d * Real.exp (-(β / 2 / y))
          + |a| * Real.exp (-(β / 2 / y)) + |b| * Real.exp (-(β / 2 / y)) := by ring
    have h5 : 0 ≤ d * Real.exp (-(β / 2 / y)) := mul_nonneg hd0 hE
    have h6 : 0 ≤ |a| * Real.exp (-(β / 2 / y)) := mul_nonneg ha hE
    have h7 : 0 ≤ |b| * Real.exp (-(β / 2 / y)) := mul_nonneg hb hE
    linarith
  · have hy0 : 0 ≤ y := by linarith
    rw [Polynomial.eval_C]
    have h1 := hinf y hy
    have e1 : Real.exp (-(π * y)) ≤ Real.exp (-(β / 2 * y)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) hy0))
    have hE := (Real.exp_pos (-(β / 2 * y))).le
    have h2 : d * Real.exp (-(π * y)) ≤ d * Real.exp (-(β / 2 * y)) := mul_le_mul_of_nonneg_left e1 hd0
    have h3 : (c * ((2 / β) ^ m * m.factorial) + d + |a| + |b|) * Real.exp (-(β / 2 * y))
        = c * ((2 / β) ^ m * m.factorial) * Real.exp (-(β / 2 * y)) + d * Real.exp (-(β / 2 * y))
          + |a| * Real.exp (-(β / 2 * y)) + |b| * Real.exp (-(β / 2 * y)) := by ring
    have h4 : 0 ≤ c * ((2 / β) ^ m * m.factorial) * Real.exp (-(β / 2 * y)) := mul_nonneg hq hE
    have h6 : 0 ≤ |a| * Real.exp (-(β / 2 * y)) := mul_nonneg ha hE
    have h7 : 0 ≤ |b| * Real.exp (-(β / 2 * y)) := mul_nonneg hb hE
    linarith
  · rw [Polynomial.natDegree_C]
    exact Nat.zero_le k
  · rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs
    · linarith
    · rw [abs_zero]
      linarith
  · rw [Polynomial.coeff_C]
    split_ifs
    · linarith
    · rw [abs_zero]
      linarith

/-- The letter form of `ppb_of_bounds2` (`k ≥ 2`). -/
theorem lb_of_bounds2 {f : ℝ → ℝ} {a b c d β : ℝ} {k m : ℕ} (hk : 2 ≤ k) (hc : ContinuousOn f (Ioi 0))
    (hc0 : 0 ≤ c) (hd0 : 0 ≤ d) (hβ : 0 < β) (hβπ : β ≤ π)
    (h0 : ∀ y, 0 < y → y ≤ 1 → |f y - a * y⁻¹ ^ k| ≤ c * (y⁻¹ ^ m * Real.exp (-(β * y⁻¹))))
    (hinf : ∀ y, 1 ≤ y → |f y - b| ≤ d * Real.exp (-(π * y))) :
    LB f (c * ((2 / β) ^ m * m.factorial) + d + |a| + |b|) (β / 2) k := by
  refine ⟨_, _, ppb_of_bounds2 hc hc0 hd0 hβ hβπ h0 hinf, ?_, ?_⟩
  · rw [Polynomial.coeff_C_mul_X_pow]
    exact if_neg (by omega)
  · rw [Polynomial.coeff_C_mul_X_pow]
    exact if_neg (by omega)

/-! ### The towers for `Y ≥ 1` -/

theorem twx_soft_le (b : ℕ) {x0 x Y : ℝ} (hx0 : 0 < x0) (hx : x ∈ Icc x0 1) (hY : 1 ≤ Y) :
    |twrx 0 b x Y| ≤ ((b : ℝ) + 2 * π) * twU 1 b x0 (1 / 2) * (Y * Real.exp (-(π * x0 * Y))) := by
  have hY0 : 0 < Y := by linarith
  have h : |twrx 0 b x Y| ≤ ((b : ℝ) + 2 * π * Y) * twU 1 b x0 Y := abs_twx_le 0 b hx0 hx hY0
  have hU := twU_le 1 b hx0 hY
  have hU0 := twU_nonneg 1 b x0 Y
  have hb : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  have hπ := Real.pi_pos
  have h1 : (b : ℝ) + 2 * π * Y ≤ ((b : ℝ) + 2 * π) * Y := by
    nlinarith [mul_nonneg hb (sub_nonneg.mpr hY)]
  have h2 : 0 ≤ ((b : ℝ) + 2 * π) * Y := mul_nonneg (by linarith) hY0.le
  calc |twrx 0 b x Y| ≤ ((b : ℝ) + 2 * π * Y) * twU 1 b x0 Y := h
    _ ≤ ((b : ℝ) + 2 * π) * Y * (twU 1 b x0 (1 / 2) * Real.exp (-(π * x0 * Y))) := mul_le_mul h1 hU hU0 h2
    _ = ((b : ℝ) + 2 * π) * twU 1 b x0 (1 / 2) * (Y * Real.exp (-(π * x0 * Y))) := by ring

theorem tw_taylor_soft (b : ℕ) {x0 x1 x2 Y : ℝ} (hx0 : 0 < x0) (h1 : x1 ∈ Icc x0 1) (h2 : x2 ∈ Icc x0 1)
    (hY : 1 ≤ Y) :
    |twr 0 b x2 Y - twr 0 b x1 Y - (x2 - x1) * twrx 0 b x1 Y|
      ≤ ((b : ℝ) + 2 * π) ^ 2 * twU 2 b x0 (1 / 2) * (x2 - x1) ^ 2 * (Y ^ 2 * Real.exp (-(π * x0 * Y))) := by
  have hY0 : 0 < Y := by linarith
  have h : |twr 0 b x2 Y - twr 0 b x1 Y - (x2 - x1) * twrx 0 b x1 Y|
      ≤ ((b : ℝ) + 2 * π * Y) ^ 2 * twU 2 b x0 Y * (x2 - x1) ^ 2 := tw_taylor 0 b hx0 h1 h2 hY0
  have hU := twU_le 2 b hx0 hY
  have hU0 := twU_nonneg 2 b x0 Y
  have hb : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  have hπ := Real.pi_pos
  have h3 : (b : ℝ) + 2 * π * Y ≤ ((b : ℝ) + 2 * π) * Y := by
    nlinarith [mul_nonneg hb (sub_nonneg.mpr hY)]
  have h30 : 0 ≤ (b : ℝ) + 2 * π * Y := add_nonneg hb (mul_nonneg (by linarith) hY0.le)
  have h4 : ((b : ℝ) + 2 * π * Y) ^ 2 ≤ (((b : ℝ) + 2 * π) * Y) ^ 2 := pow_le_pow_left₀ h30 h3 2
  have h40 : 0 ≤ (((b : ℝ) + 2 * π) * Y) ^ 2 := sq_nonneg _
  have h5 : ((b : ℝ) + 2 * π * Y) ^ 2 * twU 2 b x0 Y
      ≤ (((b : ℝ) + 2 * π) * Y) ^ 2 * (twU 2 b x0 (1 / 2) * Real.exp (-(π * x0 * Y))) :=
    mul_le_mul h4 hU hU0 h40
  have hs : 0 ≤ (x2 - x1) ^ 2 := sq_nonneg _
  calc |twr 0 b x2 Y - twr 0 b x1 Y - (x2 - x1) * twrx 0 b x1 Y|
      ≤ ((b : ℝ) + 2 * π * Y) ^ 2 * twU 2 b x0 Y * (x2 - x1) ^ 2 := h
    _ ≤ (((b : ℝ) + 2 * π) * Y) ^ 2 * (twU 2 b x0 (1 / 2) * Real.exp (-(π * x0 * Y))) * (x2 - x1) ^ 2 :=
        mul_le_mul_of_nonneg_right h5 hs
    _ = ((b : ℝ) + 2 * π) ^ 2 * twU 2 b x0 (1 / 2) * (x2 - x1) ^ 2 * (Y ^ 2 * Real.exp (-(π * x0 * Y))) := by
        ring

/-! ### The Bernoulli coefficient -/

theorem continuous_bernoulliFun (j : ℕ) : Continuous (bernoulliFun j) :=
  continuous_iff_continuousAt.mpr (fun x => (hasDerivAt_bernoulliFun j x).continuousAt)

theorem bernoulli_taylor {k : ℕ} (hk : 1 ≤ k) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x1 ∈ Icc (0 : ℝ) 1, ∀ x2 ∈ Icc (0 : ℝ) 1,
      |bernoulliFun k x2 / k - bernoulliFun k x1 / k - (x2 - x1) * bernoulliFun (k - 1) x1|
        ≤ M * (x2 - x1) ^ 2 := by
  have hcont : ContinuousOn (fun x => ((k - 1 : ℕ) : ℝ) * bernoulliFun (k - 1 - 1) x) (Icc (0 : ℝ) 1) :=
    (continuous_const.mul (continuous_bernoulliFun (k - 1 - 1))).continuousOn
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (left_mem_Icc.mpr zero_le_one))
  refine ⟨C, hC0, fun x1 h1 x2 h2 => ?_⟩
  exact taylor2 (f := fun x => bernoulliFun k x / (k : ℝ)) (f' := bernoulliFun (k - 1))
    (f'' := fun x => ((k - 1 : ℕ) : ℝ) * bernoulliFun (k - 1 - 1) x)
    (fun x => hasDerivAt_bernoulliFun_div hk x) (fun x => hasDerivAt_bernoulliFun (k - 1) x)
    (fun x hx => (Real.norm_eq_abs _).symm.le.trans (hC x hx)) h1 h2

/-! ### Continuity in `y` -/

theorem continuousOn_lE {k : ℕ} (hk : 1 ≤ k) (x : ℝ) : ContinuousOn (fun y => lE k x y) (Ioi 0) := by
  unfold lE
  exact continuousOn_const.sub (continuousOn_const.mul (continuousOn_lc hk x))

theorem continuousOn_lO {k : ℕ} (hk : 1 ≤ k) (x : ℝ) : ContinuousOn (fun y => lO k x y) (Ioi 0) := by
  unfold lO
  exact continuousOn_const.mul (continuousOn_ls hk x)

/-! ### A linear change of parameter -/

theorem LD.comp_mul {t κ c : ℝ} {N : ℕ} {F : ℝ → ℝ → ℝ} {dF : ℝ → ℝ} (h : LD (c * t) F dF κ N) :
    LD t (fun s => F (c * s)) (fun y => c * dF y) κ N := by
  obtain ⟨δ, E, hδ, hδ1, hF, hdF, hρ⟩ := h
  have hc0 := abs_nonneg c
  have hc1 : 0 < |c| + 1 := by linarith
  have hE := hF.nonneg
  have hsq := sq_nonneg c
  have p1 : 0 ≤ E * |c| := mul_nonneg hE hc0
  have p2 : 0 ≤ E * c ^ 2 := mul_nonneg hE hsq
  refine ⟨δ / (|c| + 1), E * (c ^ 2 + |c| + 1), div_pos hδ hc1, ?_, ?_, ?_, fun s hs => ?_⟩
  · have h1 : δ / (|c| + 1) ≤ δ := div_le_self hδ.le (by linarith)
    linarith
  · exact hF.mono (by linarith)
  · exact (hdF.const_mul c).mono (by linarith)
  · show LB (fun y => F (c * s) y - F (c * t) y - (s - t) * (c * dF y)) (E * (c ^ 2 + |c| + 1) * |s - t| ^ 2) κ N
    have hst := abs_nonneg (s - t)
    have h1 : |s - t| * (|c| + 1) < δ := (lt_div_iff₀ hc1).mp hs
    have e1 : |s - t| * (|c| + 1) = |c| * |s - t| + |s - t| := by ring
    have hs' : |c * s - c * t| < δ := by
      rw [← mul_sub, abs_mul]
      linarith
    have h := hρ (c * s) hs'
    have e2 : |c * s - c * t| ^ 2 = c ^ 2 * |s - t| ^ 2 := by
      rw [← mul_sub, abs_mul, mul_pow, sq_abs c]
    have hS : 0 ≤ |s - t| ^ 2 := pow_nonneg hst 2
    have q1 : 0 ≤ E * |c| * |s - t| ^ 2 := mul_nonneg p1 hS
    have q2 : 0 ≤ E * |s - t| ^ 2 := mul_nonneg hE hS
    have hle : E * |c * s - c * t| ^ 2 ≤ E * (c ^ 2 + |c| + 1) * |s - t| ^ 2 := by
      rw [e2]
      have e3 : E * (c ^ 2 + |c| + 1) * |s - t| ^ 2
          = E * (c ^ 2 * |s - t| ^ 2) + E * |c| * |s - t| ^ 2 + E * |s - t| ^ 2 := by ring
      rw [e3]
      linarith
    refine (h.mono hle).congr (fun y _ => ?_)
    show F (c * s) y - F (c * t) y - (c * s - c * t) * dF y = F (c * s) y - F (c * t) y - (s - t) * (c * dF y)
    ring

theorem LDx.comp_mul {t c : ℝ} {F : ℝ → ℝ → ℝ} {dF : ℝ → ℝ} (h : LDx (c * t) F dF) :
    LDx t (fun s => F (c * s)) (fun y => c * dF y) := by
  obtain ⟨κ, N, h⟩ := h
  exact ⟨κ, N, h.comp_mul⟩

/-! ### The even letters -/

/-- The Taylor remainder of `lE k` in `x`, minus its `y^{-k}` term, in terms of the tower Taylor remainders. -/
theorem rem_even_eq {k : ℕ} (hk : 2 ≤ k) (hp : Even k) {x x' : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hx0' : 0 < x') (hx1' : x' < 1) {y : ℝ} (hy : 0 < y) :
    lE k x' y - lE k x y - (x' - x) * (-2 * dS (k - 1) x y)
        - (-1) ^ (k / 2) * (bernoulliFun k x' / k - bernoulliFun k x / k - (x' - x) * bernoulliFun (k - 1) x)
          * y⁻¹ ^ k
      = -((-1) ^ (k / 2) * y⁻¹ ^ k
          * ((twr 0 (k - 1) x' y⁻¹ - twr 0 (k - 1) x y⁻¹ - (x' - x) * twrx 0 (k - 1) x y⁻¹)
            + (twr 0 (k - 1) (1 - x') y⁻¹ - twr 0 (k - 1) (1 - x) y⁻¹
                - ((1 - x') - (1 - x)) * twrx 0 (k - 1) (1 - x) y⁻¹))) := by
  have h1 := sigma_map_even_two_le hk hp hx0' hx1' hy
  have h2 := sigma_map_even_two_le hk hp hx0 hx1 hy
  have h3 := dsigma_even hk hp hx0 hx1 hy
  simp only [hT_eq_tw] at h1 h2
  rw [one_div y] at h1 h2 h3
  unfold lE
  rw [h1, h2, h3, div_eq_mul_inv ((-1 : ℝ) ^ (k / 2)) (y ^ k), ← inv_pow]
  ring

/-- The derivative letter `-2 dS (k-1) x`, with a size. -/
theorem lb_dlE {k : ℕ} (hk : 2 ≤ k) (hp : Even k) {x x0 : ℝ} (hx0 : 0 < x0) (hxa : x0 ≤ x)
    (hxb : x0 ≤ 1 - x) : ∃ E, LB (fun y => -2 * dS (k - 1) x y) E (π * x0 / 2) k := by
  have hx0' : 0 < x := by linarith
  have hx1' : x < 1 := by linarith
  have hx01 : x0 ≤ 1 := by linarith
  have hπ := Real.pi_pos
  have hβ : 0 < π * x0 := mul_pos hπ hx0
  have hβπ : π * x0 ≤ π := by
    have := mul_le_mul_of_nonneg_left hx01 hπ.le
    linarith
  have hmem : x ∈ Icc x0 1 := ⟨hxa, by linarith⟩
  have hmem' : 1 - x ∈ Icc x0 1 := ⟨hxb, by linarith⟩
  have hb0 : (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hcK : 0 ≤ (((k - 1 : ℕ) : ℝ) + 2 * π) * twU 1 (k - 1) x0 (1 / 2) :=
    mul_nonneg (by linarith) (twU_nonneg 1 (k - 1) x0 (1 / 2))
  have hdK : 0 ≤ 4 * π * mnS 1 (k - 1) (1 / 2) := mul_nonneg (by linarith) (mnS_nonneg 1 (k - 1) (1 / 2))
  have h0 : ∀ y : ℝ, 0 < y → y ≤ 1 →
      |-2 * dS (k - 1) x y - (-1) ^ (k / 2) * bernoulliFun (k - 1) x * y⁻¹ ^ k|
        ≤ 2 * ((((k - 1 : ℕ) : ℝ) + 2 * π) * twU 1 (k - 1) x0 (1 / 2))
          * (y⁻¹ ^ (k + 1) * Real.exp (-(π * x0 * y⁻¹))) := by
    intro y hy hy1
    have hY : 1 ≤ y⁻¹ := (one_le_inv₀ hy).mpr hy1
    have hd := dsigma_even hk hp hx0' hx1' hy
    rw [one_div y] at hd
    have key : -2 * dS (k - 1) x y - (-1) ^ (k / 2) * bernoulliFun (k - 1) x * y⁻¹ ^ k
        = (-1) ^ (k / 2) * y⁻¹ ^ k * (-twrx 0 (k - 1) x y⁻¹ + twrx 0 (k - 1) (1 - x) y⁻¹) := by
      rw [hd, div_eq_mul_inv ((-1 : ℝ) ^ (k / 2)) (y ^ k), ← inv_pow]
      ring
    have hs1 : |((-1 : ℝ) ^ (k / 2))| = 1 := by simp
    have hU : 0 ≤ y⁻¹ ^ k := pow_nonneg (inv_pos.mpr hy).le k
    have b1 := twx_soft_le (k - 1) hx0 hmem hY
    have b2 := twx_soft_le (k - 1) hx0 hmem' hY
    have tri : |(-twrx 0 (k - 1) x y⁻¹ + twrx 0 (k - 1) (1 - x) y⁻¹)|
        ≤ |twrx 0 (k - 1) x y⁻¹| + |twrx 0 (k - 1) (1 - x) y⁻¹| := by
      have h := abs_add_le (-twrx 0 (k - 1) x y⁻¹) (twrx 0 (k - 1) (1 - x) y⁻¹)
      simpa only [abs_neg] using h
    rw [key, abs_mul, abs_mul, hs1, one_mul, abs_of_nonneg hU]
    have h6 : |(-twrx 0 (k - 1) x y⁻¹ + twrx 0 (k - 1) (1 - x) y⁻¹)|
        ≤ 2 * ((((k - 1 : ℕ) : ℝ) + 2 * π) * twU 1 (k - 1) x0 (1 / 2))
          * (y⁻¹ * Real.exp (-(π * x0 * y⁻¹))) := by
      linarith
    calc y⁻¹ ^ k * |(-twrx 0 (k - 1) x y⁻¹ + twrx 0 (k - 1) (1 - x) y⁻¹)|
        ≤ y⁻¹ ^ k * (2 * ((((k - 1 : ℕ) : ℝ) + 2 * π) * twU 1 (k - 1) x0 (1 / 2))
          * (y⁻¹ * Real.exp (-(π * x0 * y⁻¹)))) := mul_le_mul_of_nonneg_left h6 hU
      _ = 2 * ((((k - 1 : ℕ) : ℝ) + 2 * π) * twU 1 (k - 1) x0 (1 / 2))
          * (y⁻¹ ^ (k + 1) * Real.exp (-(π * x0 * y⁻¹))) := by ring
  have hinf : ∀ y : ℝ, 1 ≤ y →
      |-2 * dS (k - 1) x y - 0| ≤ 4 * π * mnS 1 (k - 1) (1 / 2) * Real.exp (-(π * y)) := by
    intro y hy
    have hy0 : 0 < y := by linarith
    have h1 := abs_dS_le (k - 1) x hy0
    have h2 := mnS_le 1 (k - 1) hy
    rw [sub_zero, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
    have h3 : 2 * π * mnS 1 (k - 1) y ≤ 2 * π * (mnS 1 (k - 1) (1 / 2) * Real.exp (-(π * y))) :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    have e3 : 4 * π * mnS 1 (k - 1) (1 / 2) * Real.exp (-(π * y))
        = 2 * (2 * π * (mnS 1 (k - 1) (1 / 2) * Real.exp (-(π * y)))) := by ring
    rw [e3]
    linarith
  exact ⟨_, lb_of_bounds2 (by omega) (continuousOn_const.mul (continuousOn_dS (k - 1) x)) (by linarith) hdK hβ hβπ
    h0 hinf⟩

/-- The Taylor remainder of `lE k` in `x` is a letter of size `O((x' - x)²)`. -/
theorem lb_rem_lE {k : ℕ} (hk : 2 ≤ k) (hp : Even k) {x x0 : ℝ} (hx0 : 0 < x0) (hxa : x0 ≤ x)
    (hxb : x0 ≤ 1 - x) :
    ∃ E, 0 ≤ E ∧ ∀ x' : ℝ, x0 ≤ x' → x0 ≤ 1 - x' →
      LB (fun y => lE k x' y - lE k x y - (x' - x) * (-2 * dS (k - 1) x y)) (E * |x' - x| ^ 2)
        (π * x0 / 2) k := by
  obtain ⟨M, hM0, hM⟩ := bernoulli_taylor (k := k) (by omega)
  have hx0' : 0 < x := by linarith
  have hx1' : x < 1 := by linarith
  have hx01 : x0 ≤ 1 := by linarith
  have hπ := Real.pi_pos
  have hβ : 0 < π * x0 := mul_pos hπ hx0
  have hβπ : π * x0 ≤ π := by
    have := mul_le_mul_of_nonneg_left hx01 hπ.le
    linarith
  have hk1 : k - 1 + 1 = k := by omega
  have hK0 : 0 ≤ (((k - 1 : ℕ) : ℝ) + 2 * π) ^ 2 * twU 2 (k - 1) x0 (1 / 2) :=
    mul_nonneg (sq_nonneg _) (twU_nonneg 2 (k - 1) x0 (1 / 2))
  have hD0 : 0 ≤ (2 * π) ^ 2 * mnS 2 (k - 1) (1 / 2) :=
    mul_nonneg (sq_nonneg _) (mnS_nonneg 2 (k - 1) (1 / 2))
  have hF0 : 0 ≤ (2 / (π * x0)) ^ (k + 2) * ((k + 2).factorial : ℝ) :=
    mul_nonneg (pow_nonneg (div_pos two_pos hβ).le _) (Nat.cast_nonneg _)
  refine ⟨2 * ((((k - 1 : ℕ) : ℝ) + 2 * π) ^ 2 * twU 2 (k - 1) x0 (1 / 2))
      * ((2 / (π * x0)) ^ (k + 2) * ((k + 2).factorial : ℝ)) + 2 * ((2 * π) ^ 2 * mnS 2 (k - 1) (1 / 2)) + M,
    ?_, fun x' hxa' hxb' => ?_⟩
  · have := mul_nonneg hK0 hF0
    linarith
  have hx0'' : 0 < x' := by linarith
  have hx1'' : x' < 1 := by linarith
  have hm1 : x ∈ Icc x0 1 := ⟨hxa, by linarith⟩
  have hm2 : x' ∈ Icc x0 1 := ⟨hxa', by linarith⟩
  have hm3 : 1 - x ∈ Icc x0 1 := ⟨hxb, by linarith⟩
  have hm4 : 1 - x' ∈ Icc x0 1 := ⟨hxb', by linarith⟩
  have hsq : 0 ≤ (x' - x) ^ 2 := sq_nonneg _
  have hcont : ContinuousOn (fun y => lE k x' y - lE k x y - (x' - x) * (-2 * dS (k - 1) x y)) (Ioi 0) :=
    ((continuousOn_lE (by omega) x').sub (continuousOn_lE (by omega) x)).sub
      (continuousOn_const.mul (continuousOn_const.mul (continuousOn_dS (k - 1) x)))
  have hs1 : |((-1 : ℝ) ^ (k / 2))| = 1 := by simp
  have h0 : ∀ y : ℝ, 0 < y → y ≤ 1 →
      |lE k x' y - lE k x y - (x' - x) * (-2 * dS (k - 1) x y)
          - (-1) ^ (k / 2) * (bernoulliFun k x' / k - bernoulliFun k x / k - (x' - x) * bernoulliFun (k - 1) x)
            * y⁻¹ ^ k|
        ≤ 2 * ((((k - 1 : ℕ) : ℝ) + 2 * π) ^ 2 * twU 2 (k - 1) x0 (1 / 2)) * (x' - x) ^ 2
          * (y⁻¹ ^ (k + 2) * Real.exp (-(π * x0 * y⁻¹))) := by
    intro y hy hy1
    have hY : 1 ≤ y⁻¹ := (one_le_inv₀ hy).mpr hy1
    have key := rem_even_eq hk hp hx0' hx1' hx0'' hx1'' hy
    have hU : 0 ≤ y⁻¹ ^ k := pow_nonneg (inv_pos.mpr hy).le k
    have t1 := tw_taylor_soft (k - 1) hx0 hm1 hm2 hY
    have t2 := tw_taylor_soft (k - 1) hx0 hm3 hm4 hY
    have e2 : ((1 - x') - (1 - x)) ^ 2 = (x' - x) ^ 2 := by ring
    rw [e2] at t2
    have tri : |(twr 0 (k - 1) x' y⁻¹ - twr 0 (k - 1) x y⁻¹ - (x' - x) * twrx 0 (k - 1) x y⁻¹)
          + (twr 0 (k - 1) (1 - x') y⁻¹ - twr 0 (k - 1) (1 - x) y⁻¹
              - ((1 - x') - (1 - x)) * twrx 0 (k - 1) (1 - x) y⁻¹)|
        ≤ |twr 0 (k - 1) x' y⁻¹ - twr 0 (k - 1) x y⁻¹ - (x' - x) * twrx 0 (k - 1) x y⁻¹|
          + |twr 0 (k - 1) (1 - x') y⁻¹ - twr 0 (k - 1) (1 - x) y⁻¹
              - ((1 - x') - (1 - x)) * twrx 0 (k - 1) (1 - x) y⁻¹| := by
      exact abs_add_le _ _
    rw [key, abs_neg, abs_mul, abs_mul, hs1, one_mul, abs_of_nonneg hU]
    have h6 : |(twr 0 (k - 1) x' y⁻¹ - twr 0 (k - 1) x y⁻¹ - (x' - x) * twrx 0 (k - 1) x y⁻¹)
          + (twr 0 (k - 1) (1 - x') y⁻¹ - twr 0 (k - 1) (1 - x) y⁻¹
              - ((1 - x') - (1 - x)) * twrx 0 (k - 1) (1 - x) y⁻¹)|
        ≤ 2 * ((((k - 1 : ℕ) : ℝ) + 2 * π) ^ 2 * twU 2 (k - 1) x0 (1 / 2)) * (x' - x) ^ 2
          * (y⁻¹ ^ 2 * Real.exp (-(π * x0 * y⁻¹))) := by
      linarith
    calc y⁻¹ ^ k * |(twr 0 (k - 1) x' y⁻¹ - twr 0 (k - 1) x y⁻¹ - (x' - x) * twrx 0 (k - 1) x y⁻¹)
          + (twr 0 (k - 1) (1 - x') y⁻¹ - twr 0 (k - 1) (1 - x) y⁻¹
              - ((1 - x') - (1 - x)) * twrx 0 (k - 1) (1 - x) y⁻¹)|
        ≤ y⁻¹ ^ k * (2 * ((((k - 1 : ℕ) : ℝ) + 2 * π) ^ 2 * twU 2 (k - 1) x0 (1 / 2)) * (x' - x) ^ 2
          * (y⁻¹ ^ 2 * Real.exp (-(π * x0 * y⁻¹)))) := mul_le_mul_of_nonneg_left h6 hU
      _ = 2 * ((((k - 1 : ℕ) : ℝ) + 2 * π) ^ 2 * twU 2 (k - 1) x0 (1 / 2)) * (x' - x) ^ 2
          * (y⁻¹ ^ (k + 2) * Real.exp (-(π * x0 * y⁻¹))) := by ring
  have hinf : ∀ y : ℝ, 1 ≤ y →
      |lE k x' y - lE k x y - (x' - x) * (-2 * dS (k - 1) x y) - 0|
        ≤ 2 * ((2 * π) ^ 2 * mnS 2 (k - 1) (1 / 2)) * (x' - x) ^ 2 * Real.exp (-(π * y)) := by
    intro y hy
    have hy0 : 0 < y := by linarith
    have h1 := lc_taylor (k - 1) hy0 x x'
    rw [hk1] at h1
    have h2 := mnS_le 2 (k - 1) hy
    have e : lE k x' y - lE k x y - (x' - x) * (-2 * dS (k - 1) x y) - 0
        = -2 * (lc k x' y - lc k x y - (x' - x) * dS (k - 1) x y) := by
      unfold lE
      ring
    rw [e, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
    have h3 : (2 * π) ^ 2 * mnS 2 (k - 1) y * (x' - x) ^ 2
        ≤ (2 * π) ^ 2 * (mnS 2 (k - 1) (1 / 2) * Real.exp (-(π * y))) * (x' - x) ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)) hsq
    have e3 : 2 * ((2 * π) ^ 2 * mnS 2 (k - 1) (1 / 2)) * (x' - x) ^ 2 * Real.exp (-(π * y))
        = 2 * ((2 * π) ^ 2 * (mnS 2 (k - 1) (1 / 2) * Real.exp (-(π * y))) * (x' - x) ^ 2) := by ring
    rw [e3]
    linarith
  have hLB := lb_of_bounds2 (m := k + 2) (by omega : 2 ≤ k) hcont (mul_nonneg (by linarith) hsq)
    (mul_nonneg (by linarith) hsq) hβ hβπ h0 hinf
  have ha : |(-1) ^ (k / 2) * (bernoulliFun k x' / k - bernoulliFun k x / k - (x' - x) * bernoulliFun (k - 1) x)|
      ≤ M * (x' - x) ^ 2 := by
    rw [abs_mul, hs1, one_mul]
    exact hM x ⟨hx0'.le, hx1'.le⟩ x' ⟨hx0''.le, hx1''.le⟩
  have hle : 2 * ((((k - 1 : ℕ) : ℝ) + 2 * π) ^ 2 * twU 2 (k - 1) x0 (1 / 2)) * (x' - x) ^ 2
        * ((2 / (π * x0)) ^ (k + 2) * ((k + 2).factorial : ℝ))
        + 2 * ((2 * π) ^ 2 * mnS 2 (k - 1) (1 / 2)) * (x' - x) ^ 2
        + |(-1) ^ (k / 2) * (bernoulliFun k x' / k - bernoulliFun k x / k - (x' - x) * bernoulliFun (k - 1) x)|
        + |(0 : ℝ)|
      ≤ (2 * ((((k - 1 : ℕ) : ℝ) + 2 * π) ^ 2 * twU 2 (k - 1) x0 (1 / 2))
          * ((2 / (π * x0)) ^ (k + 2) * ((k + 2).factorial : ℝ)) + 2 * ((2 * π) ^ 2 * mnS 2 (k - 1) (1 / 2)) + M)
        * |x' - x| ^ 2 := by
    rw [abs_zero, sq_abs]
    have e1 : (2 * ((((k - 1 : ℕ) : ℝ) + 2 * π) ^ 2 * twU 2 (k - 1) x0 (1 / 2))
          * ((2 / (π * x0)) ^ (k + 2) * ((k + 2).factorial : ℝ)) + 2 * ((2 * π) ^ 2 * mnS 2 (k - 1) (1 / 2)) + M)
        * (x' - x) ^ 2
        = 2 * ((((k - 1 : ℕ) : ℝ) + 2 * π) ^ 2 * twU 2 (k - 1) x0 (1 / 2)) * (x' - x) ^ 2
          * ((2 / (π * x0)) ^ (k + 2) * ((k + 2).factorial : ℝ))
          + 2 * ((2 * π) ^ 2 * mnS 2 (k - 1) (1 / 2)) * (x' - x) ^ 2 + M * (x' - x) ^ 2 := by ring
    rw [e1]
    linarith
  exact hLB.mono hle

/-- `x ↦ lE k x` is a curve of letters differentiable in size at every `x ∈ (0, 1)`. -/
theorem ldx_lE_x {k : ℕ} (hk : 2 ≤ k) (hp : Even k) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    LDx x (fun x' => lE k x') (fun y => -2 * dS (k - 1) x y) := by
  have hm : 0 < min x (1 - x) := lt_min hx0 (by linarith)
  have hml := min_le_left x (1 - x)
  have hmr := min_le_right x (1 - x)
  have hxa : min x (1 - x) / 2 ≤ x := by linarith
  have hxb : min x (1 - x) / 2 ≤ 1 - x := by linarith
  have hx0p : 0 < min x (1 - x) / 2 := by linarith
  obtain ⟨E1, κ1, N1, h1⟩ := (isLetter_lE hk hp hx0 hx1).exists_LB
  obtain ⟨E2, h2⟩ := lb_dlE hk hp hx0p hxa hxb
  obtain ⟨E3, hE3, h3⟩ := lb_rem_lE hk hp hx0p hxa hxb
  have hκ1 := h1.rate_pos
  have hκ2 : 0 < π * (min x (1 - x) / 2) / 2 := by
    have := mul_pos Real.pi_pos hx0p
    linarith
  have hκ : 0 < min κ1 (π * (min x (1 - x) / 2) / 2) := lt_min hκ1 hκ2
  have hE1 := h1.nonneg
  have hE2 := h2.nonneg
  refine ⟨min κ1 (π * (min x (1 - x) / 2) / 2), max N1 k, min x (1 - x) / 2, E1 + E2 + E3, hx0p, ?_, ?_, ?_,
    fun s hs => ?_⟩
  · linarith
  · exact ((h1.mono (by linarith)).mono_rate hκ (min_le_left _ _)).mono_deg (le_max_left _ _)
  · exact ((h2.mono (by linarith)).mono_rate hκ (min_le_right _ _)).mono_deg (le_max_right _ _)
  · have hs' := abs_lt.mp hs
    have h := h3 s (by linarith [hs'.1]) (by linarith [hs'.2])
    have hS : 0 ≤ |s - x| ^ 2 := pow_nonneg (abs_nonneg _) 2
    exact ((h.mono (mul_le_mul_of_nonneg_right (by linarith) hS)).mono_rate hκ (min_le_right _ _)).mono_deg
      (le_max_right _ _)

/-- `s ↦ lE k (c s)` is a curve of letters differentiable in size at `t` when `0 < c t < 1`. -/
theorem ldx_lE {k : ℕ} (hk : 2 ≤ k) (hp : Even k) (c : ℝ) {t : ℝ} (h0 : 0 < c * t) (h1 : c * t < 1) :
    LDx t (fun s => lE k (c * s)) (fun y => c * (-2 * dS (k - 1) (c * t) y)) :=
  (ldx_lE_x hk hp h0 h1).comp_mul

/-! ### The odd letters -/

/-- The Taylor remainder of `lO k` in `x`, minus its `y^{-k}` term, in terms of the tower Taylor remainders. -/
theorem rem_odd_eq {k : ℕ} (hk : 3 ≤ k) (hp : Odd k) {x x' : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hx0' : 0 < x') (hx1' : x' < 1) {y : ℝ} (hy : 0 < y) :
    lO k x' y - lO k x y - (x' - x) * (-2 * dC (k - 1) x y)
        - (-1) ^ ((k - 1) / 2) * (bernoulliFun k x' / k - bernoulliFun k x / k - (x' - x) * bernoulliFun (k - 1) x)
          * y⁻¹ ^ k
      = -((-1) ^ ((k - 1) / 2) * y⁻¹ ^ k
          * ((twr 0 (k - 1) x' y⁻¹ - twr 0 (k - 1) x y⁻¹ - (x' - x) * twrx 0 (k - 1) x y⁻¹)
            - (twr 0 (k - 1) (1 - x') y⁻¹ - twr 0 (k - 1) (1 - x) y⁻¹
                - ((1 - x') - (1 - x)) * twrx 0 (k - 1) (1 - x) y⁻¹))) := by
  have h1 := sigma_map_odd hk hp hx0' hx1' hy
  have h2 := sigma_map_odd hk hp hx0 hx1 hy
  have h3 := dsigma_odd hk hp hx0 hx1 hy
  simp only [hT_eq_tw] at h1 h2
  rw [one_div y] at h1 h2 h3
  unfold lO
  rw [h1, h2, h3, div_eq_mul_inv ((-1 : ℝ) ^ ((k - 1) / 2)) (y ^ k), ← inv_pow]
  ring

/-- The derivative letter `-2 dC (k-1) x`, with a size. -/
theorem lb_dlO {k : ℕ} (hk : 3 ≤ k) (hp : Odd k) {x x0 : ℝ} (hx0 : 0 < x0) (hxa : x0 ≤ x)
    (hxb : x0 ≤ 1 - x) : ∃ E, LB (fun y => -2 * dC (k - 1) x y) E (π * x0 / 2) k := by
  have hx0' : 0 < x := by linarith
  have hx1' : x < 1 := by linarith
  have hx01 : x0 ≤ 1 := by linarith
  have hπ := Real.pi_pos
  have hβ : 0 < π * x0 := mul_pos hπ hx0
  have hβπ : π * x0 ≤ π := by
    have := mul_le_mul_of_nonneg_left hx01 hπ.le
    linarith
  have hmem : x ∈ Icc x0 1 := ⟨hxa, by linarith⟩
  have hmem' : 1 - x ∈ Icc x0 1 := ⟨hxb, by linarith⟩
  have hb0 : (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hcK : 0 ≤ (((k - 1 : ℕ) : ℝ) + 2 * π) * twU 1 (k - 1) x0 (1 / 2) :=
    mul_nonneg (by linarith) (twU_nonneg 1 (k - 1) x0 (1 / 2))
  have hdK : 0 ≤ 4 * π * mnS 1 (k - 1) (1 / 2) := mul_nonneg (by linarith) (mnS_nonneg 1 (k - 1) (1 / 2))
  have h0 : ∀ y : ℝ, 0 < y → y ≤ 1 →
      |-2 * dC (k - 1) x y - (-1) ^ ((k - 1) / 2) * bernoulliFun (k - 1) x * y⁻¹ ^ k|
        ≤ 2 * ((((k - 1 : ℕ) : ℝ) + 2 * π) * twU 1 (k - 1) x0 (1 / 2))
          * (y⁻¹ ^ (k + 1) * Real.exp (-(π * x0 * y⁻¹))) := by
    intro y hy hy1
    have hY : 1 ≤ y⁻¹ := (one_le_inv₀ hy).mpr hy1
    have hd := dsigma_odd hk hp hx0' hx1' hy
    rw [one_div y] at hd
    have key : -2 * dC (k - 1) x y - (-1) ^ ((k - 1) / 2) * bernoulliFun (k - 1) x * y⁻¹ ^ k
        = (-1) ^ ((k - 1) / 2) * y⁻¹ ^ k * (-twrx 0 (k - 1) x y⁻¹ + -twrx 0 (k - 1) (1 - x) y⁻¹) := by
      rw [hd, div_eq_mul_inv ((-1 : ℝ) ^ ((k - 1) / 2)) (y ^ k), ← inv_pow]
      ring
    have hs1 : |((-1 : ℝ) ^ ((k - 1) / 2))| = 1 := by simp
    have hU : 0 ≤ y⁻¹ ^ k := pow_nonneg (inv_pos.mpr hy).le k
    have b1 := twx_soft_le (k - 1) hx0 hmem hY
    have b2 := twx_soft_le (k - 1) hx0 hmem' hY
    have tri : |(-twrx 0 (k - 1) x y⁻¹ + -twrx 0 (k - 1) (1 - x) y⁻¹)|
        ≤ |twrx 0 (k - 1) x y⁻¹| + |twrx 0 (k - 1) (1 - x) y⁻¹| := by
      have h := abs_add_le (-twrx 0 (k - 1) x y⁻¹) (-twrx 0 (k - 1) (1 - x) y⁻¹)
      simpa only [abs_neg] using h
    rw [key, abs_mul, abs_mul, hs1, one_mul, abs_of_nonneg hU]
    have h6 : |(-twrx 0 (k - 1) x y⁻¹ + -twrx 0 (k - 1) (1 - x) y⁻¹)|
        ≤ 2 * ((((k - 1 : ℕ) : ℝ) + 2 * π) * twU 1 (k - 1) x0 (1 / 2))
          * (y⁻¹ * Real.exp (-(π * x0 * y⁻¹))) := by
      linarith
    calc y⁻¹ ^ k * |(-twrx 0 (k - 1) x y⁻¹ + -twrx 0 (k - 1) (1 - x) y⁻¹)|
        ≤ y⁻¹ ^ k * (2 * ((((k - 1 : ℕ) : ℝ) + 2 * π) * twU 1 (k - 1) x0 (1 / 2))
          * (y⁻¹ * Real.exp (-(π * x0 * y⁻¹)))) := mul_le_mul_of_nonneg_left h6 hU
      _ = 2 * ((((k - 1 : ℕ) : ℝ) + 2 * π) * twU 1 (k - 1) x0 (1 / 2))
          * (y⁻¹ ^ (k + 1) * Real.exp (-(π * x0 * y⁻¹))) := by ring
  have hinf : ∀ y : ℝ, 1 ≤ y →
      |-2 * dC (k - 1) x y - 0| ≤ 4 * π * mnS 1 (k - 1) (1 / 2) * Real.exp (-(π * y)) := by
    intro y hy
    have hy0 : 0 < y := by linarith
    have h1 := abs_dC_le (k - 1) x hy0
    have h2 := mnS_le 1 (k - 1) hy
    rw [sub_zero, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
    have h3 : 2 * π * mnS 1 (k - 1) y ≤ 2 * π * (mnS 1 (k - 1) (1 / 2) * Real.exp (-(π * y))) :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    have e3 : 4 * π * mnS 1 (k - 1) (1 / 2) * Real.exp (-(π * y))
        = 2 * (2 * π * (mnS 1 (k - 1) (1 / 2) * Real.exp (-(π * y)))) := by ring
    rw [e3]
    linarith
  exact ⟨_, lb_of_bounds2 (by omega) (continuousOn_const.mul (continuousOn_dC (k - 1) x)) (by linarith) hdK hβ hβπ
    h0 hinf⟩

/-- The Taylor remainder of `lO k` in `x` is a letter of size `O((x' - x)²)`. -/
theorem lb_rem_lO {k : ℕ} (hk : 3 ≤ k) (hp : Odd k) {x x0 : ℝ} (hx0 : 0 < x0) (hxa : x0 ≤ x)
    (hxb : x0 ≤ 1 - x) :
    ∃ E, 0 ≤ E ∧ ∀ x' : ℝ, x0 ≤ x' → x0 ≤ 1 - x' →
      LB (fun y => lO k x' y - lO k x y - (x' - x) * (-2 * dC (k - 1) x y)) (E * |x' - x| ^ 2)
        (π * x0 / 2) k := by
  obtain ⟨M, hM0, hM⟩ := bernoulli_taylor (k := k) (by omega)
  have hx0' : 0 < x := by linarith
  have hx1' : x < 1 := by linarith
  have hx01 : x0 ≤ 1 := by linarith
  have hπ := Real.pi_pos
  have hβ : 0 < π * x0 := mul_pos hπ hx0
  have hβπ : π * x0 ≤ π := by
    have := mul_le_mul_of_nonneg_left hx01 hπ.le
    linarith
  have hk1 : k - 1 + 1 = k := by omega
  have hK0 : 0 ≤ (((k - 1 : ℕ) : ℝ) + 2 * π) ^ 2 * twU 2 (k - 1) x0 (1 / 2) :=
    mul_nonneg (sq_nonneg _) (twU_nonneg 2 (k - 1) x0 (1 / 2))
  have hD0 : 0 ≤ (2 * π) ^ 2 * mnS 2 (k - 1) (1 / 2) :=
    mul_nonneg (sq_nonneg _) (mnS_nonneg 2 (k - 1) (1 / 2))
  have hF0 : 0 ≤ (2 / (π * x0)) ^ (k + 2) * ((k + 2).factorial : ℝ) :=
    mul_nonneg (pow_nonneg (div_pos two_pos hβ).le _) (Nat.cast_nonneg _)
  refine ⟨2 * ((((k - 1 : ℕ) : ℝ) + 2 * π) ^ 2 * twU 2 (k - 1) x0 (1 / 2))
      * ((2 / (π * x0)) ^ (k + 2) * ((k + 2).factorial : ℝ)) + 2 * ((2 * π) ^ 2 * mnS 2 (k - 1) (1 / 2)) + M,
    ?_, fun x' hxa' hxb' => ?_⟩
  · have := mul_nonneg hK0 hF0
    linarith
  have hx0'' : 0 < x' := by linarith
  have hx1'' : x' < 1 := by linarith
  have hm1 : x ∈ Icc x0 1 := ⟨hxa, by linarith⟩
  have hm2 : x' ∈ Icc x0 1 := ⟨hxa', by linarith⟩
  have hm3 : 1 - x ∈ Icc x0 1 := ⟨hxb, by linarith⟩
  have hm4 : 1 - x' ∈ Icc x0 1 := ⟨hxb', by linarith⟩
  have hsq : 0 ≤ (x' - x) ^ 2 := sq_nonneg _
  have hcont : ContinuousOn (fun y => lO k x' y - lO k x y - (x' - x) * (-2 * dC (k - 1) x y)) (Ioi 0) :=
    ((continuousOn_lO (by omega) x').sub (continuousOn_lO (by omega) x)).sub
      (continuousOn_const.mul (continuousOn_const.mul (continuousOn_dC (k - 1) x)))
  have hs1 : |((-1 : ℝ) ^ ((k - 1) / 2))| = 1 := by simp
  have h0 : ∀ y : ℝ, 0 < y → y ≤ 1 →
      |lO k x' y - lO k x y - (x' - x) * (-2 * dC (k - 1) x y)
          - (-1) ^ ((k - 1) / 2) * (bernoulliFun k x' / k - bernoulliFun k x / k - (x' - x) * bernoulliFun (k - 1) x)
            * y⁻¹ ^ k|
        ≤ 2 * ((((k - 1 : ℕ) : ℝ) + 2 * π) ^ 2 * twU 2 (k - 1) x0 (1 / 2)) * (x' - x) ^ 2
          * (y⁻¹ ^ (k + 2) * Real.exp (-(π * x0 * y⁻¹))) := by
    intro y hy hy1
    have hY : 1 ≤ y⁻¹ := (one_le_inv₀ hy).mpr hy1
    have key := rem_odd_eq hk hp hx0' hx1' hx0'' hx1'' hy
    have hU : 0 ≤ y⁻¹ ^ k := pow_nonneg (inv_pos.mpr hy).le k
    have t1 := tw_taylor_soft (k - 1) hx0 hm1 hm2 hY
    have t2 := tw_taylor_soft (k - 1) hx0 hm3 hm4 hY
    have e2 : ((1 - x') - (1 - x)) ^ 2 = (x' - x) ^ 2 := by ring
    rw [e2] at t2
    have tri : |(twr 0 (k - 1) x' y⁻¹ - twr 0 (k - 1) x y⁻¹ - (x' - x) * twrx 0 (k - 1) x y⁻¹)
          - (twr 0 (k - 1) (1 - x') y⁻¹ - twr 0 (k - 1) (1 - x) y⁻¹
              - ((1 - x') - (1 - x)) * twrx 0 (k - 1) (1 - x) y⁻¹)|
        ≤ |twr 0 (k - 1) x' y⁻¹ - twr 0 (k - 1) x y⁻¹ - (x' - x) * twrx 0 (k - 1) x y⁻¹|
          + |twr 0 (k - 1) (1 - x') y⁻¹ - twr 0 (k - 1) (1 - x) y⁻¹
              - ((1 - x') - (1 - x)) * twrx 0 (k - 1) (1 - x) y⁻¹| := by
      have h := abs_add_le (twr 0 (k - 1) x' y⁻¹ - twr 0 (k - 1) x y⁻¹ - (x' - x) * twrx 0 (k - 1) x y⁻¹)
        (-(twr 0 (k - 1) (1 - x') y⁻¹ - twr 0 (k - 1) (1 - x) y⁻¹
              - ((1 - x') - (1 - x)) * twrx 0 (k - 1) (1 - x) y⁻¹))
      rwa [abs_neg, ← sub_eq_add_neg] at h
    rw [key, abs_neg, abs_mul, abs_mul, hs1, one_mul, abs_of_nonneg hU]
    have h6 : |(twr 0 (k - 1) x' y⁻¹ - twr 0 (k - 1) x y⁻¹ - (x' - x) * twrx 0 (k - 1) x y⁻¹)
          - (twr 0 (k - 1) (1 - x') y⁻¹ - twr 0 (k - 1) (1 - x) y⁻¹
              - ((1 - x') - (1 - x)) * twrx 0 (k - 1) (1 - x) y⁻¹)|
        ≤ 2 * ((((k - 1 : ℕ) : ℝ) + 2 * π) ^ 2 * twU 2 (k - 1) x0 (1 / 2)) * (x' - x) ^ 2
          * (y⁻¹ ^ 2 * Real.exp (-(π * x0 * y⁻¹))) := by
      linarith
    calc y⁻¹ ^ k * |(twr 0 (k - 1) x' y⁻¹ - twr 0 (k - 1) x y⁻¹ - (x' - x) * twrx 0 (k - 1) x y⁻¹)
          - (twr 0 (k - 1) (1 - x') y⁻¹ - twr 0 (k - 1) (1 - x) y⁻¹
              - ((1 - x') - (1 - x)) * twrx 0 (k - 1) (1 - x) y⁻¹)|
        ≤ y⁻¹ ^ k * (2 * ((((k - 1 : ℕ) : ℝ) + 2 * π) ^ 2 * twU 2 (k - 1) x0 (1 / 2)) * (x' - x) ^ 2
          * (y⁻¹ ^ 2 * Real.exp (-(π * x0 * y⁻¹)))) := mul_le_mul_of_nonneg_left h6 hU
      _ = 2 * ((((k - 1 : ℕ) : ℝ) + 2 * π) ^ 2 * twU 2 (k - 1) x0 (1 / 2)) * (x' - x) ^ 2
          * (y⁻¹ ^ (k + 2) * Real.exp (-(π * x0 * y⁻¹))) := by ring
  have hinf : ∀ y : ℝ, 1 ≤ y →
      |lO k x' y - lO k x y - (x' - x) * (-2 * dC (k - 1) x y) - 0|
        ≤ 2 * ((2 * π) ^ 2 * mnS 2 (k - 1) (1 / 2)) * (x' - x) ^ 2 * Real.exp (-(π * y)) := by
    intro y hy
    have hy0 : 0 < y := by linarith
    have h1 := ls_taylor (k - 1) hy0 x x'
    rw [hk1] at h1
    have h2 := mnS_le 2 (k - 1) hy
    have e : lO k x' y - lO k x y - (x' - x) * (-2 * dC (k - 1) x y) - 0
        = -2 * (ls k x' y - ls k x y - (x' - x) * dC (k - 1) x y) := by
      unfold lO
      ring
    rw [e, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
    have h3 : (2 * π) ^ 2 * mnS 2 (k - 1) y * (x' - x) ^ 2
        ≤ (2 * π) ^ 2 * (mnS 2 (k - 1) (1 / 2) * Real.exp (-(π * y))) * (x' - x) ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)) hsq
    have e3 : 2 * ((2 * π) ^ 2 * mnS 2 (k - 1) (1 / 2)) * (x' - x) ^ 2 * Real.exp (-(π * y))
        = 2 * ((2 * π) ^ 2 * (mnS 2 (k - 1) (1 / 2) * Real.exp (-(π * y))) * (x' - x) ^ 2) := by ring
    rw [e3]
    linarith
  have hLB := lb_of_bounds2 (m := k + 2) (by omega : 2 ≤ k) hcont (mul_nonneg (by linarith) hsq)
    (mul_nonneg (by linarith) hsq) hβ hβπ h0 hinf
  have ha : |(-1) ^ ((k - 1) / 2) * (bernoulliFun k x' / k - bernoulliFun k x / k - (x' - x) * bernoulliFun (k - 1) x)|
      ≤ M * (x' - x) ^ 2 := by
    rw [abs_mul, hs1, one_mul]
    exact hM x ⟨hx0'.le, hx1'.le⟩ x' ⟨hx0''.le, hx1''.le⟩
  have hle : 2 * ((((k - 1 : ℕ) : ℝ) + 2 * π) ^ 2 * twU 2 (k - 1) x0 (1 / 2)) * (x' - x) ^ 2
        * ((2 / (π * x0)) ^ (k + 2) * ((k + 2).factorial : ℝ))
        + 2 * ((2 * π) ^ 2 * mnS 2 (k - 1) (1 / 2)) * (x' - x) ^ 2
        + |(-1) ^ ((k - 1) / 2) * (bernoulliFun k x' / k - bernoulliFun k x / k - (x' - x) * bernoulliFun (k - 1) x)|
        + |(0 : ℝ)|
      ≤ (2 * ((((k - 1 : ℕ) : ℝ) + 2 * π) ^ 2 * twU 2 (k - 1) x0 (1 / 2))
          * ((2 / (π * x0)) ^ (k + 2) * ((k + 2).factorial : ℝ)) + 2 * ((2 * π) ^ 2 * mnS 2 (k - 1) (1 / 2)) + M)
        * |x' - x| ^ 2 := by
    rw [abs_zero, sq_abs]
    have e1 : (2 * ((((k - 1 : ℕ) : ℝ) + 2 * π) ^ 2 * twU 2 (k - 1) x0 (1 / 2))
          * ((2 / (π * x0)) ^ (k + 2) * ((k + 2).factorial : ℝ)) + 2 * ((2 * π) ^ 2 * mnS 2 (k - 1) (1 / 2)) + M)
        * (x' - x) ^ 2
        = 2 * ((((k - 1 : ℕ) : ℝ) + 2 * π) ^ 2 * twU 2 (k - 1) x0 (1 / 2)) * (x' - x) ^ 2
          * ((2 / (π * x0)) ^ (k + 2) * ((k + 2).factorial : ℝ))
          + 2 * ((2 * π) ^ 2 * mnS 2 (k - 1) (1 / 2)) * (x' - x) ^ 2 + M * (x' - x) ^ 2 := by ring
    rw [e1]
    linarith
  exact hLB.mono hle

/-- `x ↦ lO k x` is a curve of letters differentiable in size at every `x ∈ (0, 1)`. -/
theorem ldx_lO_x {k : ℕ} (hk : 3 ≤ k) (hp : Odd k) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    LDx x (fun x' => lO k x') (fun y => -2 * dC (k - 1) x y) := by
  have hm : 0 < min x (1 - x) := lt_min hx0 (by linarith)
  have hml := min_le_left x (1 - x)
  have hmr := min_le_right x (1 - x)
  have hxa : min x (1 - x) / 2 ≤ x := by linarith
  have hxb : min x (1 - x) / 2 ≤ 1 - x := by linarith
  have hx0p : 0 < min x (1 - x) / 2 := by linarith
  obtain ⟨E1, κ1, N1, h1⟩ := (isLetter_lO hk hp hx0 hx1).exists_LB
  obtain ⟨E2, h2⟩ := lb_dlO hk hp hx0p hxa hxb
  obtain ⟨E3, hE3, h3⟩ := lb_rem_lO hk hp hx0p hxa hxb
  have hκ1 := h1.rate_pos
  have hκ2 : 0 < π * (min x (1 - x) / 2) / 2 := by
    have := mul_pos Real.pi_pos hx0p
    linarith
  have hκ : 0 < min κ1 (π * (min x (1 - x) / 2) / 2) := lt_min hκ1 hκ2
  have hE1 := h1.nonneg
  have hE2 := h2.nonneg
  refine ⟨min κ1 (π * (min x (1 - x) / 2) / 2), max N1 k, min x (1 - x) / 2, E1 + E2 + E3, hx0p, ?_, ?_, ?_,
    fun s hs => ?_⟩
  · linarith
  · exact ((h1.mono (by linarith)).mono_rate hκ (min_le_left _ _)).mono_deg (le_max_left _ _)
  · exact ((h2.mono (by linarith)).mono_rate hκ (min_le_right _ _)).mono_deg (le_max_right _ _)
  · have hs' := abs_lt.mp hs
    have h := h3 s (by linarith [hs'.1]) (by linarith [hs'.2])
    have hS : 0 ≤ |s - x| ^ 2 := pow_nonneg (abs_nonneg _) 2
    exact ((h.mono (mul_le_mul_of_nonneg_right (by linarith) hS)).mono_rate hκ (min_le_right _ _)).mono_deg
      (le_max_right _ _)

/-- `s ↦ lO k (c s)` is a curve of letters differentiable in size at `t` when `0 < c t < 1`. -/
theorem ldx_lO {k : ℕ} (hk : 3 ≤ k) (hp : Odd k) (c : ℝ) {t : ℝ} (h0 : 0 < c * t) (h1 : c * t < 1) :
    LDx t (fun s => lO k (c * s)) (fun y => c * (-2 * dC (k - 1) (c * t) y)) :=
  (ldx_lO_x hk hp h0 h1).comp_mul

end Tower.C6
