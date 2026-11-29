import Mathlib
import Tower.C6.RegWord
import Tower.C6.GLettersSix

/-!
# The Gram rung, step G5 (part 3): the line letters are letters

On the imaginary axis the Eisenstein letters with characteristic `(0, x)` are real up to a power of `i`:
`E^(k)_(0,x)(iy) = lE k x y = B_k/k - 2 lc_k(x, y)` for even `k` and `E^(k)_(0,x)(iy) = i · lO k x y`,
`lO k x y = -2 ls_k(x, y)`, for odd `k`.  At infinity they tend to `B_k/k` (resp. `0`) like `e^{-πy}`
(`abs_lc_le`, `abs_ls_le`); at `0` the σ-map of step 3 gives `(-1)^⌊k/2⌋ (B_k(x)/k) y^{-k}` plus towers, which are
`O(e^{-π min(x,1-x)/y})` (`hT_le`).  So every line letter with `0 < x < 1` is `IsPP` with a single power `y^{-k}`
at `0` (**`isPP_lE`**, **`isPP_lO`**), the weight-four letter at `x = 0` is `IsPP` through the modularity of `E₄`
(**`isPP_lE_four_zero`**), and all of them are letters.  The Gram letters `P` and `g₄` are combinations of these
(`Pax_eq_lE`, `g4_eq_lE`), hence letters (`isLetter_Pax`, `isLetter_g4`).
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

/-- The real line letter of even weight: `E^(k)_(0,x)(iy) = B_k/k - 2 lc_k(x, y)`. -/
noncomputable def lE (k : ℕ) (x y : ℝ) : ℝ := (bernoulli k : ℝ) / k - 2 * lc k x y

/-- The real line letter of odd weight: `E^(k)_(0,x)(iy) = i · (-2 ls_k(x, y))`. -/
noncomputable def lO (k : ℕ) (x y : ℝ) : ℝ := -2 * ls k x y

theorem continuousOn_lc {k : ℕ} (hk : 1 ≤ k) (x : ℝ) : ContinuousOn (fun y => lc k x y) (Ioi 0) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  exact fun y hy => (hasDerivAt_lc_y j x hy).continuousAt.continuousWithinAt

theorem continuousOn_ls {k : ℕ} (hk : 1 ≤ k) (x : ℝ) : ContinuousOn (fun y => ls k x y) (Ioi 0) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  exact fun y hy => (hasDerivAt_ls_y j x hy).continuousAt.continuousWithinAt

/-! ### Bounds at infinity -/

/-- `e^{-2π(m+1)(n+1)y} ≤ e^{-π(m+1)(n+1)} e^{-πy}` for `y ≥ 1`. -/
theorem ew_le_half {y : ℝ} (hy : 1 ≤ y) (p : ℕ × ℕ) : ew y p ≤ ew (1 / 2) p * Real.exp (-(π * y)) := by
  unfold ew
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hm : (0 : ℝ) ≤ (p.1 : ℝ) := Nat.cast_nonneg _
  have hn : (0 : ℝ) ≤ (p.2 : ℝ) := Nat.cast_nonneg _
  have hpi := Real.pi_pos
  have ha : 1 ≤ ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) := by nlinarith
  have h1 : 0 ≤ π * ((((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) - 1) * (y - 1)) :=
    mul_nonneg hpi.le (mul_nonneg (by linarith) (by linarith))
  have h2 : 0 ≤ π * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) * y - 1) :=
    mul_nonneg hpi.le (by nlinarith)
  nlinarith [h1, h2]

/-- `Σ_{m,n ≥ 1} n^{k-1} e^{-πmn}`. -/
noncomputable def lcA (k : ℕ) : ℝ := ∑' p : ℕ × ℕ, ((p.2 : ℝ) + 1) ^ (k - 1) * ew (1 / 2) p

theorem lcA_nonneg (k : ℕ) : 0 ≤ lcA k :=
  tsum_nonneg (fun p => mul_nonneg (by positivity) (ew_pos _ p).le)

theorem summable_absTerm (k : ℕ) {y : ℝ} (hy : 0 < y) :
    Summable fun p : ℕ × ℕ => ((p.2 : ℝ) + 1) ^ (k - 1) * ew y p :=
  (summable_mn 0 (k - 1) hy).congr (fun p => by simp)

theorem tsum_absTerm_le (k : ℕ) {y : ℝ} (hy : 1 ≤ y) :
    ∑' p : ℕ × ℕ, ((p.2 : ℝ) + 1) ^ (k - 1) * ew y p ≤ lcA k * Real.exp (-(π * y)) := by
  have hs1 := summable_absTerm k (by linarith : (0 : ℝ) < y)
  have hs2 := summable_absTerm k (by norm_num : (0 : ℝ) < 1 / 2)
  rw [lcA, ← tsum_mul_right]
  refine hs1.tsum_le_tsum (fun p => ?_) (hs2.mul_right _)
  calc ((p.2 : ℝ) + 1) ^ (k - 1) * ew y p
      ≤ ((p.2 : ℝ) + 1) ^ (k - 1) * (ew (1 / 2) p * Real.exp (-(π * y))) :=
        mul_le_mul_of_nonneg_left (ew_le_half hy p) (by positivity)
    _ = ((p.2 : ℝ) + 1) ^ (k - 1) * ew (1 / 2) p * Real.exp (-(π * y)) := by ring

theorem abs_lc_le (k : ℕ) (x : ℝ) {y : ℝ} (hy : 1 ≤ y) : |lc k x y| ≤ lcA k * Real.exp (-(π * y)) := by
  have hy0 : 0 < y := by linarith
  have hs1 := summable_absTerm k hy0
  have hb : ∀ p : ℕ × ℕ, ‖((p.2 : ℝ) + 1) ^ (k - 1) * Real.cos (2 * π * ((p.1 : ℝ) + 1) * x) * ew y p‖
      ≤ ((p.2 : ℝ) + 1) ^ (k - 1) * ew y p := by
    intro p
    rw [Real.norm_eq_abs]
    have h := abs_term_le (c := 1) (A := ((p.2 : ℝ) + 1) ^ (k - 1)) zero_le_one (by positivity)
      (Real.abs_cos_le_one (2 * π * ((p.1 : ℝ) + 1) * x)) (ew_pos y p).le
    calc |((p.2 : ℝ) + 1) ^ (k - 1) * Real.cos (2 * π * ((p.1 : ℝ) + 1) * x) * ew y p|
        = |1 * ((p.2 : ℝ) + 1) ^ (k - 1) * Real.cos (2 * π * ((p.1 : ℝ) + 1) * x) * ew y p| := by
          rw [one_mul]
      _ ≤ 1 * ((p.2 : ℝ) + 1) ^ (k - 1) * ew y p := h
      _ = ((p.2 : ℝ) + 1) ^ (k - 1) * ew y p := by ring
  have hsn : Summable fun p : ℕ × ℕ =>
      ‖((p.2 : ℝ) + 1) ^ (k - 1) * Real.cos (2 * π * ((p.1 : ℝ) + 1) * x) * ew y p‖ :=
    hs1.of_nonneg_of_le (fun p => norm_nonneg _) hb
  unfold lc
  rw [← Real.norm_eq_abs]
  exact ((norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum hb hs1)).trans (tsum_absTerm_le k hy)

theorem abs_ls_le (k : ℕ) (x : ℝ) {y : ℝ} (hy : 1 ≤ y) : |ls k x y| ≤ lcA k * Real.exp (-(π * y)) := by
  have hy0 : 0 < y := by linarith
  have hs1 := summable_absTerm k hy0
  have hb : ∀ p : ℕ × ℕ, ‖((p.2 : ℝ) + 1) ^ (k - 1) * Real.sin (2 * π * ((p.1 : ℝ) + 1) * x) * ew y p‖
      ≤ ((p.2 : ℝ) + 1) ^ (k - 1) * ew y p := by
    intro p
    rw [Real.norm_eq_abs]
    have h := abs_term_le (c := 1) (A := ((p.2 : ℝ) + 1) ^ (k - 1)) zero_le_one (by positivity)
      (Real.abs_sin_le_one (2 * π * ((p.1 : ℝ) + 1) * x)) (ew_pos y p).le
    calc |((p.2 : ℝ) + 1) ^ (k - 1) * Real.sin (2 * π * ((p.1 : ℝ) + 1) * x) * ew y p|
        = |1 * ((p.2 : ℝ) + 1) ^ (k - 1) * Real.sin (2 * π * ((p.1 : ℝ) + 1) * x) * ew y p| := by
          rw [one_mul]
      _ ≤ 1 * ((p.2 : ℝ) + 1) ^ (k - 1) * ew y p := h
      _ = ((p.2 : ℝ) + 1) ^ (k - 1) * ew y p := by ring
  have hsn : Summable fun p : ℕ × ℕ =>
      ‖((p.2 : ℝ) + 1) ^ (k - 1) * Real.sin (2 * π * ((p.1 : ℝ) + 1) * x) * ew y p‖ :=
    hs1.of_nonneg_of_le (fun p => norm_nonneg _) hb
  unfold ls
  rw [← Real.norm_eq_abs]
  exact ((norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum hb hs1)).trans (tsum_absTerm_le k hy)

/-! ### The towers -/

theorem hT_nonneg (k : ℕ) {x : ℝ} (hx0 : 0 < x) (Y : ℝ) : 0 ≤ hT k x Y := by
  unfold hT
  exact tsum_nonneg (fun p => mul_nonneg (pow_nonneg (by positivity) _) (Real.exp_pos _).le)

/-- `hT_k(x, Y) ≤ hT_k(x, 1/2) e^{-πxY}` for `Y ≥ 1`. -/
theorem hT_le (k : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) {Y : ℝ} (hY : 1 ≤ Y) :
    hT k x Y ≤ hT k x (1 / 2) * Real.exp (-(π * x * Y)) := by
  have hY0 : 0 < Y := by linarith
  have hs1 := summable_hT_term k hx0 hx1 hY0
  have hs2 := summable_hT_term k hx0 hx1 (by norm_num : (0 : ℝ) < 1 / 2)
  unfold hT
  rw [← tsum_mul_right]
  refine hs1.tsum_le_tsum (fun p => ?_) (hs2.mul_right _)
  have hm : (0 : ℝ) ≤ (p.1 : ℝ) := Nat.cast_nonneg _
  have hJ : (0 : ℝ) ≤ (p.2 : ℝ) := Nat.cast_nonneg _
  have hpi := Real.pi_pos
  have hb : x ≤ ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x) := by nlinarith
  have he : Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x) * Y))
      ≤ Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x) * (1 / 2))) * Real.exp (-(π * x * Y)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h1 : 0 ≤ π * ((((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x)) * (Y - 1)) :=
      mul_nonneg hpi.le (mul_nonneg (by positivity) (by linarith))
    have h2 : 0 ≤ π * (Y * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x) - x)) :=
      mul_nonneg hpi.le (mul_nonneg hY0.le (by linarith))
    nlinarith [h1, h2]
  have hp : 0 ≤ ((p.2 : ℝ) + x) ^ (k - 1) := pow_nonneg (by positivity) _
  calc ((p.2 : ℝ) + x) ^ (k - 1) * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x) * Y))
      ≤ ((p.2 : ℝ) + x) ^ (k - 1) * (Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x) * (1 / 2)))
          * Real.exp (-(π * x * Y))) := mul_le_mul_of_nonneg_left he hp
    _ = ((p.2 : ℝ) + x) ^ (k - 1) * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x) * (1 / 2)))
          * Real.exp (-(π * x * Y)) := by ring

/-! ### Pure-power expansions -/

/-- A single power `a y^{-k}` at `0` with a remainder `c y^{-k} e^{-β/y}`, and a constant `b` at infinity with a
remainder `d e^{-πy}`, give `IsPP f (C a X^k) (C b)`. -/
theorem isPP_of_bounds {f : ℝ → ℝ} {a b c d β : ℝ} {k : ℕ} (hc : ContinuousOn f (Ioi 0)) (hc0 : 0 ≤ c)
    (hd0 : 0 ≤ d) (hβ : 0 < β) (hβπ : β ≤ π)
    (h0 : ∀ y, 0 < y → y ≤ 1 → |f y - a * y⁻¹ ^ k| ≤ c * (y⁻¹ ^ k * Real.exp (-(β * y⁻¹))))
    (hinf : ∀ y, 1 ≤ y → |f y - b| ≤ d * Real.exp (-(π * y))) :
    IsPP f (Polynomial.C a * Polynomial.X ^ k) (Polynomial.C b) := by
  have hK : 0 ≤ c * ((2 / β) ^ k * k.factorial) + d := by positivity
  refine ⟨hc, c * ((2 / β) ^ k * k.factorial) + d, β / 2, hK, half_pos hβ, fun y hy hy1 => ?_, fun y hy => ?_⟩
  · have hu : 0 ≤ y⁻¹ := (inv_pos.mpr hy).le
    have hp := pow_mul_exp_neg_le k hβ hu
    have e : Real.exp (-(β / 2 * y⁻¹)) = Real.exp (-(β / 2 / y)) := by rw [div_eq_mul_inv (β / 2) y]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have h1 := h0 y hy hy1
    have h2 : c * (y⁻¹ ^ k * Real.exp (-(β * y⁻¹)))
        ≤ c * ((2 / β) ^ k * k.factorial * Real.exp (-(β / 2 * y⁻¹))) :=
      mul_le_mul_of_nonneg_left hp hc0
    rw [e] at h2
    have hE := (Real.exp_pos (-(β / 2 / y))).le
    have h3 : c * ((2 / β) ^ k * k.factorial * Real.exp (-(β / 2 / y)))
        = c * ((2 / β) ^ k * k.factorial) * Real.exp (-(β / 2 / y)) := by ring
    have h4 : (c * ((2 / β) ^ k * k.factorial) + d) * Real.exp (-(β / 2 / y))
        = c * ((2 / β) ^ k * k.factorial) * Real.exp (-(β / 2 / y)) + d * Real.exp (-(β / 2 / y)) := by ring
    have h5 : 0 ≤ d * Real.exp (-(β / 2 / y)) := mul_nonneg hd0 hE
    linarith
  · have hy0 : 0 ≤ y := by linarith
    rw [Polynomial.eval_C]
    have h1 := hinf y hy
    have e1 : Real.exp (-(π * y)) ≤ Real.exp (-(β / 2 * y)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) hy0))
    have hE := (Real.exp_pos (-(β / 2 * y))).le
    have h2 : d * Real.exp (-(π * y)) ≤ d * Real.exp (-(β / 2 * y)) := mul_le_mul_of_nonneg_left e1 hd0
    have h3 : (c * ((2 / β) ^ k * k.factorial) + d) * Real.exp (-(β / 2 * y))
        = c * ((2 / β) ^ k * k.factorial) * Real.exp (-(β / 2 * y)) + d * Real.exp (-(β / 2 * y)) := by ring
    have h4 : 0 ≤ c * ((2 / β) ^ k * k.factorial) * Real.exp (-(β / 2 * y)) := by positivity
    linarith

theorem isLetter_of_isPP_mono {f : ℝ → ℝ} {a b : ℝ} {k : ℕ} (hk : 2 ≤ k)
    (h : IsPP f (Polynomial.C a * Polynomial.X ^ k) (Polynomial.C b)) : IsLetter f := by
  refine ⟨_, _, h, ?_, ?_⟩
  · rw [Polynomial.coeff_C_mul_X_pow]
    exact if_neg (by omega)
  · rw [Polynomial.coeff_C_mul_X_pow]
    exact if_neg (by omega)

/-- The remainder of the σ-map is controlled by the towers at `1/y`. -/
theorem tower_rem_le {k : ℕ} {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) :
    hT k x (1 / y) + hT k (1 - x) (1 / y)
      ≤ (hT k x (1 / 2) + hT k (1 - x) (1 / 2)) * Real.exp (-(π * min x (1 - x) * y⁻¹)) := by
  have hu : 1 ≤ 1 / y := by
    rw [one_div]
    exact (one_le_inv₀ hy).mpr hy1
  have hx2 : 0 < 1 - x := by linarith
  have h1 := hT_le k hx0 hx1.le hu
  have h2 := hT_le k hx2 (by linarith) hu
  have hu0 : 0 ≤ y⁻¹ := (inv_pos.mpr hy).le
  have e1 : Real.exp (-(π * x * (1 / y))) ≤ Real.exp (-(π * min x (1 - x) * y⁻¹)) := by
    apply Real.exp_le_exp.mpr
    rw [one_div]
    have : π * min x (1 - x) ≤ π * x := mul_le_mul_of_nonneg_left (min_le_left _ _) Real.pi_pos.le
    exact neg_le_neg (mul_le_mul_of_nonneg_right this hu0)
  have e2 : Real.exp (-(π * (1 - x) * (1 / y))) ≤ Real.exp (-(π * min x (1 - x) * y⁻¹)) := by
    apply Real.exp_le_exp.mpr
    rw [one_div]
    have : π * min x (1 - x) ≤ π * (1 - x) := mul_le_mul_of_nonneg_left (min_le_right _ _) Real.pi_pos.le
    exact neg_le_neg (mul_le_mul_of_nonneg_right this hu0)
  have g1 := h1.trans (mul_le_mul_of_nonneg_left e1 (hT_nonneg k hx0 _))
  have g2 := h2.trans (mul_le_mul_of_nonneg_left e2 (hT_nonneg k hx2 _))
  have e3 : (hT k x (1 / 2) + hT k (1 - x) (1 / 2)) * Real.exp (-(π * min x (1 - x) * y⁻¹))
      = hT k x (1 / 2) * Real.exp (-(π * min x (1 - x) * y⁻¹))
        + hT k (1 - x) (1 / 2) * Real.exp (-(π * min x (1 - x) * y⁻¹)) := by ring
  linarith

theorem isPP_lE {k : ℕ} (hk : 2 ≤ k) (he : Even k) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    IsPP (lE k x) (Polynomial.C ((-1) ^ (k / 2) * (bernoulliFun k x / k)) * Polynomial.X ^ k)
      (Polynomial.C ((bernoulli k : ℝ) / k)) := by
  have hm : 0 < min x (1 - x) := lt_min hx0 (by linarith)
  have hm1 : min x (1 - x) ≤ 1 := (min_le_left _ _).trans hx1.le
  have hβ0 : 0 < π * min x (1 - x) := mul_pos Real.pi_pos hm
  have hβπ : π * min x (1 - x) ≤ π := by
    have := mul_le_mul_of_nonneg_left hm1 Real.pi_pos.le
    linarith
  have hc0 : 0 ≤ hT k x (1 / 2) + hT k (1 - x) (1 / 2) :=
    add_nonneg (hT_nonneg k hx0 _) (hT_nonneg k (by linarith) _)
  have hcont : ContinuousOn (lE k x) (Ioi 0) := by
    show ContinuousOn (fun y => (bernoulli k : ℝ) / k - 2 * lc k x y) (Ioi 0)
    exact continuousOn_const.sub (continuousOn_const.mul (continuousOn_lc (by omega) x))
  refine isPP_of_bounds (c := hT k x (1 / 2) + hT k (1 - x) (1 / 2)) (d := 2 * lcA k) hcont hc0
    (mul_nonneg zero_le_two (lcA_nonneg k)) hβ0 hβπ (fun y hy hy1 => ?_) (fun y hy => ?_)
  · have hs := sigma_map_even_two_le hk he hx0 hx1 hy
    have key : lE k x y - (-1) ^ (k / 2) * (bernoulliFun k x / k) * y⁻¹ ^ k
        = -((-1) ^ (k / 2) * y⁻¹ ^ k * (hT k x (1 / y) + hT k (1 - x) (1 / y))) := by
      unfold lE
      rw [hs, div_eq_mul_inv ((-1 : ℝ) ^ (k / 2)) (y ^ k), ← inv_pow]
      ring
    have hs1 : |((-1 : ℝ) ^ (k / 2))| = 1 := by simp
    have hU : 0 ≤ y⁻¹ ^ k := pow_nonneg (inv_pos.mpr hy).le k
    have hT0 : 0 ≤ hT k x (1 / y) + hT k (1 - x) (1 / y) :=
      add_nonneg (hT_nonneg k hx0 _) (hT_nonneg k (by linarith) _)
    rw [key, abs_neg, abs_mul, abs_mul, hs1, one_mul, abs_of_nonneg hU, abs_of_nonneg hT0]
    calc y⁻¹ ^ k * (hT k x (1 / y) + hT k (1 - x) (1 / y))
        ≤ y⁻¹ ^ k * ((hT k x (1 / 2) + hT k (1 - x) (1 / 2)) * Real.exp (-(π * min x (1 - x) * y⁻¹))) :=
          mul_le_mul_of_nonneg_left (tower_rem_le hx0 hx1 hy hy1) hU
      _ = (hT k x (1 / 2) + hT k (1 - x) (1 / 2)) * (y⁻¹ ^ k * Real.exp (-(π * min x (1 - x) * y⁻¹))) := by
          ring
  · have h := abs_lc_le k x hy
    show |(bernoulli k : ℝ) / k - 2 * lc k x y - (bernoulli k : ℝ) / k| ≤ 2 * lcA k * Real.exp (-(π * y))
    rw [show (bernoulli k : ℝ) / k - 2 * lc k x y - (bernoulli k : ℝ) / k = -2 * lc k x y by ring, abs_mul,
      show |(-2 : ℝ)| = 2 by norm_num]
    linarith

theorem isPP_lO {k : ℕ} (hk : 3 ≤ k) (ho : Odd k) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    IsPP (lO k x) (Polynomial.C ((-1) ^ ((k - 1) / 2) * (bernoulliFun k x / k)) * Polynomial.X ^ k)
      (Polynomial.C 0) := by
  have hm : 0 < min x (1 - x) := lt_min hx0 (by linarith)
  have hm1 : min x (1 - x) ≤ 1 := (min_le_left _ _).trans hx1.le
  have hβ0 : 0 < π * min x (1 - x) := mul_pos Real.pi_pos hm
  have hβπ : π * min x (1 - x) ≤ π := by
    have := mul_le_mul_of_nonneg_left hm1 Real.pi_pos.le
    linarith
  have hc0 : 0 ≤ hT k x (1 / 2) + hT k (1 - x) (1 / 2) :=
    add_nonneg (hT_nonneg k hx0 _) (hT_nonneg k (by linarith) _)
  have hcont : ContinuousOn (lO k x) (Ioi 0) := by
    show ContinuousOn (fun y => -2 * ls k x y) (Ioi 0)
    exact continuousOn_const.mul (continuousOn_ls (by omega) x)
  refine isPP_of_bounds (c := hT k x (1 / 2) + hT k (1 - x) (1 / 2)) (d := 2 * lcA k) hcont hc0
    (mul_nonneg zero_le_two (lcA_nonneg k)) hβ0 hβπ (fun y hy hy1 => ?_) (fun y hy => ?_)
  · have hs := sigma_map_odd hk ho hx0 hx1 hy
    have key : lO k x y - (-1) ^ ((k - 1) / 2) * (bernoulliFun k x / k) * y⁻¹ ^ k
        = (-1) ^ ((k - 1) / 2) * y⁻¹ ^ k * (hT k (1 - x) (1 / y) - hT k x (1 / y)) := by
      unfold lO
      rw [hs, div_eq_mul_inv ((-1 : ℝ) ^ ((k - 1) / 2)) (y ^ k), ← inv_pow]
      ring
    have hs1 : |((-1 : ℝ) ^ ((k - 1) / 2))| = 1 := by simp
    have hU : 0 ≤ y⁻¹ ^ k := pow_nonneg (inv_pos.mpr hy).le k
    have hn1 := hT_nonneg k hx0 (1 / y)
    have hn2 := hT_nonneg k (by linarith : 0 < 1 - x) (1 / y)
    have hd : |hT k (1 - x) (1 / y) - hT k x (1 / y)| ≤ hT k x (1 / y) + hT k (1 - x) (1 / y) :=
      abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    rw [key, abs_mul, abs_mul, hs1, one_mul, abs_of_nonneg hU]
    calc y⁻¹ ^ k * |hT k (1 - x) (1 / y) - hT k x (1 / y)|
        ≤ y⁻¹ ^ k * (hT k x (1 / y) + hT k (1 - x) (1 / y)) := mul_le_mul_of_nonneg_left hd hU
      _ ≤ y⁻¹ ^ k * ((hT k x (1 / 2) + hT k (1 - x) (1 / 2)) * Real.exp (-(π * min x (1 - x) * y⁻¹))) :=
          mul_le_mul_of_nonneg_left (tower_rem_le hx0 hx1 hy hy1) hU
      _ = (hT k x (1 / 2) + hT k (1 - x) (1 / 2)) * (y⁻¹ ^ k * Real.exp (-(π * min x (1 - x) * y⁻¹))) := by
          ring
  · have h := abs_ls_le k x hy
    show |-2 * ls k x y - 0| ≤ 2 * lcA k * Real.exp (-(π * y))
    rw [sub_zero, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
    linarith

theorem bernoulli_four_div : (bernoulli 4 : ℝ) / (4 : ℕ) = -1 / 120 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_four]
  norm_num

theorem bernoulli_two_div : (bernoulli 2 : ℝ) / (2 : ℕ) = 1 / 12 := by
  rw [bernoulli_two]
  norm_num

theorem isPP_lE_four_zero :
    IsPP (lE 4 0) (Polynomial.C (-1 / 120) * Polynomial.X ^ 4) (Polynomial.C (-1 / 120)) := by
  have hcont : ContinuousOn (lE 4 0) (Ioi 0) := by
    show ContinuousOn (fun y => (bernoulli 4 : ℝ) / (4 : ℕ) - 2 * lc 4 0 y) (Ioi 0)
    exact continuousOn_const.sub (continuousOn_const.mul (continuousOn_lc (by norm_num) 0))
  refine isPP_of_bounds (c := 2 * lcA 4) (d := 2 * lcA 4) (β := π) hcont
    (mul_nonneg zero_le_two (lcA_nonneg 4)) (mul_nonneg zero_le_two (lcA_nonneg 4)) Real.pi_pos le_rfl
    (fun y hy hy1 => ?_) (fun y hy => ?_)
  · have hu : 1 ≤ y⁻¹ := (one_le_inv₀ hy).mpr hy1
    have h1 := RV6.E4im_inv (one_div_pos.mpr hy)
    rw [one_div_one_div, one_div] at h1
    have h2 := E4im_eq_lc hy
    have h3 := E4im_eq_lc (inv_pos.mpr hy)
    have key : lE 4 0 y - (-1 / 120) * y⁻¹ ^ 4 = -2 * y⁻¹ ^ 4 * lc 4 0 y⁻¹ := by
      unfold lE
      rw [bernoulli_four_div]
      linear_combination (1 / 120) * h2 - (1 / 120) * h1 - (y⁻¹ ^ 4 / 120) * h3
    have h4 := abs_lc_le 4 0 hu
    have hU : 0 ≤ y⁻¹ ^ 4 := pow_nonneg (inv_pos.mpr hy).le 4
    rw [key, abs_mul, abs_mul, show |(-2 : ℝ)| = 2 by norm_num, abs_of_nonneg hU]
    calc 2 * y⁻¹ ^ 4 * |lc 4 0 y⁻¹| ≤ 2 * y⁻¹ ^ 4 * (lcA 4 * Real.exp (-(π * y⁻¹))) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = 2 * lcA 4 * (y⁻¹ ^ 4 * Real.exp (-(π * y⁻¹))) := by ring
  · have h := abs_lc_le 4 0 hy
    show |(bernoulli 4 : ℝ) / (4 : ℕ) - 2 * lc 4 0 y - -1 / 120| ≤ 2 * lcA 4 * Real.exp (-(π * y))
    rw [bernoulli_four_div, show (-1 / 120 : ℝ) - 2 * lc 4 0 y - -1 / 120 = -2 * lc 4 0 y by ring, abs_mul,
      show |(-2 : ℝ)| = 2 by norm_num]
    linarith

theorem isLetter_lE {k : ℕ} (hk : 2 ≤ k) (he : Even k) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    IsLetter (lE k x) :=
  isLetter_of_isPP_mono hk (isPP_lE hk he hx0 hx1)

theorem isLetter_lO {k : ℕ} (hk : 3 ≤ k) (ho : Odd k) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    IsLetter (lO k x) :=
  isLetter_of_isPP_mono (by omega) (isPP_lO hk ho hx0 hx1)

theorem isLetter_lE_four_zero : IsLetter (lE 4 0) :=
  isLetter_of_isPP_mono (by norm_num) isPP_lE_four_zero

/-! ### The Gram letters -/

theorem Pax_eq_lE {y : ℝ} (hy : 0 < y) : RV6.Pax y = 24 * (lE 2 (1 / 6) y + lE 2 (1 / 2) y) := by
  rw [Pax_eq_lc hy]
  unfold lE
  rw [bernoulli_two_div]
  ring

theorem g4_eq_lE {y : ℝ} (hy : 0 < y) :
    RV6.g4 y = -48 * lE 4 (1 / 6) y + 48 * lE 4 (1 / 3) y - 16 * lE 4 (1 / 2) y + 16 * lE 4 0 y := by
  rw [g4_eq_lc hy]
  unfold lE
  rw [bernoulli_four_div]
  ring

theorem isLetter_Pax : IsLetter RV6.Pax := by
  have h1 := isLetter_lE (k := 2) le_rfl even_two (x := 1 / 6) (by norm_num) (by norm_num)
  have h2 := isLetter_lE (k := 2) le_rfl even_two (x := 1 / 2) (by norm_num) (by norm_num)
  exact ((h1.add h2).const_mul 24).congr (fun y hy => (Pax_eq_lE hy).symm)

theorem isLetter_g4 : IsLetter RV6.g4 := by
  have he4 : Even 4 := ⟨2, rfl⟩
  have h1 := isLetter_lE (k := 4) (by norm_num) he4 (x := 1 / 6) (by norm_num) (by norm_num)
  have h2 := isLetter_lE (k := 4) (by norm_num) he4 (x := 1 / 3) (by norm_num) (by norm_num)
  have h3 := isLetter_lE (k := 4) (by norm_num) he4 (x := 1 / 2) (by norm_num) (by norm_num)
  have h4 := isLetter_lE_four_zero
  exact ((((h1.const_mul (-48)).add (h2.const_mul 48)).add (h3.const_mul (-16))).add (h4.const_mul 16)).congr
    (fun y hy => by rw [g4_eq_lE hy]; ring)

end Tower.C6
