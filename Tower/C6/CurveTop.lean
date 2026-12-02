import Mathlib
import Tower.C6.RegDeriv

/-!
# The Gram rung, step 7 (part 3): second-order Taylor bounds for the line letters at infinity

`taylor2`: `|f(x₂) - f(x₁) - (x₂ - x₁) f'(x₁)| ≤ M (x₂ - x₁)²` when `|f''| ≤ M` between the points.  Applied termwise to the
double series: `|lc_{k+1}(x₂, y) - lc_{k+1}(x₁, y) - (x₂ - x₁) dS_k(x₁, y)| ≤ (2π)² S_{2,k}(y) (x₂ - x₁)²` (`lc_taylor`), the same
for `ls` with `dC` (`ls_taylor`), where `S_{a,b}(y) = Σ m^a n^b e^{-2πmny}` (`mnS`) is at most `S_{a,b}(1/2) e^{-πy}` for
`y ≥ 1` (`mnS_le`); and `|dS_k|, |dC_k| ≤ 2π S_{1,k}` (`abs_dS_le`, `abs_dC_le`).
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

/-- A second-order Taylor bound. -/
theorem taylor2 {f f' f'' : ℝ → ℝ} {M lo hi x1 x2 : ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (f'' x) x) (hM : ∀ x ∈ Icc lo hi, |f'' x| ≤ M) (h1 : x1 ∈ Icc lo hi)
    (h2 : x2 ∈ Icc lo hi) : |f x2 - f x1 - (x2 - x1) * f' x1| ≤ M * (x2 - x1) ^ 2 := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x1 h1)
  have hlip : ∀ x ∈ Icc lo hi, |f' x - f' x1| ≤ M * |x - x1| := by
    intro x hx
    have h := (convex_Icc lo hi).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ => (hf' z).hasDerivWithinAt) (fun z hz => (Real.norm_eq_abs _).le.trans (hM z hz)) h1 hx
    simpa only [Real.norm_eq_abs] using h
  have hg : ∀ x, HasDerivAt (fun z => f z - (z - x1) * f' x1) (f' x - f' x1) x := by
    intro x
    have h0 : HasDerivAt (fun z : ℝ => z - x1) 1 x := by simpa using (hasDerivAt_id x).sub_const x1
    have h3 : HasDerivAt (fun z : ℝ => (z - x1) * f' x1) (1 * f' x1) x := h0.mul_const (f' x1)
    rw [one_mul] at h3
    exact (hf x).fun_sub h3
  have hsub : uIcc x1 x2 ⊆ Icc lo hi := uIcc_subset_Icc h1 h2
  have hb : ∀ x ∈ uIcc x1 x2, ‖f' x - f' x1‖ ≤ M * |x2 - x1| := by
    intro x hx
    rw [Real.norm_eq_abs]
    exact (hlip x (hsub hx)).trans (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hx) hM0)
  have h := (convex_uIcc x1 x2).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (hg z).hasDerivWithinAt) hb left_mem_uIcc right_mem_uIcc
  have h' : |f x2 - (x2 - x1) * f' x1 - (f x1 - (x1 - x1) * f' x1)| ≤ M * |x2 - x1| * |x2 - x1| := by
    simpa only [Real.norm_eq_abs] using h
  have e : f x2 - (x2 - x1) * f' x1 - (f x1 - (x1 - x1) * f' x1) = f x2 - f x1 - (x2 - x1) * f' x1 := by
    ring
  have e2 : M * |x2 - x1| * |x2 - x1| = M * (x2 - x1) ^ 2 := by
    rw [mul_assoc, abs_mul_abs_self]
    ring
  rw [e, e2] at h'
  exact h'

theorem cos_taylor (a x1 x2 : ℝ) :
    |Real.cos (a * x2) - Real.cos (a * x1) - (x2 - x1) * (-a * Real.sin (a * x1))| ≤ a ^ 2 * (x2 - x1) ^ 2 := by
  have hl : ∀ x : ℝ, HasDerivAt (fun x : ℝ => a * x) a x := fun x => by
    simpa using (hasDerivAt_id x).const_mul a
  refine taylor2 (f := fun x => Real.cos (a * x)) (f' := fun x => -a * Real.sin (a * x))
    (f'' := fun x => -a * (Real.cos (a * x) * a)) (lo := min x1 x2) (hi := max x1 x2)
    (fun x => (hl x).cos.congr_deriv (by beta_reduce; ring)) (fun x => (hl x).sin.const_mul (-a)) (fun x _ => ?_)
    ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
  show |-a * (Real.cos (a * x) * a)| ≤ a ^ 2
  have e : -a * (Real.cos (a * x) * a) = -(a ^ 2) * Real.cos (a * x) := by ring
  rw [e, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg a)]
  exact mul_le_of_le_one_right (sq_nonneg a) (Real.abs_cos_le_one _)

theorem sin_taylor (a x1 x2 : ℝ) :
    |Real.sin (a * x2) - Real.sin (a * x1) - (x2 - x1) * (a * Real.cos (a * x1))| ≤ a ^ 2 * (x2 - x1) ^ 2 := by
  have hl : ∀ x : ℝ, HasDerivAt (fun x : ℝ => a * x) a x := fun x => by
    simpa using (hasDerivAt_id x).const_mul a
  refine taylor2 (f := fun x => Real.sin (a * x)) (f' := fun x => a * Real.cos (a * x))
    (f'' := fun x => a * (-Real.sin (a * x) * a)) (lo := min x1 x2) (hi := max x1 x2)
    (fun x => (hl x).sin.congr_deriv (by beta_reduce; ring)) (fun x => (hl x).cos.const_mul a) (fun x _ => ?_)
    ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
  show |a * (-Real.sin (a * x) * a)| ≤ a ^ 2
  have e : a * (-Real.sin (a * x) * a) = -(a ^ 2) * Real.sin (a * x) := by ring
  rw [e, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg a)]
  exact mul_le_of_le_one_right (sq_nonneg a) (Real.abs_sin_le_one _)

/-! ### The majorant series -/

/-- `S_{a,b}(y) = Σ_{m,n ≥ 1} m^a n^b e^{-2πmny}`. -/
noncomputable def mnS (a b : ℕ) (y : ℝ) : ℝ :=
  ∑' p : ℕ × ℕ, ((p.1 : ℝ) + 1) ^ a * ((p.2 : ℝ) + 1) ^ b * ew y p

theorem mnS_nonneg (a b : ℕ) (y : ℝ) : 0 ≤ mnS a b y :=
  tsum_nonneg (fun p => mul_nonneg (by positivity) (ew_pos y p).le)

theorem mnS_le (a b : ℕ) {y : ℝ} (hy : 1 ≤ y) : mnS a b y ≤ mnS a b (1 / 2) * Real.exp (-(π * y)) := by
  have hs1 := summable_mn a b (by linarith : (0 : ℝ) < y)
  have hs2 := summable_mn a b (by norm_num : (0 : ℝ) < 1 / 2)
  unfold mnS
  rw [← tsum_mul_right]
  refine hs1.tsum_le_tsum (fun p => ?_) (hs2.mul_right _)
  calc ((p.1 : ℝ) + 1) ^ a * ((p.2 : ℝ) + 1) ^ b * ew y p
      ≤ ((p.1 : ℝ) + 1) ^ a * ((p.2 : ℝ) + 1) ^ b * (ew (1 / 2) p * Real.exp (-(π * y))) :=
        mul_le_mul_of_nonneg_left (ew_le_half hy p) (by positivity)
    _ = ((p.1 : ℝ) + 1) ^ a * ((p.2 : ℝ) + 1) ^ b * ew (1 / 2) p * Real.exp (-(π * y)) := by ring

theorem dS_term_le (k : ℕ) (x y : ℝ) (p : ℕ × ℕ) :
    ‖-(2 * π) * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ^ k) * Real.sin (2 * π * ((p.1 : ℝ) + 1) * x) * ew y p‖
      ≤ 2 * π * (((p.1 : ℝ) + 1) ^ 1 * ((p.2 : ℝ) + 1) ^ k * ew y p) := by
  rw [Real.norm_eq_abs, neg_mul, neg_mul, neg_mul, abs_neg, pow_one]
  have h := abs_term_le (c := 2 * π) (A := ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ^ k) (by positivity)
    (by positivity) (Real.abs_sin_le_one (2 * π * ((p.1 : ℝ) + 1) * x)) (ew_pos y p).le
  calc |2 * π * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ^ k) * Real.sin (2 * π * ((p.1 : ℝ) + 1) * x) * ew y p|
      ≤ 2 * π * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ^ k) * ew y p := h
    _ = 2 * π * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ^ k * ew y p) := by ring

theorem dC_term_le (k : ℕ) (x y : ℝ) (p : ℕ × ℕ) :
    ‖2 * π * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ^ k) * Real.cos (2 * π * ((p.1 : ℝ) + 1) * x) * ew y p‖
      ≤ 2 * π * (((p.1 : ℝ) + 1) ^ 1 * ((p.2 : ℝ) + 1) ^ k * ew y p) := by
  rw [Real.norm_eq_abs, pow_one]
  have h := abs_term_le (c := 2 * π) (A := ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ^ k) (by positivity)
    (by positivity) (Real.abs_cos_le_one (2 * π * ((p.1 : ℝ) + 1) * x)) (ew_pos y p).le
  calc |2 * π * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ^ k) * Real.cos (2 * π * ((p.1 : ℝ) + 1) * x) * ew y p|
      ≤ 2 * π * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ^ k) * ew y p := h
    _ = 2 * π * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ^ k * ew y p) := by ring

theorem summable_dS_term (k : ℕ) {y : ℝ} (hy : 0 < y) (x : ℝ) : Summable fun p : ℕ × ℕ =>
    -(2 * π) * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ^ k) * Real.sin (2 * π * ((p.1 : ℝ) + 1) * x) * ew y p :=
  Summable.of_norm_bounded ((summable_mn 1 k hy).mul_left (2 * π)) (dS_term_le k x y)

theorem summable_dC_term (k : ℕ) {y : ℝ} (hy : 0 < y) (x : ℝ) : Summable fun p : ℕ × ℕ =>
    2 * π * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ^ k) * Real.cos (2 * π * ((p.1 : ℝ) + 1) * x) * ew y p :=
  Summable.of_norm_bounded ((summable_mn 1 k hy).mul_left (2 * π)) (dC_term_le k x y)

theorem abs_dS_le (k : ℕ) (x : ℝ) {y : ℝ} (hy : 0 < y) : |dS k x y| ≤ 2 * π * mnS 1 k y := by
  have h := tsum_of_norm_bounded ((summable_mn 1 k hy).hasSum.mul_left (2 * π)) (dS_term_le k x y)
  rw [Real.norm_eq_abs] at h
  exact h

theorem abs_dC_le (k : ℕ) (x : ℝ) {y : ℝ} (hy : 0 < y) : |dC k x y| ≤ 2 * π * mnS 1 k y := by
  have h := tsum_of_norm_bounded ((summable_mn 1 k hy).hasSum.mul_left (2 * π)) (dC_term_le k x y)
  rw [Real.norm_eq_abs] at h
  exact h

/-! ### Termwise Taylor bounds -/

theorem lc_taylor (k : ℕ) {y : ℝ} (hy : 0 < y) (x1 x2 : ℝ) :
    |lc (k + 1) x2 y - lc (k + 1) x1 y - (x2 - x1) * dS k x1 y|
      ≤ (2 * π) ^ 2 * mnS 2 k y * (x2 - x1) ^ 2 := by
  have e2 : HasSum (fun p : ℕ × ℕ => ((p.2 : ℝ) + 1) ^ k * Real.cos (2 * π * ((p.1 : ℝ) + 1) * x2) * ew y p) (lc (k + 1) x2 y) := by
    rw [lc_succ]
    exact (summable_lc_term k hy x2).hasSum
  have e1 : HasSum (fun p : ℕ × ℕ => ((p.2 : ℝ) + 1) ^ k * Real.cos (2 * π * ((p.1 : ℝ) + 1) * x1) * ew y p) (lc (k + 1) x1 y) := by
    rw [lc_succ]
    exact (summable_lc_term k hy x1).hasSum
  have hd : HasSum (fun p : ℕ × ℕ => -(2 * π) * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ^ k) * Real.sin (2 * π * ((p.1 : ℝ) + 1) * x1) * ew y p) (dS k x1 y) := (summable_dS_term k hy x1).hasSum
  have hsum := (e2.sub e1).sub (hd.mul_left (x2 - x1))
  have hB : HasSum (fun p : ℕ × ℕ => (2 * π) ^ 2 * (((p.1 : ℝ) + 1) ^ 2 * ((p.2 : ℝ) + 1) ^ k * ew y p) * (x2 - x1) ^ 2)
      ((2 * π) ^ 2 * mnS 2 k y * (x2 - x1) ^ 2) :=
    ((summable_mn 2 k hy).hasSum.mul_left ((2 * π) ^ 2)).mul_right ((x2 - x1) ^ 2)
  refine (Real.norm_eq_abs _).symm.trans_le (hsum.norm_le_of_bounded hB (fun p => ?_))
  have τ := cos_taylor (2 * π * ((p.1 : ℝ) + 1)) x1 x2
  have hAe : 0 ≤ ((p.2 : ℝ) + 1) ^ k * ew y p := mul_nonneg (by positivity) (ew_pos y p).le
  have ed : ((p.2 : ℝ) + 1) ^ k * Real.cos (2 * π * ((p.1 : ℝ) + 1) * x2) * ew y p - ((p.2 : ℝ) + 1) ^ k * Real.cos (2 * π * ((p.1 : ℝ) + 1) * x1) * ew y p - (x2 - x1) * (-(2 * π) * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ^ k) * Real.sin (2 * π * ((p.1 : ℝ) + 1) * x1) * ew y p)
      = (((p.2 : ℝ) + 1) ^ k * ew y p) * (Real.cos (2 * π * ((p.1 : ℝ) + 1) * x2) - Real.cos (2 * π * ((p.1 : ℝ) + 1) * x1)
        - (x2 - x1) * (-(2 * π * ((p.1 : ℝ) + 1)) * Real.sin (2 * π * ((p.1 : ℝ) + 1) * x1))) := by ring
  have hmain : |((p.2 : ℝ) + 1) ^ k * Real.cos (2 * π * ((p.1 : ℝ) + 1) * x2) * ew y p - ((p.2 : ℝ) + 1) ^ k * Real.cos (2 * π * ((p.1 : ℝ) + 1) * x1) * ew y p - (x2 - x1) * (-(2 * π) * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ^ k) * Real.sin (2 * π * ((p.1 : ℝ) + 1) * x1) * ew y p)|
      ≤ (2 * π) ^ 2 * (((p.1 : ℝ) + 1) ^ 2 * ((p.2 : ℝ) + 1) ^ k * ew y p) * (x2 - x1) ^ 2 := by
    rw [ed, abs_mul, abs_of_nonneg hAe]
    calc ((p.2 : ℝ) + 1) ^ k * ew y p * |Real.cos (2 * π * ((p.1 : ℝ) + 1) * x2) - Real.cos (2 * π * ((p.1 : ℝ) + 1) * x1)
          - (x2 - x1) * (-(2 * π * ((p.1 : ℝ) + 1)) * Real.sin (2 * π * ((p.1 : ℝ) + 1) * x1))|
        ≤ ((p.2 : ℝ) + 1) ^ k * ew y p * ((2 * π * ((p.1 : ℝ) + 1)) ^ 2 * (x2 - x1) ^ 2) := mul_le_mul_of_nonneg_left τ hAe
      _ = (2 * π) ^ 2 * (((p.1 : ℝ) + 1) ^ 2 * ((p.2 : ℝ) + 1) ^ k * ew y p) * (x2 - x1) ^ 2 := by ring
  exact (Real.norm_eq_abs _).le.trans hmain

theorem ls_taylor (k : ℕ) {y : ℝ} (hy : 0 < y) (x1 x2 : ℝ) :
    |ls (k + 1) x2 y - ls (k + 1) x1 y - (x2 - x1) * dC k x1 y|
      ≤ (2 * π) ^ 2 * mnS 2 k y * (x2 - x1) ^ 2 := by
  have e2 : HasSum (fun p : ℕ × ℕ => ((p.2 : ℝ) + 1) ^ k * Real.sin (2 * π * ((p.1 : ℝ) + 1) * x2) * ew y p) (ls (k + 1) x2 y) := by
    rw [ls_succ]
    exact (summable_ls_term k hy x2).hasSum
  have e1 : HasSum (fun p : ℕ × ℕ => ((p.2 : ℝ) + 1) ^ k * Real.sin (2 * π * ((p.1 : ℝ) + 1) * x1) * ew y p) (ls (k + 1) x1 y) := by
    rw [ls_succ]
    exact (summable_ls_term k hy x1).hasSum
  have hd : HasSum (fun p : ℕ × ℕ => 2 * π * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ^ k) * Real.cos (2 * π * ((p.1 : ℝ) + 1) * x1) * ew y p) (dC k x1 y) := (summable_dC_term k hy x1).hasSum
  have hsum := (e2.sub e1).sub (hd.mul_left (x2 - x1))
  have hB : HasSum (fun p : ℕ × ℕ => (2 * π) ^ 2 * (((p.1 : ℝ) + 1) ^ 2 * ((p.2 : ℝ) + 1) ^ k * ew y p) * (x2 - x1) ^ 2)
      ((2 * π) ^ 2 * mnS 2 k y * (x2 - x1) ^ 2) :=
    ((summable_mn 2 k hy).hasSum.mul_left ((2 * π) ^ 2)).mul_right ((x2 - x1) ^ 2)
  refine (Real.norm_eq_abs _).symm.trans_le (hsum.norm_le_of_bounded hB (fun p => ?_))
  have τ := sin_taylor (2 * π * ((p.1 : ℝ) + 1)) x1 x2
  have hAe : 0 ≤ ((p.2 : ℝ) + 1) ^ k * ew y p := mul_nonneg (by positivity) (ew_pos y p).le
  have ed : ((p.2 : ℝ) + 1) ^ k * Real.sin (2 * π * ((p.1 : ℝ) + 1) * x2) * ew y p - ((p.2 : ℝ) + 1) ^ k * Real.sin (2 * π * ((p.1 : ℝ) + 1) * x1) * ew y p - (x2 - x1) * (2 * π * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ^ k) * Real.cos (2 * π * ((p.1 : ℝ) + 1) * x1) * ew y p)
      = (((p.2 : ℝ) + 1) ^ k * ew y p) * (Real.sin (2 * π * ((p.1 : ℝ) + 1) * x2) - Real.sin (2 * π * ((p.1 : ℝ) + 1) * x1)
        - (x2 - x1) * (2 * π * ((p.1 : ℝ) + 1) * Real.cos (2 * π * ((p.1 : ℝ) + 1) * x1))) := by ring
  have hmain : |((p.2 : ℝ) + 1) ^ k * Real.sin (2 * π * ((p.1 : ℝ) + 1) * x2) * ew y p - ((p.2 : ℝ) + 1) ^ k * Real.sin (2 * π * ((p.1 : ℝ) + 1) * x1) * ew y p - (x2 - x1) * (2 * π * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ^ k) * Real.cos (2 * π * ((p.1 : ℝ) + 1) * x1) * ew y p)|
      ≤ (2 * π) ^ 2 * (((p.1 : ℝ) + 1) ^ 2 * ((p.2 : ℝ) + 1) ^ k * ew y p) * (x2 - x1) ^ 2 := by
    rw [ed, abs_mul, abs_of_nonneg hAe]
    calc ((p.2 : ℝ) + 1) ^ k * ew y p * |Real.sin (2 * π * ((p.1 : ℝ) + 1) * x2) - Real.sin (2 * π * ((p.1 : ℝ) + 1) * x1)
          - (x2 - x1) * (2 * π * ((p.1 : ℝ) + 1) * Real.cos (2 * π * ((p.1 : ℝ) + 1) * x1))|
        ≤ ((p.2 : ℝ) + 1) ^ k * ew y p * ((2 * π * ((p.1 : ℝ) + 1)) ^ 2 * (x2 - x1) ^ 2) := mul_le_mul_of_nonneg_left τ hAe
      _ = (2 * π) ^ 2 * (((p.1 : ℝ) + 1) ^ 2 * ((p.2 : ℝ) + 1) ^ k * ew y p) * (x2 - x1) ^ 2 := by ring
  exact (Real.norm_eq_abs _).le.trans hmain

end Tower.C6
