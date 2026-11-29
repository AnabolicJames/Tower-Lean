import Mathlib

/-!
# The Gram rung, step G1: the line letters and the heat equation

Letters with characteristic `(0, x)` on the axis `τ = iy` ("line letters"):
`lc k x y = Σ_{m,n ≥ 1} n^{k-1} cos(2πmx) e^{-2πmny}` and `ls k x y` (with `sin`), so that Brunault–Zudilin's
`E^(k)_(0,x)(iy)` is `B_k/k - 2 lc k x y` for even `k` and `-2i ls k x y` for odd `k`; and the towers of the
characteristic `(x, 0)`, `hT k x Y = Σ_{m ≥ 1, J ≥ 0} (J + x)^{k-1} e^{-2πm(J+x)Y}`, with
`E^(k)_(x,0)(iY) = B_k(x)/k - hT k x Y + (-1)^{k+1} hT k (1 - x) Y` for `0 < x < 1`.

* `summable_mn`: `Σ (m+1)^a (n+1)^b e^{-2π(m+1)(n+1)y}` converges for `y > 0`;
* the heat equation `∂ₓ lc_{k+1} = dS_k`, `∂_y ls_{k+1} = dS_{k+1}`, `∂ₓ ls_{k+1} = dC_k`, `∂_y lc_{k+1} = -dC_{k+1}`
  (`hasDerivAt_lc_x`, `hasDerivAt_ls_y`, `hasDerivAt_ls_x`, `hasDerivAt_lc_y`), i.e. `∂ₓ lc_{k+1} = ∂_y ls_k` and
  `∂ₓ ls_{k+1} = -∂_y lc_k`;
* `summable_hT_term`: the towers converge for `0 < x ≤ 1`, `Y > 0`.
-/

namespace Tower.C6

open Real

/-- `e^{-2π(m+1)(n+1)y}`. -/
noncomputable def ew (y : ℝ) (p : ℕ × ℕ) : ℝ :=
  Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) * y))

/-- The line letter `lc k x y = Σ_{m,n ≥ 1} n^{k-1} cos(2πmx) e^{-2πmny}`. -/
noncomputable def lc (k : ℕ) (x y : ℝ) : ℝ :=
  ∑' p : ℕ × ℕ, ((p.2 : ℝ) + 1) ^ (k - 1) * Real.cos (2 * π * ((p.1 : ℝ) + 1) * x) * ew y p

/-- The line letter `ls k x y = Σ_{m,n ≥ 1} n^{k-1} sin(2πmx) e^{-2πmny}`. -/
noncomputable def ls (k : ℕ) (x y : ℝ) : ℝ :=
  ∑' p : ℕ × ℕ, ((p.2 : ℝ) + 1) ^ (k - 1) * Real.sin (2 * π * ((p.1 : ℝ) + 1) * x) * ew y p

/-- `dS k x y = -2π Σ m n^k sin(2πmx) e^{-2πmny}`. -/
noncomputable def dS (k : ℕ) (x y : ℝ) : ℝ :=
  ∑' p : ℕ × ℕ,
    -(2 * π) * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ^ k) * Real.sin (2 * π * ((p.1 : ℝ) + 1) * x) * ew y p

/-- `dC k x y = 2π Σ m n^k cos(2πmx) e^{-2πmny}`. -/
noncomputable def dC (k : ℕ) (x y : ℝ) : ℝ :=
  ∑' p : ℕ × ℕ,
    2 * π * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ^ k) * Real.cos (2 * π * ((p.1 : ℝ) + 1) * x) * ew y p

/-- The tower `hT k x Y = Σ_{m ≥ 1, J ≥ 0} (J + x)^{k-1} e^{-2πm(J+x)Y}`. -/
noncomputable def hT (k : ℕ) (x Y : ℝ) : ℝ :=
  ∑' p : ℕ × ℕ, ((p.2 : ℝ) + x) ^ (k - 1) * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x) * Y))

theorem ew_pos (y : ℝ) (p : ℕ × ℕ) : 0 < ew y p := Real.exp_pos _

/-- `e^{-2π(m+1)(n+1)y} ≤ e^{-π(m+1)y} e^{-π(n+1)y}` for `y ≥ 0`. -/
theorem ew_le {y : ℝ} (hy : 0 ≤ y) (p : ℕ × ℕ) :
    ew y p ≤ Real.exp (-(π * y * ((p.1 : ℝ) + 1))) * Real.exp (-(π * y * ((p.2 : ℝ) + 1))) := by
  rw [← Real.exp_add]
  unfold ew
  apply Real.exp_le_exp.mpr
  have hm0 : (0 : ℝ) ≤ (p.1 : ℝ) := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ (p.2 : ℝ) := Nat.cast_nonneg _
  have h1 : (p.1 : ℝ) + 1 ≤ ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) := by nlinarith
  have h2 : (p.2 : ℝ) + 1 ≤ ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) := by nlinarith
  have hpy : 0 ≤ π * y := mul_nonneg pi_pos.le hy
  have h3 := mul_le_mul_of_nonneg_left h1 hpy
  have h4 := mul_le_mul_of_nonneg_left h2 hpy
  nlinarith

/-- `e^{-2π(m+1)(n+1)y'} ≤ e^{-2π(m+1)(n+1)y}` for `y ≤ y'`. -/
theorem ew_anti {y y' : ℝ} (h : y ≤ y') (p : ℕ × ℕ) : ew y' p ≤ ew y p := by
  unfold ew
  apply Real.exp_le_exp.mpr
  have hc : 0 ≤ 2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) := by positivity
  have := mul_le_mul_of_nonneg_left h hc
  linarith

theorem summable_pow_exp_succ (a : ℕ) {r : ℝ} (hr : 0 < r) :
    Summable fun m : ℕ => ((m : ℝ) + 1) ^ a * Real.exp (-(r * ((m : ℝ) + 1))) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_pow_mul_exp_neg_nat_mul a hr)
  refine h.congr (fun m => ?_)
  first
    | (simp only [Nat.cast_add, Nat.cast_one, neg_mul]; done)
    | (push_cast; ring_nf; done)
    | (push_cast; rw [neg_mul])

/-- `Σ (m+1)^a (n+1)^b e^{-2π(m+1)(n+1)y}` converges for `y > 0`. -/
theorem summable_mn (a b : ℕ) {y : ℝ} (hy : 0 < y) :
    Summable fun p : ℕ × ℕ => ((p.1 : ℝ) + 1) ^ a * ((p.2 : ℝ) + 1) ^ b * ew y p := by
  have hr : 0 < π * y := mul_pos pi_pos hy
  have hf := summable_pow_exp_succ a hr
  have hg := summable_pow_exp_succ b hr
  have hfg := hf.mul_of_nonneg hg
    (fun m => (by positivity : (0 : ℝ) ≤ ((m : ℝ) + 1) ^ a * Real.exp (-(π * y * ((m : ℝ) + 1)))))
    (fun n => (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ b * Real.exp (-(π * y * ((n : ℝ) + 1)))))
  refine hfg.of_nonneg_of_le (fun p => mul_nonneg (by positivity) (ew_pos y p).le) (fun p => ?_)
  have h := ew_le hy.le p
  have hA : 0 ≤ ((p.1 : ℝ) + 1) ^ a * ((p.2 : ℝ) + 1) ^ b := by positivity
  calc ((p.1 : ℝ) + 1) ^ a * ((p.2 : ℝ) + 1) ^ b * ew y p
      ≤ ((p.1 : ℝ) + 1) ^ a * ((p.2 : ℝ) + 1) ^ b
        * (Real.exp (-(π * y * ((p.1 : ℝ) + 1))) * Real.exp (-(π * y * ((p.2 : ℝ) + 1)))) :=
        mul_le_mul_of_nonneg_left h hA
    _ = ((p.1 : ℝ) + 1) ^ a * Real.exp (-(π * y * ((p.1 : ℝ) + 1)))
        * (((p.2 : ℝ) + 1) ^ b * Real.exp (-(π * y * ((p.2 : ℝ) + 1)))) := by ring

/-- A term `c · A · trig · e` with `|trig| ≤ 1`, `A ≥ 0`, `c ≥ 0` is at most `c A e` in absolute value. -/
theorem abs_term_le {c A t e : ℝ} (hc : 0 ≤ c) (hA : 0 ≤ A) (ht : |t| ≤ 1) (he : 0 ≤ e) :
    |c * A * t * e| ≤ c * A * e := by
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hc, abs_of_nonneg hA, abs_of_nonneg he]
  have hcA : 0 ≤ c * A := mul_nonneg hc hA
  calc c * A * |t| * e ≤ c * A * 1 * e :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hcA) he
    _ = c * A * e := by ring

theorem summable_lc_term (k : ℕ) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    Summable fun p : ℕ × ℕ => ((p.2 : ℝ) + 1) ^ k * Real.cos (2 * π * ((p.1 : ℝ) + 1) * x) * ew y p := by
  refine Summable.of_norm_bounded ((summable_mn 0 k hy).mul_left 1) (fun p => ?_)
  rw [Real.norm_eq_abs]
  have h := abs_term_le (c := 1) (A := ((p.2 : ℝ) + 1) ^ k) zero_le_one (by positivity)
    (Real.abs_cos_le_one (2 * π * ((p.1 : ℝ) + 1) * x)) (ew_pos y p).le
  calc |((p.2 : ℝ) + 1) ^ k * Real.cos (2 * π * ((p.1 : ℝ) + 1) * x) * ew y p|
      = |1 * ((p.2 : ℝ) + 1) ^ k * Real.cos (2 * π * ((p.1 : ℝ) + 1) * x) * ew y p| := by rw [one_mul]
    _ ≤ 1 * ((p.2 : ℝ) + 1) ^ k * ew y p := h
    _ = 1 * (((p.1 : ℝ) + 1) ^ 0 * ((p.2 : ℝ) + 1) ^ k * ew y p) := by ring

theorem summable_ls_term (k : ℕ) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    Summable fun p : ℕ × ℕ => ((p.2 : ℝ) + 1) ^ k * Real.sin (2 * π * ((p.1 : ℝ) + 1) * x) * ew y p := by
  refine Summable.of_norm_bounded ((summable_mn 0 k hy).mul_left 1) (fun p => ?_)
  rw [Real.norm_eq_abs]
  have h := abs_term_le (c := 1) (A := ((p.2 : ℝ) + 1) ^ k) zero_le_one (by positivity)
    (Real.abs_sin_le_one (2 * π * ((p.1 : ℝ) + 1) * x)) (ew_pos y p).le
  calc |((p.2 : ℝ) + 1) ^ k * Real.sin (2 * π * ((p.1 : ℝ) + 1) * x) * ew y p|
      = |1 * ((p.2 : ℝ) + 1) ^ k * Real.sin (2 * π * ((p.1 : ℝ) + 1) * x) * ew y p| := by rw [one_mul]
    _ ≤ 1 * ((p.2 : ℝ) + 1) ^ k * ew y p := h
    _ = 1 * (((p.1 : ℝ) + 1) ^ 0 * ((p.2 : ℝ) + 1) ^ k * ew y p) := by ring

theorem lc_succ (k : ℕ) (x y : ℝ) :
    lc (k + 1) x y = ∑' p : ℕ × ℕ, ((p.2 : ℝ) + 1) ^ k * Real.cos (2 * π * ((p.1 : ℝ) + 1) * x) * ew y p := by
  unfold lc
  rw [Nat.add_sub_cancel]

theorem ls_succ (k : ℕ) (x y : ℝ) :
    ls (k + 1) x y = ∑' p : ℕ × ℕ, ((p.2 : ℝ) + 1) ^ k * Real.sin (2 * π * ((p.1 : ℝ) + 1) * x) * ew y p := by
  unfold ls
  rw [Nat.add_sub_cancel]

/-! ## The heat equation -/

/-- **`∂ₓ lc_{k+1}(x, y) = dS_k(x, y)`** for `y > 0`. -/
theorem hasDerivAt_lc_x (k : ℕ) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    HasDerivAt (fun x => lc (k + 1) x y) (dS k x y) x := by
  have hu := (summable_mn 1 k hy).mul_left (2 * π)
  have hg : ∀ (p : ℕ × ℕ) (x' : ℝ), HasDerivAt
      (fun x => ((p.2 : ℝ) + 1) ^ k * Real.cos (2 * π * ((p.1 : ℝ) + 1) * x) * ew y p)
      (-(2 * π) * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ^ k) * Real.sin (2 * π * ((p.1 : ℝ) + 1) * x')
        * ew y p) x' := by
    intro p x'
    have h1 : HasDerivAt (fun x : ℝ => 2 * π * ((p.1 : ℝ) + 1) * x) (2 * π * ((p.1 : ℝ) + 1)) x' := by
      simpa using (hasDerivAt_id x').const_mul (2 * π * ((p.1 : ℝ) + 1))
    have h2 := (h1.cos.const_mul (((p.2 : ℝ) + 1) ^ k)).mul_const (ew y p)
    refine h2.congr_deriv ?_
    ring
  have hg' : ∀ (p : ℕ × ℕ) (x' : ℝ),
      ‖-(2 * π) * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ^ k) * Real.sin (2 * π * ((p.1 : ℝ) + 1) * x')
        * ew y p‖ ≤ 2 * π * (((p.1 : ℝ) + 1) ^ 1 * ((p.2 : ℝ) + 1) ^ k * ew y p) := by
    intro p x'
    rw [Real.norm_eq_abs, neg_mul, neg_mul, neg_mul, abs_neg, pow_one]
    have h := abs_term_le (c := 2 * π) (A := ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ^ k) (by positivity)
      (by positivity) (Real.abs_sin_le_one (2 * π * ((p.1 : ℝ) + 1) * x')) (ew_pos y p).le
    calc |2 * π * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ^ k) * Real.sin (2 * π * ((p.1 : ℝ) + 1) * x')
          * ew y p| ≤ 2 * π * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ^ k) * ew y p := h
      _ = 2 * π * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ^ k * ew y p) := by ring
  have key := hasDerivAt_tsum hu hg hg' (summable_lc_term k hy x) x
  have hf : (fun x => lc (k + 1) x y)
      = fun x => ∑' p : ℕ × ℕ, ((p.2 : ℝ) + 1) ^ k * Real.cos (2 * π * ((p.1 : ℝ) + 1) * x) * ew y p := by
    funext x
    exact lc_succ k x y
  rw [hf]
  exact key

/-- **`∂ₓ ls_{k+1}(x, y) = dC_k(x, y)`** for `y > 0`. -/
theorem hasDerivAt_ls_x (k : ℕ) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    HasDerivAt (fun x => ls (k + 1) x y) (dC k x y) x := by
  have hu := (summable_mn 1 k hy).mul_left (2 * π)
  have hg : ∀ (p : ℕ × ℕ) (x' : ℝ), HasDerivAt
      (fun x => ((p.2 : ℝ) + 1) ^ k * Real.sin (2 * π * ((p.1 : ℝ) + 1) * x) * ew y p)
      (2 * π * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ^ k) * Real.cos (2 * π * ((p.1 : ℝ) + 1) * x')
        * ew y p) x' := by
    intro p x'
    have h1 : HasDerivAt (fun x : ℝ => 2 * π * ((p.1 : ℝ) + 1) * x) (2 * π * ((p.1 : ℝ) + 1)) x' := by
      simpa using (hasDerivAt_id x').const_mul (2 * π * ((p.1 : ℝ) + 1))
    have h2 := (h1.sin.const_mul (((p.2 : ℝ) + 1) ^ k)).mul_const (ew y p)
    refine h2.congr_deriv ?_
    ring
  have hg' : ∀ (p : ℕ × ℕ) (x' : ℝ),
      ‖2 * π * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ^ k) * Real.cos (2 * π * ((p.1 : ℝ) + 1) * x')
        * ew y p‖ ≤ 2 * π * (((p.1 : ℝ) + 1) ^ 1 * ((p.2 : ℝ) + 1) ^ k * ew y p) := by
    intro p x'
    rw [Real.norm_eq_abs, pow_one]
    have h := abs_term_le (c := 2 * π) (A := ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ^ k) (by positivity)
      (by positivity) (Real.abs_cos_le_one (2 * π * ((p.1 : ℝ) + 1) * x')) (ew_pos y p).le
    calc |2 * π * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ^ k) * Real.cos (2 * π * ((p.1 : ℝ) + 1) * x')
          * ew y p| ≤ 2 * π * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ^ k) * ew y p := h
      _ = 2 * π * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ^ k * ew y p) := by ring
  have key := hasDerivAt_tsum hu hg hg' (summable_ls_term k hy x) x
  have hf : (fun x => ls (k + 1) x y)
      = fun x => ∑' p : ℕ × ℕ, ((p.2 : ℝ) + 1) ^ k * Real.sin (2 * π * ((p.1 : ℝ) + 1) * x) * ew y p := by
    funext x
    exact ls_succ k x y
  rw [hf]
  exact key

theorem hasDerivAt_ew (p : ℕ × ℕ) (y : ℝ) :
    HasDerivAt (fun y => ew y p) (ew y p * (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)))) y := by
  unfold ew
  have h1 : HasDerivAt (fun y : ℝ => -(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) * y))
      (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1))) y := by
    simpa using ((hasDerivAt_id y).const_mul (2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1))).fun_neg
  exact h1.exp

/-- **`∂_y ls_{k+1}(x, y) = dS_{k+1}(x, y)`** for `y > 0`. -/
theorem hasDerivAt_ls_y (k : ℕ) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun y => ls (k + 1) x y) (dS (k + 1) x y) y := by
  have hy2 : 0 < y / 2 := by linarith
  have hu := (summable_mn 1 (k + 1) hy2).mul_left (2 * π)
  have hg : ∀ (p : ℕ × ℕ) (y' : ℝ), y' ∈ Set.Ioi (y / 2) → HasDerivAt
      (fun y => ((p.2 : ℝ) + 1) ^ k * Real.sin (2 * π * ((p.1 : ℝ) + 1) * x) * ew y p)
      (-(2 * π) * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ^ (k + 1)) * Real.sin (2 * π * ((p.1 : ℝ) + 1) * x)
        * ew y' p) y' := by
    intro p y' _
    have h2 := (hasDerivAt_ew p y').const_mul (((p.2 : ℝ) + 1) ^ k * Real.sin (2 * π * ((p.1 : ℝ) + 1) * x))
    refine h2.congr_deriv ?_
    ring
  have hg' : ∀ (p : ℕ × ℕ) (y' : ℝ), y' ∈ Set.Ioi (y / 2) →
      ‖-(2 * π) * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ^ (k + 1)) * Real.sin (2 * π * ((p.1 : ℝ) + 1) * x)
        * ew y' p‖ ≤ 2 * π * (((p.1 : ℝ) + 1) ^ 1 * ((p.2 : ℝ) + 1) ^ (k + 1) * ew (y / 2) p) := by
    intro p y' hy'
    have hy'' : y / 2 ≤ y' := le_of_lt hy'
    rw [Real.norm_eq_abs, neg_mul, neg_mul, neg_mul, abs_neg, pow_one]
    have h := abs_term_le (c := 2 * π) (A := ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ^ (k + 1)) (by positivity)
      (by positivity) (Real.abs_sin_le_one (2 * π * ((p.1 : ℝ) + 1) * x)) (ew_pos y' p).le
    have hA : 0 ≤ 2 * π * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ^ (k + 1)) := by positivity
    calc |2 * π * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ^ (k + 1)) * Real.sin (2 * π * ((p.1 : ℝ) + 1) * x)
          * ew y' p| ≤ 2 * π * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ^ (k + 1)) * ew y' p := h
      _ ≤ 2 * π * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ^ (k + 1)) * ew (y / 2) p :=
          mul_le_mul_of_nonneg_left (ew_anti hy'' p) hA
      _ = 2 * π * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ^ (k + 1) * ew (y / 2) p) := by ring
  have hmem : y ∈ Set.Ioi (y / 2) := by
    show y / 2 < y
    linarith
  have key := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioi isPreconnected_Ioi hg hg' hmem
    (summable_ls_term k hy x) hmem
  have hf : (fun y => ls (k + 1) x y)
      = fun y => ∑' p : ℕ × ℕ, ((p.2 : ℝ) + 1) ^ k * Real.sin (2 * π * ((p.1 : ℝ) + 1) * x) * ew y p := by
    funext y
    exact ls_succ k x y
  rw [hf]
  exact key

/-- **`∂_y lc_{k+1}(x, y) = -dC_{k+1}(x, y)`** for `y > 0`. -/
theorem hasDerivAt_lc_y (k : ℕ) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun y => lc (k + 1) x y) (-dC (k + 1) x y) y := by
  have hy2 : 0 < y / 2 := by linarith
  have hu := (summable_mn 1 (k + 1) hy2).mul_left (2 * π)
  have hg : ∀ (p : ℕ × ℕ) (y' : ℝ), y' ∈ Set.Ioi (y / 2) → HasDerivAt
      (fun y => ((p.2 : ℝ) + 1) ^ k * Real.cos (2 * π * ((p.1 : ℝ) + 1) * x) * ew y p)
      (-(2 * π * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ^ (k + 1)) * Real.cos (2 * π * ((p.1 : ℝ) + 1) * x)
        * ew y' p)) y' := by
    intro p y' _
    have h2 := (hasDerivAt_ew p y').const_mul (((p.2 : ℝ) + 1) ^ k * Real.cos (2 * π * ((p.1 : ℝ) + 1) * x))
    refine h2.congr_deriv ?_
    ring
  have hg' : ∀ (p : ℕ × ℕ) (y' : ℝ), y' ∈ Set.Ioi (y / 2) →
      ‖-(2 * π * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ^ (k + 1)) * Real.cos (2 * π * ((p.1 : ℝ) + 1) * x)
        * ew y' p)‖ ≤ 2 * π * (((p.1 : ℝ) + 1) ^ 1 * ((p.2 : ℝ) + 1) ^ (k + 1) * ew (y / 2) p) := by
    intro p y' hy'
    have hy'' : y / 2 ≤ y' := le_of_lt hy'
    rw [Real.norm_eq_abs, abs_neg, pow_one]
    have h := abs_term_le (c := 2 * π) (A := ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ^ (k + 1)) (by positivity)
      (by positivity) (Real.abs_cos_le_one (2 * π * ((p.1 : ℝ) + 1) * x)) (ew_pos y' p).le
    have hA : 0 ≤ 2 * π * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ^ (k + 1)) := by positivity
    calc |2 * π * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ^ (k + 1)) * Real.cos (2 * π * ((p.1 : ℝ) + 1) * x)
          * ew y' p| ≤ 2 * π * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ^ (k + 1)) * ew y' p := h
      _ ≤ 2 * π * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ^ (k + 1)) * ew (y / 2) p :=
          mul_le_mul_of_nonneg_left (ew_anti hy'' p) hA
      _ = 2 * π * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ^ (k + 1) * ew (y / 2) p) := by ring
  have hmem : y ∈ Set.Ioi (y / 2) := by
    show y / 2 < y
    linarith
  have key := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioi isPreconnected_Ioi hg hg' hmem
    (summable_lc_term k hy x) hmem
  have hf : (fun y => lc (k + 1) x y)
      = fun y => ∑' p : ℕ × ℕ, ((p.2 : ℝ) + 1) ^ k * Real.cos (2 * π * ((p.1 : ℝ) + 1) * x) * ew y p := by
    funext y
    exact lc_succ k x y
  rw [hf]
  have hval : ∑' p : ℕ × ℕ, -(2 * π * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ^ (k + 1))
      * Real.cos (2 * π * ((p.1 : ℝ) + 1) * x) * ew y p) = -dC (k + 1) x y := by
    unfold dC
    exact tsum_neg
  exact key.congr_deriv hval

/-! ## The towers -/

/-- The towers `hT k x Y` converge for `0 < x ≤ 1`, `Y > 0`. -/
theorem summable_hT_term (k : ℕ) {x Y : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (hY : 0 < Y) :
    Summable fun p : ℕ × ℕ =>
      ((p.2 : ℝ) + x) ^ (k - 1) * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x) * Y)) := by
  have hr1 : 0 < π * x * Y := by positivity
  have hr2 : 0 < π * Y := by positivity
  have hf := summable_pow_exp_succ 0 hr1
  have hg := (summable_pow_exp_succ (k - 1) hr2).mul_left (Real.exp (π * Y))
  have hfg := hf.mul_of_nonneg hg
    (fun m => (by positivity : (0 : ℝ) ≤ ((m : ℝ) + 1) ^ 0 * Real.exp (-(π * x * Y * ((m : ℝ) + 1)))))
    (fun n => (by positivity : (0 : ℝ)
      ≤ Real.exp (π * Y) * (((n : ℝ) + 1) ^ (k - 1) * Real.exp (-(π * Y * ((n : ℝ) + 1))))))
  refine hfg.of_nonneg_of_le (fun p => mul_nonneg
    (pow_nonneg (by have := Nat.cast_nonneg (α := ℝ) p.2; linarith) _) (Real.exp_pos _).le) (fun p => ?_)
  have hm0 : (0 : ℝ) ≤ (p.1 : ℝ) := Nat.cast_nonneg _
  have hJ0 : (0 : ℝ) ≤ (p.2 : ℝ) := Nat.cast_nonneg _
  have hJx : 0 ≤ (p.2 : ℝ) + x := by linarith
  have hpow : ((p.2 : ℝ) + x) ^ (k - 1) ≤ ((p.2 : ℝ) + 1) ^ (k - 1) :=
    pow_le_pow_left₀ hJx (by linarith) _
  have hexp : Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x) * Y))
      ≤ Real.exp (-(π * x * Y * ((p.1 : ℝ) + 1))) * (Real.exp (π * Y) * Real.exp (-(π * Y * ((p.2 : ℝ) + 1)))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h1 : ((p.1 : ℝ) + 1) * x ≤ ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x) := by nlinarith
    have h2 : (p.2 : ℝ) ≤ ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x) := by nlinarith
    have hpY : 0 ≤ π * Y := hr2.le
    have h3 := mul_le_mul_of_nonneg_left h1 hpY
    have h4 := mul_le_mul_of_nonneg_left h2 hpY
    nlinarith
  have hE0 : 0 ≤ Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x) * Y)) := (Real.exp_pos _).le
  calc ((p.2 : ℝ) + x) ^ (k - 1) * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x) * Y))
      ≤ ((p.2 : ℝ) + 1) ^ (k - 1) * (Real.exp (-(π * x * Y * ((p.1 : ℝ) + 1)))
          * (Real.exp (π * Y) * Real.exp (-(π * Y * ((p.2 : ℝ) + 1))))) :=
        mul_le_mul hpow hexp hE0 (by positivity)
    _ = ((p.1 : ℝ) + 1) ^ 0 * Real.exp (-(π * x * Y * ((p.1 : ℝ) + 1)))
        * (Real.exp (π * Y) * (((p.2 : ℝ) + 1) ^ (k - 1) * Real.exp (-(π * Y * ((p.2 : ℝ) + 1))))) := by ring

end Tower.C6
