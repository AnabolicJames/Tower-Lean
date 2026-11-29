import Mathlib
import Tower.C6.GLetters

/-!
# The Gram rung, step G2: the Lipschitz formula with a characteristic

For `Im z > 0`, `0 < x < 1` and `k ≥ 2`,
`Σ_{J ≥ 0} (x + J)^{k-1} e^{2πi(x+J)z} = Σ_{n ∈ ℤ} (k-1)!/(-2πi(z - n))^k · e^{2πinx}` (`lipschitz_char`):
Mathlib's Poisson summation `Real.tsum_eq_tsum_fourier_of_rpow_decay` for `g(η) = η₊^{k-1} e^{2πiη₊z}`
(`gz`, `η₊ = max η 0`), whose Fourier transform is `(k-1)!/(-2πi(z - t))^k` (`fourier_gz`).  That rests on the
complex Laplace integral `∫₀^∞ v^j e^{av} dv = j!/(-a)^{j+1}` for `Re a < 0` (`integral_pow_mul_cexp_Ioi`,
by induction with `integral_Ioi_of_hasDerivAt_of_tendsto`).
-/

namespace Tower.C6

open Real MeasureTheory Filter Topology Asymptotics Set
open scoped FourierTransform

/-! ## The complex Laplace integral of `v^j` -/

theorem continuous_pow_mul_cexp (i : ℕ) (a : ℂ) :
    Continuous fun v : ℝ => (v : ℂ) ^ i * Complex.exp (a * v) :=
  (Complex.continuous_ofReal.pow i).mul
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))

theorem re_mul_ofReal (a : ℂ) (v : ℝ) : (a * (v : ℂ)).re = a.re * v := by
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

theorem norm_pow_mul_cexp (i : ℕ) (a : ℂ) {v : ℝ} (hv : 0 ≤ v) :
    ‖(v : ℂ) ^ i * Complex.exp (a * v)‖ = v ^ i * Real.exp (a.re * v) := by
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hv, Complex.norm_exp, re_mul_ofReal]

theorem integrableOn_pow_mul_cexp (i : ℕ) {a : ℂ} (ha : a.re < 0) :
    IntegrableOn (fun v : ℝ => (v : ℂ) ^ i * Complex.exp (a * v)) (Ioi 0) := by
  have hc : 0 < -a.re := by linarith
  have hR : IntegrableOn (fun v : ℝ => v ^ (i : ℝ) * Real.exp (- -a.re * v ^ (1 : ℝ))) (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_rpow (by have := Nat.cast_nonneg (α := ℝ) i; linarith) one_pos hc
  refine hR.mono' (continuous_pow_mul_cexp i a).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall (fun v hv => ?_))
  have hv0 : 0 < v := hv
  exact le_of_eq (by rw [norm_pow_mul_cexp i a hv0.le, Real.rpow_natCast, Real.rpow_one, neg_neg])

theorem tendsto_pow_mul_cexp (i : ℕ) {a : ℂ} (ha : a.re < 0) :
    Tendsto (fun v : ℝ => (v : ℂ) ^ i * Complex.exp (a * v)) atTop (𝓝 0) := by
  have hc : 0 < -a.re := by linarith
  have hT := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (i : ℝ) (-a.re) hc
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (hT.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with v hv
  rw [norm_pow_mul_cexp i a hv.le, Real.rpow_natCast, neg_neg]

/-- **`∫₀^∞ v^j e^{av} dv = j!/(-a)^{j+1}`** for `Re a < 0`. -/
theorem integral_pow_mul_cexp_Ioi (j : ℕ) {a : ℂ} (ha : a.re < 0) :
    ∫ v in Ioi (0 : ℝ), (v : ℂ) ^ j * Complex.exp (a * v) = (j.factorial : ℂ) / (-a) ^ (j + 1) := by
  have ha0 : a ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at ha
    exact lt_irrefl 0 ha
  have hna : -a ≠ 0 := neg_ne_zero.mpr ha0
  induction j with
  | zero =>
    have h := integral_exp_mul_complex_Ioi ha 0
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one]
    rw [h]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    rw [div_neg, neg_div]
  | succ j ih =>
    have hcont : ContinuousWithinAt (fun v : ℝ => (v : ℂ) ^ (j + 1) * Complex.exp (a * v)) (Ici 0) 0 :=
      (continuous_pow_mul_cexp (j + 1) a).continuousWithinAt
    have hderiv : ∀ v ∈ Ioi (0 : ℝ), HasDerivAt (fun v : ℝ => (v : ℂ) ^ (j + 1) * Complex.exp (a * v))
        (((j : ℂ) + 1) * ((v : ℂ) ^ j * Complex.exp (a * v))
          + a * ((v : ℂ) ^ (j + 1) * Complex.exp (a * v))) v := by
      intro v _
      have h1 : HasDerivAt (fun y : ℝ => (y : ℂ)) ((1 : ℝ) : ℂ) v := (hasDerivAt_id' v).ofReal_comp
      have h2 := (h1.fun_pow (j + 1)).fun_mul ((h1.const_mul a).cexp)
      refine h2.congr_deriv ?_
      simp only [Nat.add_sub_cancel, Complex.ofReal_one]
      push_cast
      ring
    have hi1 := (integrableOn_pow_mul_cexp j ha).const_mul ((j : ℂ) + 1)
    have hi2 := (integrableOn_pow_mul_cexp (j + 1) ha).const_mul a
    have hF := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv (hi1.add hi2)
      (tendsto_pow_mul_cexp (j + 1) ha)
    rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul, ih] at hF
    simp only [Complex.ofReal_zero, zero_pow (Nat.succ_ne_zero j), zero_mul, sub_zero] at hF
    set I := ∫ v in Ioi (0 : ℝ), (v : ℂ) ^ (j + 1) * Complex.exp (a * v) with hI
    have hD : (-a) ^ (j + 1) ≠ 0 := pow_ne_zero _ hna
    have h1 : a * I = -(((j : ℂ) + 1) * ((j.factorial : ℂ) / (-a) ^ (j + 1))) := by
      linear_combination hF
    rw [Nat.factorial_succ, pow_succ, eq_div_iff (mul_ne_zero hD hna)]
    push_cast
    calc I * ((-a) ^ (j + 1) * -a) = -(a * I) * (-a) ^ (j + 1) := by ring
      _ = ((j : ℂ) + 1) * ((j.factorial : ℂ) / (-a) ^ (j + 1)) * (-a) ^ (j + 1) := by rw [h1, neg_neg]
      _ = ((j : ℂ) + 1) * (j.factorial : ℂ) := by rw [mul_assoc, div_mul_cancel₀ _ hD]

/-! ## The function `g(η) = η₊^{k-1} e^{2πiη₊z}` and its Fourier transform -/

/-- `g(η) = η₊^{k-1} e^{2πiη₊z}`, `η₊ = max η 0`. -/
noncomputable def gz (k : ℕ) (z : ℂ) (η : ℝ) : ℂ :=
  ((max η 0 : ℝ) : ℂ) ^ (k - 1) * Complex.exp (2 * π * Complex.I * ((max η 0 : ℝ) : ℂ) * z)

theorem continuous_gz (k : ℕ) (z : ℂ) : Continuous (gz k z) := by
  have hm : Continuous fun η : ℝ => ((max η 0 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_id.max continuous_const)
  exact (hm.pow _).mul (Complex.continuous_exp.comp ((continuous_const.mul hm).mul continuous_const))

theorem gz_of_nonpos {k : ℕ} (hk : 2 ≤ k) (z : ℂ) {η : ℝ} (hη : η ≤ 0) : gz k z η = 0 := by
  unfold gz
  rw [max_eq_right hη, Complex.ofReal_zero, zero_pow (by omega), zero_mul]

theorem gz_of_pos (k : ℕ) (z : ℂ) {η : ℝ} (hη : 0 < η) :
    gz k z η = (η : ℂ) ^ (k - 1) * Complex.exp (2 * π * Complex.I * η * z) := by
  unfold gz
  rw [max_eq_left hη.le]

theorem re_two_pi_I_mul (w : ℂ) : (2 * π * Complex.I * w).re = -(2 * π * w.im) := by
  first
    | (simp [Complex.mul_re, Complex.mul_im]; done)
    | (simp [Complex.mul_re, Complex.mul_im]; ring)

theorem norm_gz_of_pos (k : ℕ) (z : ℂ) {η : ℝ} (hη : 0 < η) :
    ‖gz k z η‖ = η ^ (k - 1) * Real.exp (-(2 * π * z.im * η)) := by
  rw [gz_of_pos k z hη, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hη.le, Complex.norm_exp]
  congr 2
  rw [show 2 * π * Complex.I * (η : ℂ) * z = 2 * π * Complex.I * (η * z) by ring, re_two_pi_I_mul]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  ring

/-- **`𝓕 g (t) = (k-1)!/(-2πi(z - t))^k`** for `k ≥ 2`, `Im z > 0`. -/
theorem fourier_gz {k : ℕ} (hk : 2 ≤ k) {z : ℂ} (hz : 0 < z.im) (t : ℝ) :
    𝓕 (gz k z) t = ((k - 1).factorial : ℂ) / (-(2 * π * Complex.I * (z - t))) ^ k := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have h0 : ∀ v : ℝ, v ∉ Ioi (0 : ℝ) →
      Complex.exp (↑(-2 * π * v * t) * Complex.I) • gz k z v = 0 := by
    intro v hv
    rw [gz_of_nonpos hk z (not_lt.mp hv), smul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0]
  have hpt : ∀ v ∈ Ioi (0 : ℝ), Complex.exp (↑(-2 * π * v * t) * Complex.I) • gz k z v
      = (v : ℂ) ^ (k - 1) * Complex.exp (2 * π * Complex.I * (z - t) * v) := by
    intro v hv
    rw [smul_eq_mul, gz_of_pos k z hv, mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt]
  have ha : (2 * π * Complex.I * (z - t)).re < 0 := by
    rw [re_two_pi_I_mul]
    have : (z - (t : ℂ)).im = z.im := by simp
    rw [this]
    nlinarith [pi_pos]
  have hL := integral_pow_mul_cexp_Ioi (k - 1) ha
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hL
  exact hL

/-! ## Decay -/

theorem gz_isBigO {k : ℕ} (hk : 2 ≤ k) {z : ℂ} (hz : 0 < z.im) :
    gz k z =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-(2 : ℝ))) := by
  rw [cocompact_eq_atBot_atTop]
  refine IsBigO.sup ?_ ?_
  · refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_le_atBot (0 : ℝ)] with η hη
    rw [gz_of_nonpos hk z hη, norm_zero]
    positivity
  · have hc : 0 < 2 * π * z.im := by positivity
    have hev := (isLittleO_pow_exp_pos_mul_atTop (k + 1) hc).bound one_pos
    refine IsBigO.of_bound 1 ?_
    filter_upwards [hev, eventually_gt_atTop (0 : ℝ)] with η h1 hη
    rw [Real.norm_of_nonneg (pow_nonneg hη.le _), Real.norm_of_nonneg (Real.exp_pos _).le, one_mul] at h1
    rw [norm_gz_of_pos k z hη, one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg η) _),
      abs_of_pos hη, Real.rpow_neg hη.le, Real.rpow_two]
    have hk1 : η ^ (k - 1) * η ^ 2 = η ^ (k + 1) := by
      rw [← pow_add]
      congr 1
      omega
    have hE : Real.exp (2 * π * z.im * η) * Real.exp (-(2 * π * z.im * η)) = 1 := by
      rw [← Real.exp_add]
      simp
    rw [← one_div, le_div_iff₀ (pow_pos hη 2)]
    calc η ^ (k - 1) * Real.exp (-(2 * π * z.im * η)) * η ^ 2
        = η ^ (k + 1) * Real.exp (-(2 * π * z.im * η)) := by rw [← hk1]; ring
      _ ≤ Real.exp (2 * π * z.im * η) * Real.exp (-(2 * π * z.im * η)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 1 := hE

theorem norm_fourier_gz {k : ℕ} (hk : 2 ≤ k) {z : ℂ} (hz : 0 < z.im) (t : ℝ) :
    ‖𝓕 (gz k z) t‖ = ((k - 1).factorial : ℝ) / (2 * π * ‖z - t‖) ^ k := by
  rw [fourier_gz hk hz t, norm_div, norm_pow, norm_neg, Complex.norm_natCast, norm_mul, norm_mul, norm_mul,
    Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg pi_pos.le, Complex.norm_two, mul_one]

theorem fourier_gz_bound {k : ℕ} (hk : 2 ≤ k) {z : ℂ} (hz : 0 < z.im) {t : ℝ}
    (ht : 2 * ‖z‖ + 2 ≤ |t|) :
    ‖𝓕 (gz k z) t‖ ≤ ((k - 1).factorial / π ^ 2 : ℝ) * ‖|t| ^ (-(2 : ℝ))‖ := by
  have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
  have ht0 : 0 < |t| := by linarith
  have hd : |t| / 2 ≤ ‖z - t‖ := by
    have h := norm_sub_norm_le (t : ℂ) z
    rw [Complex.norm_real, Real.norm_eq_abs, norm_sub_rev] at h
    linarith
  have hb : 1 ≤ π * |t| := by nlinarith [pi_gt_three]
  have hbase : π * |t| ≤ 2 * π * ‖z - t‖ := by nlinarith [pi_pos]
  have hpow : (π * |t|) ^ 2 ≤ (2 * π * ‖z - t‖) ^ k :=
    calc (π * |t|) ^ 2 ≤ (π * |t|) ^ k := pow_le_pow_right₀ hb hk
      _ ≤ (2 * π * ‖z - t‖) ^ k := pow_le_pow_left₀ (by positivity) hbase k
  rw [norm_fourier_gz hk hz t, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _),
    Real.rpow_neg (abs_nonneg t), Real.rpow_two]
  have hF : (0 : ℝ) ≤ ((k - 1).factorial : ℝ) := Nat.cast_nonneg _
  have hp2 : 0 < (π * |t|) ^ 2 := by positivity
  calc ((k - 1).factorial : ℝ) / (2 * π * ‖z - t‖) ^ k ≤ ((k - 1).factorial : ℝ) / (π * |t|) ^ 2 :=
        div_le_div_of_nonneg_left hF hp2 hpow
    _ = ((k - 1).factorial / π ^ 2 : ℝ) * (|t| ^ 2)⁻¹ := by
        rw [mul_pow, ← div_div, div_eq_mul_inv (((k - 1).factorial : ℝ) / π ^ 2) (|t| ^ 2)]

theorem fourier_gz_isBigO {k : ℕ} (hk : 2 ≤ k) {z : ℂ} (hz : 0 < z.im) :
    𝓕 (gz k z) =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-(2 : ℝ))) := by
  rw [cocompact_eq_atBot_atTop]
  refine IsBigO.sup ?_ ?_
  · refine IsBigO.of_bound ((k - 1).factorial / π ^ 2 : ℝ) ?_
    filter_upwards [eventually_le_atBot (-(2 * ‖z‖ + 2))] with t ht
    refine fourier_gz_bound hk hz ?_
    rw [abs_of_neg (by have := norm_nonneg z; linarith)]
    linarith
  · refine IsBigO.of_bound ((k - 1).factorial / π ^ 2 : ℝ) ?_
    filter_upwards [eventually_ge_atTop (2 * ‖z‖ + 2)] with t ht
    refine fourier_gz_bound hk hz ?_
    rw [abs_of_pos (by have := norm_nonneg z; linarith)]
    exact ht

/-! ## The Lipschitz formula -/

theorem summable_gz_nat (k : ℕ) {z : ℂ} (hz : 0 < z.im) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Summable fun n : ℕ => gz k z (x + ((n : ℤ) : ℝ)) := by
  have hc : 0 < 2 * π * z.im := by positivity
  have hs := (summable_pow_exp_succ (k - 1) hc).mul_left (Real.exp (2 * π * z.im))
  refine Summable.of_norm_bounded hs (fun n => ?_)
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hxn : 0 < x + ((n : ℤ) : ℝ) := by push_cast; linarith
  rw [norm_gz_of_pos k z hxn]
  push_cast
  have hpow : (x + (n : ℝ)) ^ (k - 1) ≤ ((n : ℝ) + 1) ^ (k - 1) :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have hexp : Real.exp (-(2 * π * z.im * (x + (n : ℝ))))
      ≤ Real.exp (2 * π * z.im) * Real.exp (-(2 * π * z.im * ((n : ℝ) + 1))) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  calc (x + (n : ℝ)) ^ (k - 1) * Real.exp (-(2 * π * z.im * (x + (n : ℝ))))
      ≤ ((n : ℝ) + 1) ^ (k - 1) * (Real.exp (2 * π * z.im) * Real.exp (-(2 * π * z.im * ((n : ℝ) + 1)))) :=
        mul_le_mul hpow hexp (Real.exp_pos _).le (by positivity)
    _ = Real.exp (2 * π * z.im) * (((n : ℝ) + 1) ^ (k - 1) * Real.exp (-(2 * π * z.im * ((n : ℝ) + 1)))) := by
        ring

/-- **The Lipschitz formula with a characteristic**: for `k ≥ 2`, `Im z > 0`, `0 < x < 1`,
`Σ_{J ≥ 0} (x + J)^{k-1} e^{2πi(x+J)z} = Σ_{n ∈ ℤ} (k-1)!/(-2πi(z - n))^k e^{2πinx}`. -/
theorem lipschitz_char {k : ℕ} (hk : 2 ≤ k) {z : ℂ} (hz : 0 < z.im) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ∑' J : ℕ, ((x + J : ℝ) : ℂ) ^ (k - 1) * Complex.exp (2 * π * Complex.I * ((x + J : ℝ) : ℂ) * z)
      = ∑' n : ℤ, ((k - 1).factorial : ℂ) / (-(2 * π * Complex.I * (z - n))) ^ k
          * Complex.exp (2 * π * Complex.I * n * x) := by
  have hP := Real.tsum_eq_tsum_fourier_of_rpow_decay (continuous_gz k z) (by norm_num : (1 : ℝ) < 2)
    (gz_isBigO hk hz) (fourier_gz_isBigO hk hz) x
  have hneg : ∀ n : ℕ, gz k z (x + ((-((n : ℤ) + 1) : ℤ) : ℝ)) = 0 := by
    intro n
    apply gz_of_nonpos hk
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    push_cast
    linarith
  have hs2 : Summable fun n : ℕ => gz k z (x + ((-((n : ℤ) + 1) : ℤ) : ℝ)) := by
    simp only [hneg]
    exact summable_zero
  rw [tsum_of_nat_of_neg_add_one (f := fun m : ℤ => gz k z (x + (m : ℝ))) (summable_gz_nat k hz hx0 hx1) hs2] at hP
  simp only [hneg, tsum_zero, add_zero] at hP
  have hL : ∀ J : ℕ, gz k z (x + ((J : ℤ) : ℝ))
      = ((x + J : ℝ) : ℂ) ^ (k - 1) * Complex.exp (2 * π * Complex.I * ((x + J : ℝ) : ℂ) * z) := by
    intro J
    have hJ0 : (0 : ℝ) ≤ (J : ℝ) := Nat.cast_nonneg J
    have hxJ : 0 < x + ((J : ℤ) : ℝ) := by push_cast; linarith
    rw [gz_of_pos k z hxJ]
    simp only [Int.cast_natCast]
  have hR : ∀ n : ℤ, 𝓕 (gz k z) n * fourier n (x : UnitAddCircle)
      = ((k - 1).factorial : ℂ) / (-(2 * π * Complex.I * (z - n))) ^ k
          * Complex.exp (2 * π * Complex.I * n * x) := by
    intro n
    rw [fourier_gz hk hz]
    simp only [fourier_coe_apply, Complex.ofReal_one, div_one, Complex.ofReal_intCast]
  rw [tsum_congr hL, tsum_congr hR] at hP
  exact hP

end Tower.C6
