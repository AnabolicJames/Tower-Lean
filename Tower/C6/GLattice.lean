import Mathlib
import Tower.C6.GLipschitz

/-!
# The Gram rung, step G3 (first half): the line letters as absolutely convergent lattice sums

For `k ≥ 3`, `y > 0` and real `x`, the lattice sum `L = Σ_{(n,b) ∈ ℤ²} e(nx)/(n·iy + b)^k` (`latT`, zero at the
origin) converges absolutely (`summable_norm_latT`, from Mathlib's `EisensteinSeries.summable_norm_eisSummand`).
Summed row by row (`n` fixed), with Mathlib's `EisensteinSeries.qExpansion_identity_pnat` for `n ≠ 0` (`row_pos`,
`row_neg`) and the Fourier series of the Bernoulli polynomials at `0` for `n = 0` (`row_zero`):
* `L = -(2πi)^k B_k/k! + ((-2πi)^k/(k-1)!) · 2 lc_k(x,y)` for even `k` (`lattice_rows_even`),
* `L = ((-2πi)^k/(k-1)!) · 2i ls_k(x,y)` for odd `k` (`lattice_rows_odd`).
The column sums (`b` fixed) give the σ-map (next wave).
-/

namespace Tower.C6

open Real Filter Topology Set

/-- The lattice term `e(nx)/(n·iy + b)^k` on `ℤ × ℤ` (zero at the origin). -/
noncomputable def latT (k : ℕ) (x y : ℝ) (p : ℤ × ℤ) : ℂ :=
  Complex.exp (2 * π * Complex.I * p.1 * x) / ((p.1 : ℂ) * ((y : ℂ) * Complex.I) + p.2) ^ k

/-- `iy` as a point of the upper half plane. -/
def iyH {y : ℝ} (hy : 0 < y) : UpperHalfPlane :=
  ⟨(y : ℂ) * Complex.I, by simpa using hy⟩

theorem norm_cexp_phase (n : ℤ) (x : ℝ) : ‖Complex.exp (2 * π * Complex.I * n * x)‖ = 1 := by
  have h : 2 * π * Complex.I * (n : ℂ) * (x : ℂ) = ((2 * π * n * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

theorem norm_latT (k : ℕ) (x : ℝ) {y : ℝ} (hy : 0 < y) (v : Fin 2 → ℤ) :
    ‖latT k x y (v 0, v 1)‖ = ‖EisensteinSeries.eisSummand k v (iyH hy)‖ := by
  unfold latT EisensteinSeries.eisSummand
  rw [norm_div, norm_cexp_phase, norm_zpow, norm_pow, zpow_neg, zpow_natCast, one_div]
  rfl

theorem summable_norm_latT {k : ℕ} (hk : 3 ≤ k) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    Summable fun p : ℤ × ℤ => ‖latT k x y p‖ := by
  have h := EisensteinSeries.summable_norm_eisSummand (k := (k : ℤ)) (by exact_mod_cast hk) (iyH hy)
  rw [← (finTwoArrowEquiv ℤ).summable_iff]
  exact h.congr (fun v => (norm_latT k x hy v).symm)

theorem summable_latT {k : ℕ} (hk : 3 ≤ k) (x : ℝ) {y : ℝ} (hy : 0 < y) : Summable (latT k x y) :=
  (summable_norm_latT hk x hy).of_norm

/-! ## The rows -/

/-- Row `n + 1`: `Σ_b 1/((n+1)iy + b)^k = ((-2πi)^k/(k-1)!) Σ_j (j+1)^{k-1} e^{-2π(n+1)(j+1)y}`. -/
theorem row_pos {k : ℕ} (hk : 3 ≤ k) {y : ℝ} (hy : 0 < y) (n : ℕ) :
    ∑' b : ℤ, 1 / (((n : ℂ) + 1) * ((y : ℂ) * Complex.I) + b) ^ k
      = (-2 * π * Complex.I) ^ k / ((k - 1).factorial : ℂ)
        * ∑' j : ℕ, ((((j : ℝ) + 1) ^ (k - 1) * Real.exp (-(2 * π * ((n : ℝ) + 1) * ((j : ℝ) + 1) * y)) : ℝ) : ℂ) := by
  have hz : 0 < (((n : ℂ) + 1) * ((y : ℂ) * Complex.I)).im := by
    have h1 : ((n : ℂ) + 1) * ((y : ℂ) * Complex.I) = ((((n : ℝ) + 1) * y : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h1, Complex.mul_I_im, Complex.ofReal_re]
    exact mul_pos (by positivity) hy
  have h := EisensteinSeries.qExpansion_identity_pnat (k := k - 1) (by omega)
    (⟨((n : ℂ) + 1) * ((y : ℂ) * Complex.I), hz⟩ : UpperHalfPlane)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at h
  have hcoe : ((⟨((n : ℂ) + 1) * ((y : ℂ) * Complex.I), hz⟩ : UpperHalfPlane) : ℂ)
      = ((n : ℂ) + 1) * ((y : ℂ) * Complex.I) := rfl
  rw [hcoe] at h
  rw [h, tsum_pnat_eq_tsum_succ (f := fun j : ℕ => (j : ℂ) ^ (k - 1)
    * Complex.exp (2 * π * Complex.I * (((n : ℂ) + 1) * ((y : ℂ) * Complex.I))) ^ j)]
  congr 1
  refine tsum_congr (fun j => ?_)
  beta_reduce
  have harg : 2 * π * Complex.I * (((n : ℂ) + 1) * ((y : ℂ) * Complex.I)) = -(2 * π * ((n : ℂ) + 1) * y) := by
    linear_combination (2 * π * ((n : ℂ) + 1) * (y : ℂ)) * Complex.I_sq
  rw [harg, ← Complex.exp_nat_mul]
  push_cast
  ring_nf

/-- Row `-(n + 1)`: `Σ_b 1/(-(n+1)iy + b)^k = (-1)^k Σ_b 1/((n+1)iy + b)^k`. -/
theorem row_neg (k : ℕ) (y : ℝ) (n : ℕ) :
    ∑' b : ℤ, 1 / ((-((n : ℂ) + 1)) * ((y : ℂ) * Complex.I) + b) ^ k
      = (-1) ^ k * ∑' b : ℤ, 1 / (((n : ℂ) + 1) * ((y : ℂ) * Complex.I) + b) ^ k := by
  rw [← (Equiv.neg ℤ).tsum_eq, ← tsum_mul_left]
  refine tsum_congr (fun b => ?_)
  have h : (-((n : ℂ) + 1)) * ((y : ℂ) * Complex.I) + ((Equiv.neg ℤ b : ℤ) : ℂ)
      = (-1) * (((n : ℂ) + 1) * ((y : ℂ) * Complex.I) + b) := by
    simp only [Equiv.neg_apply, Int.cast_neg]
    ring
  rw [h, mul_pow, one_div, one_div, mul_inv, ← one_div ((-1 : ℂ) ^ k)]
  congr 1
  rw [one_div, ← inv_pow, inv_neg, inv_one]

/-- Row `0`: `Σ_{b ≠ 0} 1/b^k = -(2πi)^k B_k/k!` for `k ≥ 2`. -/
theorem row_zero {k : ℕ} (hk : 2 ≤ k) :
    ∑' b : ℤ, 1 / (b : ℂ) ^ k = -(2 * π * Complex.I) ^ k / (k.factorial : ℂ) * ((bernoulli k : ℝ) : ℂ) := by
  have hB := hasSum_one_div_nat_pow_mul_fourier hk (x := 0) (by simp)
  simp only [QuotientAddGroup.mk_zero, fourier_eval_zero, bernoulliFun_eval_zero] at hB
  have hf : Summable fun b : ℤ => 1 / (b : ℂ) ^ k := by
    have h1 : Summable fun b : ℤ => ‖1 / (b : ℂ) ^ k‖ := by
      have h2 := (Real.summable_one_div_int_pow.mpr (by omega : 1 < k)).abs
      refine h2.congr (fun b => ?_)
      rw [norm_div, norm_one, norm_pow, Complex.norm_intCast, abs_div, abs_one, abs_pow]
    exact h1.of_norm
  have h0 : (1 : ℂ) / ((0 : ℤ) : ℂ) ^ k = 0 := by
    rw [Int.cast_zero, zero_pow (by omega), div_zero]
  have hsym := tsum_nat_add_neg hf
  simp only [h0, add_zero] at hsym
  rw [← hsym, ← hB.tsum_eq]
  refine tsum_congr (fun n => ?_)
  have hm : ((-1 : ℂ) ^ k)⁻¹ = (-1) ^ k := by rw [← inv_pow, inv_neg, inv_one]
  have hn : (((-(n : ℤ) : ℤ) : ℂ)) ^ k = (-1) ^ k * (n : ℂ) ^ k := by
    rw [Int.cast_neg, Int.cast_natCast, neg_pow]
  rw [hn, Int.cast_natCast]
  simp only [one_div, mul_inv, hm]
  ring

/-! ## The line letters as complex row sums -/

theorem ofReal_lc (k : ℕ) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    ((lc k x y : ℝ) : ℂ) = ∑' m : ℕ, ((Real.cos (2 * π * ((m : ℝ) + 1) * x) : ℝ) : ℂ)
      * ∑' j : ℕ, ((((j : ℝ) + 1) ^ (k - 1) * Real.exp (-(2 * π * ((m : ℝ) + 1) * ((j : ℝ) + 1) * y)) : ℝ) : ℂ) := by
  unfold lc
  rw [(summable_lc_term (k - 1) hy x).tsum_prod, Complex.ofReal_tsum]
  refine tsum_congr (fun m => ?_)
  rw [Complex.ofReal_tsum, ← tsum_mul_left]
  refine tsum_congr (fun j => ?_)
  unfold ew
  dsimp only
  push_cast
  ring

theorem ofReal_ls (k : ℕ) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    ((ls k x y : ℝ) : ℂ) = ∑' m : ℕ, ((Real.sin (2 * π * ((m : ℝ) + 1) * x) : ℝ) : ℂ)
      * ∑' j : ℕ, ((((j : ℝ) + 1) ^ (k - 1) * Real.exp (-(2 * π * ((m : ℝ) + 1) * ((j : ℝ) + 1) * y)) : ℝ) : ℂ) := by
  unfold ls
  rw [(summable_ls_term (k - 1) hy x).tsum_prod, Complex.ofReal_tsum]
  refine tsum_congr (fun m => ?_)
  rw [Complex.ofReal_tsum, ← tsum_mul_left]
  refine tsum_congr (fun j => ?_)
  unfold ew
  dsimp only
  push_cast
  ring

/-! ## The rows assembled -/

/-- The row sum `Σ_b latT (n, b) = e(nx) Σ_b 1/(n·iy + b)^k`. -/
theorem tsum_row (k : ℕ) (x y : ℝ) (n : ℤ) :
    ∑' b : ℤ, latT k x y (n, b)
      = Complex.exp (2 * π * Complex.I * n * x) * ∑' b : ℤ, 1 / ((n : ℂ) * ((y : ℂ) * Complex.I) + b) ^ k := by
  rw [← tsum_mul_left]
  refine tsum_congr (fun b => ?_)
  unfold latT
  dsimp only
  rw [mul_one_div]

theorem lattice_rows {k : ℕ} (hk : 3 ≤ k) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    ∑' p : ℤ × ℤ, latT k x y p
      = -(2 * π * Complex.I) ^ k / (k.factorial : ℂ) * ((bernoulli k : ℝ) : ℂ)
        + (-2 * π * Complex.I) ^ k / ((k - 1).factorial : ℂ)
          * ∑' n : ℕ, (Complex.exp (2 * π * Complex.I * ((n : ℂ) + 1) * x)
              + (-1) ^ k * Complex.exp (2 * π * Complex.I * (-((n : ℂ) + 1)) * x))
            * ∑' j : ℕ, ((((j : ℝ) + 1) ^ (k - 1)
                * Real.exp (-(2 * π * ((n : ℝ) + 1) * ((j : ℝ) + 1) * y)) : ℝ) : ℂ) := by
  have hS := summable_latT hk x hy
  have hrows : Summable fun n : ℤ => ∑' b : ℤ, latT k x y (n, b) := hS.prod
  rw [hS.tsum_prod]
  have hpos : Summable fun n : ℕ => ∑' b : ℤ, latT k x y ((n : ℤ), b) :=
    hrows.comp_injective Nat.cast_injective
  have hneg : Summable fun n : ℕ => ∑' b : ℤ, latT k x y (-((n : ℤ) + 1), b) :=
    hrows.comp_injective (fun a b h => by simpa using h)
  rw [tsum_of_nat_of_neg_add_one (f := fun n : ℤ => ∑' b : ℤ, latT k x y (n, b)) hpos hneg]
  beta_reduce
  rw [hpos.tsum_eq_zero_add]
  beta_reduce
  have h0 : ∑' b : ℤ, latT k x y (((0 : ℕ) : ℤ), b)
      = -(2 * π * Complex.I) ^ k / (k.factorial : ℂ) * ((bernoulli k : ℝ) : ℂ) := by
    rw [tsum_row, ← row_zero (by omega : 2 ≤ k)]
    simp
  have hP : ∀ n : ℕ, ∑' b : ℤ, latT k x y (((n + 1 : ℕ) : ℤ), b)
      = Complex.exp (2 * π * Complex.I * ((n : ℂ) + 1) * x)
        * ((-2 * π * Complex.I) ^ k / ((k - 1).factorial : ℂ)
          * ∑' j : ℕ, ((((j : ℝ) + 1) ^ (k - 1)
              * Real.exp (-(2 * π * ((n : ℝ) + 1) * ((j : ℝ) + 1) * y)) : ℝ) : ℂ)) := by
    intro n
    rw [tsum_row, ← row_pos hk hy n]
    first
      | (push_cast; done)
      | (push_cast; ring)
  have hN : ∀ n : ℕ, ∑' b : ℤ, latT k x y (-((n : ℤ) + 1), b)
      = (-1) ^ k * Complex.exp (2 * π * Complex.I * (-((n : ℂ) + 1)) * x)
        * ((-2 * π * Complex.I) ^ k / ((k - 1).factorial : ℂ)
          * ∑' j : ℕ, ((((j : ℝ) + 1) ^ (k - 1)
              * Real.exp (-(2 * π * ((n : ℝ) + 1) * ((j : ℝ) + 1) * y)) : ℝ) : ℂ)) := by
    intro n
    rw [tsum_row, ← row_pos hk hy n]
    have h := row_neg k y n
    push_cast
    rw [h]
    ring
  simp only [hP, hN]
  rw [h0, add_assoc, ← Summable.tsum_add]
  · congr 1
    rw [← tsum_mul_left]
    refine tsum_congr (fun n => ?_)
    ring
  · exact (hpos.comp_injective (add_left_injective 1)).congr (fun n => hP n)
  · exact hneg.congr (fun n => hN n)

end Tower.C6
