import Mathlib
import Tower.C6.GLattice

/-!
# The Gram rung, step G3 (second half): the lattice sums by columns, and the σ-map for `k ≥ 3`

The lattice sum `L = Σ_{(n,b) ∈ ℤ²} e(nx)/(n·iy + b)^k` of `GLattice.lean`, summed by columns (`b` fixed) for
`0 < x < 1`: the column `b = 0` is the Fourier series of the Bernoulli polynomial (`col_zero`), the columns `b ≠ 0`
are the Lipschitz formula with a characteristic (`col_pos`, `col_neg`, through `lipschitz_char'`).  So
`L = (iy)^{-k} (-(2πi)^k B_k(x)/k! + ((-2πi)^k/(k-1)!) ((-1)^k hT_k(x, 1/y) + hT_k(1-x, 1/y)))` (`lattice_cols`), and with
`lattice_rows`, **`sigma_map`**: Brunault–Zudilin's `E^(k)_(0,x)(iy) = i^k y^{-k} E^(k)_(x,0)(i/y)` for `k ≥ 3`.
-/

namespace Tower.C6

open Real Filter Topology Set

/-- The Lipschitz formula in the form `Σ_n e(nx)/(z - n)^k = ((-2πi)^k/(k-1)!) Σ_J (x+J)^{k-1} e((x+J)z)`. -/
theorem lipschitz_char' {k : ℕ} (hk : 2 ≤ k) {z : ℂ} (hz : 0 < z.im) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ∑' n : ℤ, Complex.exp (2 * π * Complex.I * n * x) / (z - n) ^ k
      = (-2 * π * Complex.I) ^ k / ((k - 1).factorial : ℂ)
        * ∑' J : ℕ, ((x + J : ℝ) : ℂ) ^ (k - 1) * Complex.exp (2 * π * Complex.I * ((x + J : ℝ) : ℂ) * z) := by
  rw [lipschitz_char hk hz hx0 hx1, ← tsum_mul_left]
  refine tsum_congr (fun n => ?_)
  have hf : ((k - 1).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have h2 : (-2 * π * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hzn : z - n ≠ 0 := by
    intro h
    have : (z - n).im = 0 := by rw [h, Complex.zero_im]
    simp at this
    linarith
  rw [show (-(2 * π * Complex.I * (z - n))) ^ k = (-2 * π * Complex.I) ^ k * (z - n) ^ k by
    rw [← mul_pow]
    congr 1
    ring]
  have hc1 : ((-2 * π * Complex.I) ^ k : ℂ) ≠ 0 := pow_ne_zero _ h2
  have hw : ((z - n) ^ k : ℂ) ≠ 0 := pow_ne_zero _ hzn
  first
    | (field_simp; done)
    | (field_simp; ring)

/-! ## The columns -/

/-- Column `b = 0`: `Σ_n e(nx)/(n·iy)^k = (iy)^{-k} (-(2πi)^k B_k(x)/k!)`. -/
theorem col_zero {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {y : ℝ} (hy : 0 < y) :
    ∑' n : ℤ, latT k x y (n, 0)
      = (((y : ℂ) * Complex.I) ^ k)⁻¹ * (-(2 * π * Complex.I) ^ k / (k.factorial : ℂ) * ((bernoulliFun k x : ℝ) : ℂ)) := by
  have hB := hasSum_one_div_nat_pow_mul_fourier hk ⟨hx0, hx1⟩
  have hf : Summable (fun n : ℤ => Complex.exp (2 * π * Complex.I * n * x) / (n : ℂ) ^ k) := by
    have h1 : Summable fun n : ℤ => ‖Complex.exp (2 * π * Complex.I * n * x) / (n : ℂ) ^ k‖ := by
      have h2 := (Real.summable_one_div_int_pow.mpr (by omega : 1 < k)).abs
      refine h2.congr (fun n => ?_)
      rw [norm_div, norm_cexp_phase, norm_pow, Complex.norm_intCast, abs_div, abs_one, abs_pow]
    exact h1.of_norm
  have hsym := tsum_nat_add_neg hf
  have h0 : Complex.exp (2 * π * Complex.I * ((0 : ℤ) : ℂ) * x) / ((0 : ℤ) : ℂ) ^ k = 0 := by
    rw [Int.cast_zero, zero_pow (by omega), div_zero]
  rw [h0, add_zero] at hsym
  have hcol : ∀ n : ℤ, latT k x y (n, 0)
      = (((y : ℂ) * Complex.I) ^ k)⁻¹ * (Complex.exp (2 * π * Complex.I * n * x) / (n : ℂ) ^ k) := by
    intro n
    unfold latT
    dsimp only
    rw [Int.cast_zero, add_zero, mul_pow]
    ring
  rw [tsum_congr hcol, tsum_mul_left, ← hsym, ← hB.tsum_eq]
  congr 1
  refine tsum_congr (fun n => ?_)
  have hm : ((-1 : ℂ) ^ k)⁻¹ = (-1) ^ k := by rw [← inv_pow, inv_neg, inv_one]
  rw [Int.cast_neg, Int.cast_natCast, neg_pow, fourier_coe_apply, fourier_coe_apply]
  simp only [Complex.ofReal_one, div_one, Int.cast_neg, Int.cast_natCast]
  simp only [div_eq_mul_inv, one_mul, mul_inv, hm]
  ring

/-- The point `z = i(b+1)/y` of the upper half plane. -/
theorem im_zb (b : ℕ) {y : ℝ} (hy : 0 < y) : 0 < (Complex.I * ((((b : ℝ) + 1) * y⁻¹ : ℝ) : ℂ)).im := by
  rw [Complex.I_mul_im, Complex.ofReal_re]
  exact mul_pos (by positivity) (inv_pos.mpr hy)

theorem exp_zb (b : ℕ) (y w : ℝ) :
    Complex.exp (2 * π * Complex.I * (w : ℂ) * (Complex.I * ((((b : ℝ) + 1) * y⁻¹ : ℝ) : ℂ)))
      = ((Real.exp (-(2 * π * ((b : ℝ) + 1) * w * (1 / y))) : ℝ) : ℂ) := by
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  linear_combination (2 * π * (w : ℂ) * ((b : ℂ) + 1) * (y : ℂ)⁻¹) * Complex.I_sq

/-- Column `b + 1 ≥ 1`. -/
theorem col_pos {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {y : ℝ} (hy : 0 < y) (b : ℕ) :
    ∑' n : ℤ, latT k x y (n, (b : ℤ) + 1)
      = (((y : ℂ) * Complex.I) ^ k)⁻¹ * ((-1) ^ k * ((-2 * π * Complex.I) ^ k / ((k - 1).factorial : ℂ)
        * ∑' J : ℕ, (((((J : ℝ) + x) ^ (k - 1) * Real.exp (-(2 * π * ((b : ℝ) + 1) * ((J : ℝ) + x) * (1 / y)))) : ℝ) : ℂ))) := by
  set z : ℂ := Complex.I * ((((b : ℝ) + 1) * y⁻¹ : ℝ) : ℂ) with hzdef
  have hz : 0 < z.im := im_zb b hy
  have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hyinv : (y : ℂ) * (y : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hy0
  have hm : ((-1 : ℂ) ^ k)⁻¹ = (-1) ^ k := by rw [← inv_pow, inv_neg, inv_one]
  have hW : ∀ n : ℤ, (n : ℂ) * ((y : ℂ) * Complex.I) + (((b : ℤ) + 1 : ℤ) : ℂ)
      = -((y : ℂ) * Complex.I) * (z - n) := by
    intro n
    rw [hzdef]
    push_cast
    linear_combination (((b : ℂ) + 1) * (y : ℂ) * (y : ℂ)⁻¹) * Complex.I_sq - ((b : ℂ) + 1) * hyinv
  have hpt : ∀ n : ℤ, latT k x y (n, (b : ℤ) + 1)
      = (((y : ℂ) * Complex.I) ^ k)⁻¹ * ((-1) ^ k * (Complex.exp (2 * π * Complex.I * n * x) / (z - n) ^ k)) := by
    intro n
    unfold latT
    dsimp only
    rw [hW n, mul_pow, neg_pow]
    simp only [div_eq_mul_inv, mul_inv, hm]
    ring
  rw [tsum_congr hpt, tsum_mul_left, tsum_mul_left, lipschitz_char' hk hz hx0 hx1]
  congr 3
  refine tsum_congr (fun J => ?_)
  rw [hzdef, exp_zb b y (x + J)]
  push_cast
  ring_nf

/-- Column `-(b + 1) ≤ -1`. -/
theorem col_neg {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {y : ℝ} (hy : 0 < y) (b : ℕ) :
    ∑' n : ℤ, latT k x y (n, -((b : ℤ) + 1))
      = (((y : ℂ) * Complex.I) ^ k)⁻¹ * ((-2 * π * Complex.I) ^ k / ((k - 1).factorial : ℂ)
        * ∑' J : ℕ, (((((J : ℝ) + (1 - x)) ^ (k - 1)
            * Real.exp (-(2 * π * ((b : ℝ) + 1) * ((J : ℝ) + (1 - x)) * (1 / y)))) : ℝ) : ℂ)) := by
  set z : ℂ := Complex.I * ((((b : ℝ) + 1) * y⁻¹ : ℝ) : ℂ) with hzdef
  have hz : 0 < z.im := im_zb b hy
  have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hyinv : (y : ℂ) * (y : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hy0
  have hW : ∀ n : ℤ, (n : ℂ) * ((y : ℂ) * Complex.I) + ((-((b : ℤ) + 1) : ℤ) : ℂ)
      = ((y : ℂ) * Complex.I) * (z - ((-n : ℤ) : ℂ)) := by
    intro n
    rw [hzdef]
    push_cast
    linear_combination (-(((b : ℂ) + 1) * (y : ℂ) * (y : ℂ)⁻¹)) * Complex.I_sq + ((b : ℂ) + 1) * hyinv
  have hphase : ∀ n : ℤ, Complex.exp (2 * π * Complex.I * n * x)
      = Complex.exp (2 * π * Complex.I * ((-n : ℤ) : ℂ) * ((1 - x : ℝ) : ℂ)) := by
    intro n
    have h1 := Complex.exp_int_mul_two_pi_mul_I n
    rw [← mul_one (Complex.exp (2 * π * Complex.I * ((-n : ℤ) : ℂ) * ((1 - x : ℝ) : ℂ))), ← h1,
      ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hpt : ∀ n : ℤ, latT k x y (n, -((b : ℤ) + 1))
      = (((y : ℂ) * Complex.I) ^ k)⁻¹
        * (Complex.exp (2 * π * Complex.I * ((-n : ℤ) : ℂ) * ((1 - x : ℝ) : ℂ)) / (z - ((-n : ℤ) : ℂ)) ^ k) := by
    intro n
    unfold latT
    dsimp only
    rw [hW n, hphase n, mul_pow]
    ring
  have hx0' : 0 < 1 - x := by linarith
  have hx1' : 1 - x < 1 := by linarith
  rw [tsum_congr hpt, tsum_mul_left]
  congr 1
  have hneg := (Equiv.neg ℤ).tsum_eq
    (fun m : ℤ => Complex.exp (2 * π * Complex.I * (m : ℂ) * ((1 - x : ℝ) : ℂ)) / (z - (m : ℂ)) ^ k)
  simp only [Equiv.neg_apply] at hneg
  rw [hneg, lipschitz_char' hk hz hx0' hx1']
  congr 1
  refine tsum_congr (fun J => ?_)
  rw [hzdef, exp_zb b y (1 - x + J)]
  push_cast
  ring_nf

/-! ## The lattice sum by columns, and the σ-map -/

theorem ofReal_hT (k : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) {Y : ℝ} (hY : 0 < Y) :
    ((hT k x Y : ℝ) : ℂ) = ∑' b : ℕ, ∑' J : ℕ, (((((J : ℝ) + x) ^ (k - 1)
      * Real.exp (-(2 * π * ((b : ℝ) + 1) * ((J : ℝ) + x) * Y))) : ℝ) : ℂ) := by
  unfold hT
  rw [(summable_hT_term k hx0 hx1 hY).tsum_prod, Complex.ofReal_tsum]
  refine tsum_congr (fun b => ?_)
  exact (Complex.ofReal_tsum _).trans (tsum_congr fun J => rfl)

/-- **The lattice sum by columns**, `0 < x < 1`, `k ≥ 3`. -/
theorem lattice_cols {k : ℕ} (hk : 3 ≤ k) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {y : ℝ} (hy : 0 < y) :
    ∑' p : ℤ × ℤ, latT k x y p
      = (((y : ℂ) * Complex.I) ^ k)⁻¹ * (-(2 * π * Complex.I) ^ k / (k.factorial : ℂ) * ((bernoulliFun k x : ℝ) : ℂ)
        + (-2 * π * Complex.I) ^ k / ((k - 1).factorial : ℂ)
          * ((-1) ^ k * ((hT k x (1 / y) : ℝ) : ℂ) + ((hT k (1 - x) (1 / y) : ℝ) : ℂ))) := by
  have hS := summable_latT hk x hy
  have hU : Summable (Function.uncurry fun (n b : ℤ) => latT k x y (n, b)) := hS
  have hcols : Summable fun b : ℤ => ∑' n : ℤ, latT k x y (n, b) :=
    (hS.comp_injective Prod.swap_injective).prod
  rw [hS.tsum_prod, ← hU.tsum_comm]
  beta_reduce
  have hp : Summable fun b : ℕ => ∑' n : ℤ, latT k x y (n, (b : ℤ)) := hcols.comp_injective Nat.cast_injective
  have hn : Summable fun b : ℕ => ∑' n : ℤ, latT k x y (n, -((b : ℤ) + 1)) :=
    hcols.comp_injective (fun a b h => by simpa using h)
  rw [tsum_of_nat_of_neg_add_one (f := fun b : ℤ => ∑' n : ℤ, latT k x y (n, b)) hp hn]
  beta_reduce
  rw [hp.tsum_eq_zero_add]
  beta_reduce
  have h0 : ∑' n : ℤ, latT k x y (n, ((0 : ℕ) : ℤ))
      = (((y : ℂ) * Complex.I) ^ k)⁻¹ * (-(2 * π * Complex.I) ^ k / (k.factorial : ℂ) * ((bernoulliFun k x : ℝ) : ℂ)) := by
    rw [Nat.cast_zero]
    exact col_zero (by omega) hx0.le hx1.le hy
  have hP : ∀ b : ℕ, ∑' n : ℤ, latT k x y (n, ((b + 1 : ℕ) : ℤ))
      = (((y : ℂ) * Complex.I) ^ k)⁻¹ * ((-1) ^ k * ((-2 * π * Complex.I) ^ k / ((k - 1).factorial : ℂ)
        * ∑' J : ℕ, (((((J : ℝ) + x) ^ (k - 1) * Real.exp (-(2 * π * ((b : ℝ) + 1) * ((J : ℝ) + x) * (1 / y)))) : ℝ) : ℂ))) := by
    intro b
    rw [Nat.cast_add, Nat.cast_one]
    exact col_pos (by omega) hx0 hx1 hy b
  simp only [hP, col_neg (by omega : 2 ≤ k) hx0 hx1 hy]
  rw [h0, ofReal_hT k hx0 hx1.le (by positivity : (0 : ℝ) < 1 / y),
    ofReal_hT k (by linarith : (0 : ℝ) < 1 - x) (by linarith) (by positivity : (0 : ℝ) < 1 / y)]
  simp only [tsum_mul_left]
  ring

/-- **The σ-map for `k ≥ 3`** (complex form): the rows of `lattice_rows` equal the columns of `lattice_cols`. -/
theorem sigma_map {k : ℕ} (hk : 3 ≤ k) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {y : ℝ} (hy : 0 < y) :
    -(2 * π * Complex.I) ^ k / (k.factorial : ℂ) * ((bernoulli k : ℝ) : ℂ)
        + (-2 * π * Complex.I) ^ k / ((k - 1).factorial : ℂ)
          * ∑' n : ℕ, (Complex.exp (2 * π * Complex.I * ((n : ℂ) + 1) * x)
              + (-1) ^ k * Complex.exp (2 * π * Complex.I * (-((n : ℂ) + 1)) * x))
            * ∑' j : ℕ, ((((j : ℝ) + 1) ^ (k - 1)
                * Real.exp (-(2 * π * ((n : ℝ) + 1) * ((j : ℝ) + 1) * y)) : ℝ) : ℂ)
      = (((y : ℂ) * Complex.I) ^ k)⁻¹ * (-(2 * π * Complex.I) ^ k / (k.factorial : ℂ) * ((bernoulliFun k x : ℝ) : ℂ)
        + (-2 * π * Complex.I) ^ k / ((k - 1).factorial : ℂ)
          * ((-1) ^ k * ((hT k x (1 / y) : ℝ) : ℂ) + ((hT k (1 - x) (1 / y) : ℝ) : ℂ))) :=
  (lattice_rows hk x hy).symm.trans (lattice_cols hk hx0 hx1 hy)

end Tower.C6
