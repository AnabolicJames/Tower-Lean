import Mathlib
import Tower.C6.GSigma

/-!
# The Gram rung, step G3: the σ-map in real form for `k ≥ 3`

From `sigma_map` (complex): the row sum is `2 lc_k` for even `k` and `2i ls_k` for odd `k` (`row_sum_even`, `row_sum_odd`);
dividing by `(-2πi)^k/(k-1)!` (`sigma_map_norm`) and computing `(iy)^{-k}`:
* **`sigma_map_even`**: `B_k/k - 2 lc_k(x,y) = (-1)^{k/2} y^{-k} (B_k(x)/k - hT_k(x, 1/y) - hT_k(1-x, 1/y))`,
* **`sigma_map_odd`**: `-2 ls_k(x,y) = (-1)^{(k-1)/2} y^{-k} (B_k(x)/k - hT_k(x, 1/y) + hT_k(1-x, 1/y))`,
for `0 < x < 1`, `y > 0` and `k ≥ 3`.
-/

namespace Tower.C6

open Real Filter Topology Set

/-- The phase `e((n+1)x)` as `exp(iθ)`, `θ = 2π(n+1)x`. -/
theorem phase_pos (n : ℕ) (x : ℝ) :
    Complex.exp (2 * π * Complex.I * ((n : ℂ) + 1) * x)
      = Complex.exp (((2 * π * ((n : ℝ) + 1) * x : ℝ) : ℂ) * Complex.I) := by
  congr 1
  push_cast
  ring

/-- The phase `e(-(n+1)x)` as `exp(-iθ)`. -/
theorem phase_neg (n : ℕ) (x : ℝ) :
    Complex.exp (2 * π * Complex.I * (-((n : ℂ) + 1)) * x)
      = Complex.exp (-((2 * π * ((n : ℝ) + 1) * x : ℝ) : ℂ) * Complex.I) := by
  congr 1
  push_cast
  ring

/-- The row sum of `lattice_rows` for even `k` is `2 lc_k`. -/
theorem row_sum_even {k : ℕ} (he : Even k) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    ∑' n : ℕ, (Complex.exp (2 * π * Complex.I * ((n : ℂ) + 1) * x)
        + (-1) ^ k * Complex.exp (2 * π * Complex.I * (-((n : ℂ) + 1)) * x))
      * ∑' j : ℕ, ((((j : ℝ) + 1) ^ (k - 1) * Real.exp (-(2 * π * ((n : ℝ) + 1) * ((j : ℝ) + 1) * y)) : ℝ) : ℂ)
    = 2 * ((lc k x y : ℝ) : ℂ) := by
  rw [ofReal_lc k x hy, ← tsum_mul_left]
  refine tsum_congr (fun n => ?_)
  have hc : Complex.exp (2 * π * Complex.I * ((n : ℂ) + 1) * x)
      + (-1) ^ k * Complex.exp (2 * π * Complex.I * (-((n : ℂ) + 1)) * x)
      = 2 * ((Real.cos (2 * π * ((n : ℝ) + 1) * x) : ℝ) : ℂ) := by
    rw [he.neg_one_pow, Complex.ofReal_cos, phase_pos n x, phase_neg n x]
    linear_combination (-1 : ℂ) * Complex.two_cos (((2 * π * ((n : ℝ) + 1) * x : ℝ) : ℂ))
  rw [hc, mul_assoc]

/-- The row sum of `lattice_rows` for odd `k` is `2i ls_k`. -/
theorem row_sum_odd {k : ℕ} (ho : Odd k) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    ∑' n : ℕ, (Complex.exp (2 * π * Complex.I * ((n : ℂ) + 1) * x)
        + (-1) ^ k * Complex.exp (2 * π * Complex.I * (-((n : ℂ) + 1)) * x))
      * ∑' j : ℕ, ((((j : ℝ) + 1) ^ (k - 1) * Real.exp (-(2 * π * ((n : ℝ) + 1) * ((j : ℝ) + 1) * y)) : ℝ) : ℂ)
    = 2 * Complex.I * ((ls k x y : ℝ) : ℂ) := by
  rw [ofReal_ls k x hy, ← tsum_mul_left]
  refine tsum_congr (fun n => ?_)
  have hc : Complex.exp (2 * π * Complex.I * ((n : ℂ) + 1) * x)
      + (-1) ^ k * Complex.exp (2 * π * Complex.I * (-((n : ℂ) + 1)) * x)
      = 2 * Complex.I * ((Real.sin (2 * π * ((n : ℝ) + 1) * x) : ℝ) : ℂ) := by
    rw [ho.neg_one_pow, Complex.ofReal_sin, phase_pos n x, phase_neg n x]
    linear_combination (-Complex.I) * Complex.two_sin (((2 * π * ((n : ℝ) + 1) * x : ℝ) : ℂ))
      + (Complex.exp (((2 * π * ((n : ℝ) + 1) * x : ℝ) : ℂ) * Complex.I)
        - Complex.exp (-((2 * π * ((n : ℝ) + 1) * x : ℝ) : ℂ) * Complex.I)) * Complex.I_sq
  rw [hc, mul_assoc]

/-- `sigma_map` divided by `(-2πi)^k/(k-1)!`. -/
theorem sigma_map_norm {k : ℕ} (hk : 3 ≤ k) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {y : ℝ} (hy : 0 < y) :
    -(-1) ^ k * ((bernoulli k : ℝ) : ℂ) / k
        + ∑' n : ℕ, (Complex.exp (2 * π * Complex.I * ((n : ℂ) + 1) * x)
              + (-1) ^ k * Complex.exp (2 * π * Complex.I * (-((n : ℂ) + 1)) * x))
            * ∑' j : ℕ, ((((j : ℝ) + 1) ^ (k - 1)
                * Real.exp (-(2 * π * ((n : ℝ) + 1) * ((j : ℝ) + 1) * y)) : ℝ) : ℂ)
      = (((y : ℂ) * Complex.I) ^ k)⁻¹ * (-(-1) ^ k * ((bernoulliFun k x : ℝ) : ℂ) / k
        + ((-1) ^ k * ((hT k x (1 / y) : ℝ) : ℂ) + ((hT k (1 - x) (1 / y) : ℝ) : ℂ))) := by
  have h := sigma_map hk hx0 hx1 hy
  have h2 : (-2 * π * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hf : ((k - 1).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  set c : ℂ := (-2 * π * Complex.I) ^ k / ((k - 1).factorial : ℂ) with hcdef
  have hc : c ≠ 0 := div_ne_zero (pow_ne_zero _ h2) hf
  have hpow : (2 * π * Complex.I) ^ k = (-1) ^ k * (-2 * π * Complex.I) ^ k := by
    rw [← mul_pow]
    congr 1
    ring
  have hfact : (k.factorial : ℂ) = (k : ℂ) * ((k - 1).factorial : ℂ) := by
    first
      | (rw [← Nat.mul_factorial_pred (show k ≠ 0 by omega), Nat.cast_mul]; done)
      | exact_mod_cast (Nat.mul_factorial_pred (show k ≠ 0 by omega)).symm
  have e : ∀ B : ℂ, -(2 * π * Complex.I) ^ k / (k.factorial : ℂ) * B = c * (-(-1) ^ k * B / k) := by
    intro B
    rw [hpow, hfact, hcdef]
    first
      | (ring; done)
      | (field_simp; done)
      | (field_simp; ring)
  rw [e, e] at h
  apply mul_left_cancel₀ hc
  linear_combination h

/-- **The σ-map for even `k ≥ 4`**: `B_k/k - 2 lc_k(x,y) = (-1)^{k/2} y^{-k} (B_k(x)/k - hT_k(x,1/y) - hT_k(1-x,1/y))`. -/
theorem sigma_map_even {k : ℕ} (hk : 3 ≤ k) (he : Even k) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {y : ℝ} (hy : 0 < y) :
    (bernoulli k : ℝ) / k - 2 * lc k x y
      = (-1) ^ (k / 2) / y ^ k * (bernoulliFun k x / k - hT k x (1 / y) - hT k (1 - x) (1 / y)) := by
  have h := sigma_map_norm hk hx0 hx1 hy
  rw [row_sum_even he x hy, he.neg_one_pow] at h
  obtain ⟨j, hj⟩ := he
  have hk2 : k / 2 = j := by omega
  have hI : Complex.I ^ k = (-1) ^ j := by
    rw [hj, ← two_mul, pow_mul, Complex.I_sq]
  have hmj : ((-1 : ℂ) ^ j)⁻¹ = (-1) ^ j := by rw [← inv_pow, inv_neg_one]
  rw [mul_pow, hI, mul_inv, hmj] at h
  apply Complex.ofReal_injective
  rw [hk2]
  push_cast at h ⊢
  linear_combination (-1 : ℂ) * h

/-- **The σ-map for odd `k ≥ 3`**: `-2 ls_k(x,y) = (-1)^{(k-1)/2} y^{-k} (B_k(x)/k - hT_k(x,1/y) + hT_k(1-x,1/y))`. -/
theorem sigma_map_odd {k : ℕ} (hk : 3 ≤ k) (ho : Odd k) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {y : ℝ} (hy : 0 < y) :
    -2 * ls k x y
      = (-1) ^ ((k - 1) / 2) / y ^ k * (bernoulliFun k x / k - hT k x (1 / y) + hT k (1 - x) (1 / y)) := by
  have h := sigma_map_norm hk hx0 hx1 hy
  have hB : bernoulli k = 0 := bernoulli_eq_zero_of_odd ho (by omega)
  rw [row_sum_odd ho x hy, ho.neg_one_pow, hB] at h
  obtain ⟨m, hm⟩ := ho
  have hk2 : (k - 1) / 2 = m := by omega
  have hI : Complex.I ^ k = (-1) ^ m * Complex.I := by
    rw [hm, pow_succ, pow_mul, Complex.I_sq]
  have hmm : ((-1 : ℂ) ^ m)⁻¹ = (-1) ^ m := by rw [← inv_pow, inv_neg_one]
  rw [mul_pow, hI, mul_inv, mul_inv, hmm, Complex.inv_I] at h
  apply Complex.ofReal_injective
  rw [hk2]
  push_cast at h ⊢
  linear_combination Complex.I * h
    - (2 * ((ls k x y : ℝ) : ℂ) + (-1) ^ m * ((y : ℂ) ^ k)⁻¹
        * ((bernoulliFun k x : ℂ) / k - (hT k x (1 / y) : ℂ) + (hT k (1 - x) (1 / y) : ℂ))) * Complex.I_sq

end Tower.C6
