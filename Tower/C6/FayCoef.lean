import Mathlib
import Tower.C6.FLDeriv

/-!
# The Gram rung, step 9 (part 1): the coefficient algebra of Fay's identity

With `q = e^{-2πy}` the line letters are bilateral Fourier series in the characteristic,
`Λ_k(x) = Σ_{m ∈ ℤ} c_k(m) e(mx)`, with `c_k(m) = p_k(u(m))` for `m ≠ 0`, where `u(m) = 1/(1 - q^m)` (`uq`) and
`p_1 = u`, `p_{k+1} = (u² - u) p_k'` (`pk`; `Σ_{n ≥ 1} n^{k-1} Q^n = p_k(1/(1-Q))` for `k ≥ 2`), and `c_k(0) = -B_k/k`
(`c_1(0) = 1/2`; `c0`).  This file has the coefficient function `cF k q m` and the two facts about `u` from which the
pointwise form of Fay's identity follows by polynomial algebra (`Tower/C6/FayPoint.lean`):

* `uq_mul`: `u(m) u(n) = u(m+n) (u(m) + u(n) - 1)` (the partial-fraction identity
  `1/((1-A)(1-B)) = (1/(1-AB)) (1/(1-A) + 1/(1-B) - 1)`),
* `uq_neg`: `u(-n) = 1 - u(n)`.
-/

namespace Tower.C6

open Real

/-- `u(m) = 1/(1 - q^m)`. -/
noncomputable def uq (q : ℝ) (m : ℤ) : ℝ := (1 - q ^ m)⁻¹

theorem zpow_ne_one_of_ne {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {m : ℤ} (hm : m ≠ 0) : q ^ m ≠ 1 :=
  fun h => hm ((zpow_eq_one_iff_right₀ hq0.le hq1.ne).mp h)

/-- The three-term relation `u(m) u(n) = u(m+n) (u(m) + u(n) - 1)`. -/
theorem uq_mul {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0) (hmn : m + n ≠ 0) :
    uq q m * uq q n = uq q (m + n) * (uq q m + uq q n - 1) := by
  have h1 : 1 - q ^ m ≠ 0 := sub_ne_zero.mpr (zpow_ne_one_of_ne hq0 hq1 hm).symm
  have h2 : 1 - q ^ n ≠ 0 := sub_ne_zero.mpr (zpow_ne_one_of_ne hq0 hq1 hn).symm
  have h3 : 1 - q ^ m * q ^ n ≠ 0 := by
    rw [← zpow_add₀ hq0.ne']
    exact sub_ne_zero.mpr (zpow_ne_one_of_ne hq0 hq1 hmn).symm
  have ea : (1 - q ^ m) * (1 - q ^ m)⁻¹ = 1 := mul_inv_cancel₀ h1
  have eb : (1 - q ^ n) * (1 - q ^ n)⁻¹ = 1 := mul_inv_cancel₀ h2
  have ec : (1 - q ^ m * q ^ n) * (1 - q ^ m * q ^ n)⁻¹ = 1 := mul_inv_cancel₀ h3
  unfold uq
  rw [zpow_add₀ hq0.ne']
  linear_combination (-((1 - q ^ m)⁻¹ * (1 - q ^ n)⁻¹)) * ec
    - (1 - q ^ m * q ^ n)⁻¹ * (((1 - q ^ n) * (1 - q ^ n)⁻¹ - (1 - q ^ n)⁻¹) * ea + (1 - (1 - q ^ m)⁻¹) * eb)

/-- The reflection `u(-n) = 1 - u(n)`. -/
theorem uq_neg {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {n : ℤ} (hn : n ≠ 0) : uq q (-n) = 1 - uq q n := by
  have h0 : q ^ n ≠ 0 := zpow_ne_zero n hq0.ne'
  have h2 : 1 - q ^ n ≠ 0 := sub_ne_zero.mpr (zpow_ne_one_of_ne hq0 hq1 hn).symm
  have eB : q ^ n * (q ^ n)⁻¹ = 1 := mul_inv_cancel₀ h0
  have eb : (1 - q ^ n) * (1 - q ^ n)⁻¹ = 1 := mul_inv_cancel₀ h2
  have key : (1 - (q ^ n)⁻¹) * (1 - (1 - q ^ n)⁻¹) = 1 := by
    linear_combination (1 - q ^ n)⁻¹ * eB + (q ^ n)⁻¹ * eb
  unfold uq
  rw [zpow_neg]
  exact inv_eq_of_mul_eq_one_right key

/-- The polynomials `p_k` (`k ≤ 6`): `p_1 = u`, `p_{k+1} = (u² - u) p_k'`. -/
noncomputable def pk : ℕ → ℝ → ℝ
  | 1, u => u
  | 2, u => u ^ 2 - u
  | 3, u => 2 * u ^ 3 - 3 * u ^ 2 + u
  | 4, u => 6 * u ^ 4 - 12 * u ^ 3 + 7 * u ^ 2 - u
  | 5, u => 24 * u ^ 5 - 60 * u ^ 4 + 50 * u ^ 3 - 15 * u ^ 2 + u
  | 6, u => 120 * u ^ 6 - 360 * u ^ 5 + 390 * u ^ 4 - 180 * u ^ 3 + 31 * u ^ 2 - u
  | _, _ => 0

theorem pk_one (u : ℝ) : pk 1 u = u := rfl
theorem pk_two (u : ℝ) : pk 2 u = u ^ 2 - u := rfl
theorem pk_three (u : ℝ) : pk 3 u = 2 * u ^ 3 - 3 * u ^ 2 + u := rfl
theorem pk_four (u : ℝ) : pk 4 u = 6 * u ^ 4 - 12 * u ^ 3 + 7 * u ^ 2 - u := rfl
theorem pk_five (u : ℝ) : pk 5 u = 24 * u ^ 5 - 60 * u ^ 4 + 50 * u ^ 3 - 15 * u ^ 2 + u := rfl
theorem pk_six (u : ℝ) :
    pk 6 u = 120 * u ^ 6 - 360 * u ^ 5 + 390 * u ^ 4 - 180 * u ^ 3 + 31 * u ^ 2 - u := rfl

/-- The constant terms `c_k(0)`: `1/2` for `k = 1`, `-B_k/k` for `2 ≤ k ≤ 6`. -/
noncomputable def c0 : ℕ → ℝ
  | 1 => 1 / 2
  | 2 => -(1 / 12)
  | 4 => 1 / 120
  | 6 => -(1 / 252)
  | _ => 0

theorem c0_one : c0 1 = 1 / 2 := rfl
theorem c0_two : c0 2 = -(1 / 12) := rfl
theorem c0_three : c0 3 = 0 := rfl
theorem c0_four : c0 4 = 1 / 120 := rfl
theorem c0_five : c0 5 = 0 := rfl
theorem c0_six : c0 6 = -(1 / 252) := rfl

/-- The bilateral Fourier coefficients of the line letters: `c_k(m) = p_k(u(m))` for `m ≠ 0`, `c_k(0) = c0 k`. -/
noncomputable def cF (k : ℕ) (q : ℝ) (m : ℤ) : ℝ := if m = 0 then c0 k else pk k (uq q m)

theorem cF_eq_c0 {k : ℕ} {q : ℝ} {m : ℤ} (hm : m = 0) : cF k q m = c0 k := by
  unfold cF
  exact if_pos hm

theorem cF_of_ne {k : ℕ} {q : ℝ} {m : ℤ} (hm : m ≠ 0) : cF k q m = pk k (uq q m) := by
  unfold cF
  exact if_neg hm

theorem cF_zero (k : ℕ) (q : ℝ) : cF k q 0 = c0 k := cF_eq_c0 rfl

end Tower.C6
