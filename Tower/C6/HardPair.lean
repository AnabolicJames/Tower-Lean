import Mathlib
import Tower.C6.SoftMellin

/-!
# Wave C6-L128: hard pairs with explicit uniform constants (design v4, U5a)

`intA` is additive and sends `a Xᵐ` to `a/(m-1) X^{m-1}` (**`intA_add`**, **`intA_CXpow`**).  For a letter-like `h`
(`IsPPc h (a Xᵏ) (b) K κ`, `k ≥ 2`), the regularised primitive is `IsPPc` with `A = a/(k-1) X^{k-1} + czero h`, `B = -b X`
and constants `(K + K/κ, κ)` (**`isPPc_rp_letter`**).  For two such `g`, `h` with the same constants `(K, κ)` and all
coefficients (and `czero h`) bounded by `Ca`, `G = rp(g · rp h)` is `IsPPc` with constants depending only on
`(K, κ, Ca, k_g + k_h)` (**`isPPc_G`**): the pure-power data of every hard pair in `f_L` come with uniform constants.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

theorem intA_add (A B : Polynomial ℝ) : intA (A + B) = intA A + intA B := by
  ext k
  rcases k with _ | k
  · rw [Polynomial.coeff_add, intA_coeff_zero, intA_coeff_zero, intA_coeff_zero, add_zero]
  · rw [Polynomial.coeff_add, intA_coeff_succ, intA_coeff_succ, intA_coeff_succ, Polynomial.coeff_add, add_div]

theorem intA_CXpow (a : ℝ) {m : ℕ} (hm : 2 ≤ m) :
    intA (Polynomial.C a * Polynomial.X ^ m) = Polynomial.C (a / ((m : ℝ) - 1)) * Polynomial.X ^ (m - 1) := by
  ext k
  rcases k with _ | k
  · rw [intA_coeff_zero, Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
  · rw [intA_coeff_succ, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
    by_cases hk : k + 1 + 1 = m
    · rw [if_pos hk, if_pos (by omega)]
      have hm' : (m : ℝ) = (k : ℝ) + 1 + 1 := by exact_mod_cast hk.symm
      rw [hm', show (k : ℝ) + 1 + 1 - 1 = (k : ℝ) + 1 by ring]
    · rw [if_neg hk, if_neg (by omega), zero_div]

theorem coeff_CX_pow_lt (a : ℝ) {m n : ℕ} (h : n < m) : (Polynomial.C a * Polynomial.X ^ m).coeff n = 0 := by
  rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]

/-! ### Regularised primitives of letters -/

theorem isPPc_rp_letter {h : ℝ → ℝ} {a b K κ : ℝ} {k : ℕ} (hk : 2 ≤ k)
    (hh : IsPPc h (Polynomial.C a * Polynomial.X ^ k) (Polynomial.C b) K κ) :
    IsPPc (rp h) (Polynomial.C (a / ((k : ℝ) - 1)) * Polynomial.X ^ (k - 1)
        + Polynomial.C (czero h (Polynomial.C a * Polynomial.X ^ k) (Polynomial.C b)))
      (Polynomial.C (-b) * Polynomial.X ^ 1) (K + K / κ) κ := by
  have h := hh.rp (coeff_CX_pow_lt a (by omega)) (coeff_CX_pow_lt a (by omega))
  rw [intA_CXpow a hk, neg_intB_C] at h
  exact h

/-! ### The pair `rp(g · rp h)` -/

/-- The constant of the product `g · rp h`. -/
noncomputable def KFp (K κ Ca : ℝ) (N : ℕ) : ℝ :=
  K * (K + K / κ) + (K + (K + K / κ)) * (2 * Ca) * ((2 / min κ κ) ^ N * N.factorial)

theorem KFp_nonneg {K κ Ca : ℝ} (hK : 0 ≤ K) (hκ : 0 < κ) (hCa : 0 ≤ Ca) (N : ℕ) : 0 ≤ KFp K κ Ca N := by
  unfold KFp
  have : 0 < min κ κ := lt_min hκ hκ
  positivity

theorem abs_eval_CX_inv_le (a : ℝ) {m N : ℕ} (hm : m ≤ N) {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    |(Polynomial.C a * Polynomial.X ^ m).eval y⁻¹| ≤ |a| * y⁻¹ ^ N := by
  have hu : 1 ≤ y⁻¹ := (one_le_inv₀ hy0).mpr hy1
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, abs_mul,
    abs_of_nonneg (pow_nonneg (le_of_lt (inv_pos.mpr hy0)) m)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu hm) (abs_nonneg a)

theorem abs_eval_CX_le (a : ℝ) {m N : ℕ} (hm : m ≤ N) {y : ℝ} (hy : 1 ≤ y) :
    |(Polynomial.C a * Polynomial.X ^ m).eval y| ≤ |a| * y ^ N := by
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, abs_mul,
    abs_of_nonneg (pow_nonneg (le_trans zero_le_one hy) m)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy hm) (abs_nonneg a)

theorem isPPc_G {g h : ℝ → ℝ} {ag bg ah bh K κ Ca : ℝ} {kg kh : ℕ} (hkg : 2 ≤ kg) (hkh : 2 ≤ kh)
    (hg : IsPPc g (Polynomial.C ag * Polynomial.X ^ kg) (Polynomial.C bg) K κ)
    (hh : IsPPc h (Polynomial.C ah * Polynomial.X ^ kh) (Polynomial.C bh) K κ) (hCa : 0 ≤ Ca)
    (hag : |ag| ≤ Ca) (hah : |ah| ≤ Ca) (hbg : |bg| ≤ Ca) (hbh : |bh| ≤ Ca)
    (hcz : |czero h (Polynomial.C ah * Polynomial.X ^ kh) (Polynomial.C bh)| ≤ Ca) :
    IsPPc (rp (fun z => g z * rp h z))
      (intA (Polynomial.C ag * Polynomial.X ^ kg * (Polynomial.C (ah / ((kh : ℝ) - 1)) * Polynomial.X ^ (kh - 1)
          + Polynomial.C (czero h (Polynomial.C ah * Polynomial.X ^ kh) (Polynomial.C bh))))
        + Polynomial.C (czero (fun z => g z * rp h z)
          (Polynomial.C ag * Polynomial.X ^ kg * (Polynomial.C (ah / ((kh : ℝ) - 1)) * Polynomial.X ^ (kh - 1)
            + Polynomial.C (czero h (Polynomial.C ah * Polynomial.X ^ kh) (Polynomial.C bh))))
          (Polynomial.C bg * (Polynomial.C (-bh) * Polynomial.X ^ 1))))
      (-intB (Polynomial.C bg * (Polynomial.C (-bh) * Polynomial.X ^ 1)))
      (KFp K κ Ca (kg + kh) + KFp K κ Ca (kg + kh) / (min κ κ / 2)) (min κ κ / 2) := by
  set cz := czero h (Polynomial.C ah * Polynomial.X ^ kh) (Polynomial.C bh) with hczdef
  have hr := isPPc_rp_letter hkh hh
  rw [← hczdef] at hr
  have hkh1 : (1 : ℝ) ≤ (kh : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (kh : ℝ) := by exact_mod_cast hkh
    linarith
  have hdiv : |ah / ((kh : ℝ) - 1)| ≤ Ca := by
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < (kh : ℝ) - 1)]
    exact (div_le_self (abs_nonneg ah) hkh1).trans hah
  have hC2 : 0 ≤ 2 * Ca := by linarith
  have hA : ∀ y, 0 < y → y ≤ 1 → |(Polynomial.C ag * Polynomial.X ^ kg).eval y⁻¹| ≤ 2 * Ca * y⁻¹ ^ (kg + kh) := by
    intro y hy0 hy1
    have hU : 0 ≤ y⁻¹ ^ (kg + kh) := pow_nonneg (inv_pos.mpr hy0).le _
    refine (abs_eval_CX_inv_le ag (N := kg + kh) (m := kg) (by omega) hy0 hy1).trans ?_
    nlinarith
  have hA' : ∀ y, 0 < y → y ≤ 1 → |(Polynomial.C (ah / ((kh : ℝ) - 1)) * Polynomial.X ^ (kh - 1)
      + Polynomial.C cz).eval y⁻¹| ≤ 2 * Ca * y⁻¹ ^ (kg + kh) := by
    intro y hy0 hy1
    have hu : 1 ≤ y⁻¹ := (one_le_inv₀ hy0).mpr hy1
    have hU : 1 ≤ y⁻¹ ^ (kg + kh) := one_le_pow₀ hu
    have h1 := abs_eval_CX_inv_le (ah / ((kh : ℝ) - 1)) (N := kg + kh) (m := kh - 1) (by omega) hy0 hy1
    rw [Polynomial.eval_add, Polynomial.eval_C]
    have h2 := abs_add_le ((Polynomial.C (ah / ((kh : ℝ) - 1)) * Polynomial.X ^ (kh - 1)).eval y⁻¹) cz
    have h3 : |ah / ((kh : ℝ) - 1)| * y⁻¹ ^ (kg + kh) ≤ Ca * y⁻¹ ^ (kg + kh) :=
      mul_le_mul_of_nonneg_right hdiv (by linarith)
    nlinarith
  have hB : ∀ y, 1 ≤ y → |(Polynomial.C bg).eval y| ≤ 2 * Ca * y ^ (kg + kh) := by
    intro y hy
    have hY : 1 ≤ y ^ (kg + kh) := one_le_pow₀ hy
    rw [Polynomial.eval_C]
    nlinarith
  have hB' : ∀ y, 1 ≤ y → |(Polynomial.C (-bh) * Polynomial.X ^ 1).eval y| ≤ 2 * Ca * y ^ (kg + kh) := by
    intro y hy
    have h1 := abs_eval_CX_le (-bh) (N := kg + kh) (m := 1) (by omega) hy
    have hY : 0 ≤ y ^ (kg + kh) := pow_nonneg (by linarith) _
    rw [abs_neg] at h1
    nlinarith
  have hF := hg.mul hr hC2 hA hA' hB hB'
  have eA : Polynomial.C ag * Polynomial.X ^ kg * (Polynomial.C (ah / ((kh : ℝ) - 1)) * Polynomial.X ^ (kh - 1)
      + Polynomial.C cz)
      = Polynomial.C (ag * (ah / ((kh : ℝ) - 1))) * Polynomial.X ^ (kg + (kh - 1))
        + Polynomial.C (ag * cz) * Polynomial.X ^ kg := by
    rw [Polynomial.C_mul, Polynomial.C_mul, pow_add]
    ring
  have hA0 : (Polynomial.C ag * Polynomial.X ^ kg * (Polynomial.C (ah / ((kh : ℝ) - 1)) * Polynomial.X ^ (kh - 1)
      + Polynomial.C cz)).coeff 0 = 0 := by
    rw [eA, Polynomial.coeff_add, coeff_CX_pow_lt _ (by omega), coeff_CX_pow_lt _ (by omega), add_zero]
  have hA1 : (Polynomial.C ag * Polynomial.X ^ kg * (Polynomial.C (ah / ((kh : ℝ) - 1)) * Polynomial.X ^ (kh - 1)
      + Polynomial.C cz)).coeff 1 = 0 := by
    rw [eA, Polynomial.coeff_add, coeff_CX_pow_lt _ (by omega), coeff_CX_pow_lt _ (by omega), add_zero]
  have hG := hF.rp hA0 hA1
  unfold KFp
  exact hG

end Tower.C6
