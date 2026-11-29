import Mathlib
import Tower.C6.QNodes
import Tower.RV6.BPQexp
import Tower.RV6.BPLamPhi
import Tower.RV6.Dirichlet

/-!
# RungQQa, step Q7: `ℓ(s) = ζ(3)s³/12 + ζ(5)s⁵/80 + ζ(7)s⁷/448 + O(s⁹)`, and the nodes through `Γ`

Part 1's `BPQexp.lean` stops at `O(s⁷)`; here one more order:

* `|log((1+x)/(1-x)) - 2x - 2x³/3 - 2x⁵/5 - 2x⁷/7| ≤ 4|x|⁹` for `|x| ≤ 1/2` (Mathlib's
  `abs_log_sub_add_sum_range_le` at `±x`, eight terms), so termwise and summed over `k`
  (`tsum_phiK_expansion9`), and at `u = s/2`, with `zN 3 = ζ(3)`, `zN 7 = ζ(7)`:
  **`ellQ_expansion9`**: `|ℓ(s) - ζ(3)s³/12 - ζ(5)s⁵/80 - ζ(7)s⁷/448| ≤ s⁹/64` on `0 < s ≤ 1`.
* By part 1's `exp_w_sub_one`, `Λ(-u) + Λ(u-s) = -(s/(u(s-u)))(e^{w(u)} - 1)` (`lam_pair_eq`), so
  **`nodesL_eq_exp`**: `nodes(s) = -(4/s) w₁ (e^{W₁} - 1) - (16/(3s)) w₂ (e^{W₂} - 1) - (64/(7s)) w₃ (e^{W₃} - 1)`,
  `W_i = ℓ(u_i) + ℓ(s - u_i) - ℓ(s)`.
-/

namespace Tower.C6

open Real
open Tower.RV6 (zN summable_zN zN_nonneg zN_le_two zN_five phiK phiK_eq summable_phiK ellQ lamS exp_w_sub_one
  tsum_shift_one_div_pow zeta5)

/-! ## `ζ(3)` and `ζ(7)` as series -/

theorem zeta3_eq_tsum : zeta3 = ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 3 := by
  have h := zeta_nat_eq_tsum_of_gt_one (k := 3) (by norm_num)
  have h2 : (∑' n : ℕ, 1 / (n : ℂ) ^ 3) = ((∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 3 : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr (fun n => ?_)
    first
      | norm_num
      | simp
      | (push_cast; ring)
  have h3 : riemannZeta 3 = ((∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 3 : ℝ) : ℂ) := by
    have h' : riemannZeta ((3 : ℕ) : ℂ) = riemannZeta 3 := by norm_num
    rw [← h', h, h2]
  unfold zeta3
  rw [h3, Complex.ofReal_re]

theorem zeta7_eq_tsum : zeta7 = ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 7 := by
  have h := zeta_nat_eq_tsum_of_gt_one (k := 7) (by norm_num)
  have h2 : (∑' n : ℕ, 1 / (n : ℂ) ^ 7) = ((∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 7 : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr (fun n => ?_)
    first
      | norm_num
      | simp
      | (push_cast; ring)
  have h3 : riemannZeta 7 = ((∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 7 : ℝ) : ℂ) := by
    have h' : riemannZeta ((7 : ℕ) : ℂ) = riemannZeta 7 := by norm_num
    rw [← h', h, h2]
  unfold zeta7
  rw [h3, Complex.ofReal_re]

theorem zN_three : zN 3 = zeta3 := by
  rw [zN, zeta3_eq_tsum, ← tsum_shift_one_div_pow 3 (by norm_num)]
  exact tsum_congr fun k => by simp only [Nat.cast_add, Nat.cast_one]

theorem zN_seven : zN 7 = zeta7 := by
  rw [zN, zeta7_eq_tsum, ← tsum_shift_one_div_pow 7 (by norm_num)]
  exact tsum_congr fun k => by simp only [Nat.cast_add, Nat.cast_one]

/-! ## The logarithm of the ratio to `O(x⁹)` -/

theorem abs_log_ratio_sub_le9 {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log ((1 + x) / (1 - x)) - 2 * x - 2 * x ^ 3 / 3 - 2 * x ^ 5 / 5 - 2 * x ^ 7 / 7| ≤ 4 * |x| ^ 9 := by
  have hx1' : |x| < 1 := by linarith
  have h1 : |(∑ i ∈ Finset.range 8, x ^ (i + 1) / ((i : ℝ) + 1)) + Real.log (1 - x)|
      ≤ |x| ^ 9 / (1 - |x|) := Real.abs_log_sub_add_sum_range_le hx1' 8
  have h2 : |(∑ i ∈ Finset.range 8, (-x) ^ (i + 1) / ((i : ℝ) + 1)) + Real.log (1 - -x)|
      ≤ |-x| ^ 9 / (1 - |-x|) := Real.abs_log_sub_add_sum_range_le (by rwa [abs_neg]) 8
  have e1 : (∑ i ∈ Finset.range 8, x ^ (i + 1) / ((i : ℝ) + 1))
      = x + x ^ 2 / 2 + x ^ 3 / 3 + x ^ 4 / 4 + x ^ 5 / 5 + x ^ 6 / 6 + x ^ 7 / 7 + x ^ 8 / 8 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat]
    ring
  have e2 : (∑ i ∈ Finset.range 8, (-x) ^ (i + 1) / ((i : ℝ) + 1))
      = -x + x ^ 2 / 2 - x ^ 3 / 3 + x ^ 4 / 4 - x ^ 5 / 5 + x ^ 6 / 6 - x ^ 7 / 7 + x ^ 8 / 8 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat]
    ring
  rw [e1] at h1
  rw [e2, abs_neg, sub_neg_eq_add] at h2
  have hx1 : 0 < 1 - x := by
    have := le_abs_self x
    linarith
  have hx2 : 0 < 1 + x := by
    have := neg_abs_le x
    linarith
  have hb : |x| ^ 9 / (1 - |x|) ≤ 2 * |x| ^ 9 := by
    rw [div_le_iff₀ (show (0 : ℝ) < 1 - |x| by linarith)]
    have h9 : 0 ≤ |x| ^ 9 := by positivity
    have h := mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 ≤ 1 - |x| by linarith) h9
    nlinarith [h]
  rw [Real.log_div hx2.ne' hx1.ne']
  have e : Real.log (1 + x) - Real.log (1 - x) - 2 * x - 2 * x ^ 3 / 3 - 2 * x ^ 5 / 5 - 2 * x ^ 7 / 7
      = (-x + x ^ 2 / 2 - x ^ 3 / 3 + x ^ 4 / 4 - x ^ 5 / 5 + x ^ 6 / 6 - x ^ 7 / 7 + x ^ 8 / 8
          + Real.log (1 + x))
        - (x + x ^ 2 / 2 + x ^ 3 / 3 + x ^ 4 / 4 + x ^ 5 / 5 + x ^ 6 / 6 + x ^ 7 / 7 + x ^ 8 / 8
          + Real.log (1 - x)) := by
    ring
  rw [e]
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, hb]

theorem abs_phiK_sub_le9 {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) (k : ℕ) :
    |phiK u k - 2 / 3 * u ^ 3 * (1 / ((k : ℝ) + 1) ^ 3) - 2 / 5 * u ^ 5 * (1 / ((k : ℝ) + 1) ^ 5)
        - 2 / 7 * u ^ 7 * (1 / ((k : ℝ) + 1) ^ 7)|
      ≤ 4 * u ^ 9 * (1 / ((k : ℝ) + 1) ^ 9) := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by
    have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
    linarith
  have hk0 : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hx0 : 0 ≤ u / ((k : ℝ) + 1) := div_nonneg hu0 hk0.le
  have hxu : u / ((k : ℝ) + 1) ≤ u := div_le_self hu0 hk1
  have h := abs_log_ratio_sub_le9 (x := u / ((k : ℝ) + 1)) (by rw [abs_of_nonneg hx0]; linarith)
  rw [abs_of_nonneg hx0] at h
  have e : phiK u k - 2 / 3 * u ^ 3 * (1 / ((k : ℝ) + 1) ^ 3) - 2 / 5 * u ^ 5 * (1 / ((k : ℝ) + 1) ^ 5)
        - 2 / 7 * u ^ 7 * (1 / ((k : ℝ) + 1) ^ 7)
      = Real.log ((1 + u / ((k : ℝ) + 1)) / (1 - u / ((k : ℝ) + 1))) - 2 * (u / ((k : ℝ) + 1))
        - 2 * (u / ((k : ℝ) + 1)) ^ 3 / 3 - 2 * (u / ((k : ℝ) + 1)) ^ 5 / 5
        - 2 * (u / ((k : ℝ) + 1)) ^ 7 / 7 := by
    rw [phiK_eq]
    simp only [div_pow]
    ring
  have e9 : 4 * (u / ((k : ℝ) + 1)) ^ 9 = 4 * u ^ 9 * (1 / ((k : ℝ) + 1) ^ 9) := by
    rw [div_pow]
    ring
  rw [e, ← e9]
  exact h

/-- `|∑_k φ_k(u) - (2/3)u³ zN 3 - (2/5)u⁵ zN 5 - (2/7)u⁷ zN 7| ≤ 4 u⁹ zN 9` for `0 ≤ u ≤ 1/2`. -/
theorem tsum_phiK_expansion9 {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    |∑' k, phiK u k - 2 / 3 * u ^ 3 * zN 3 - 2 / 5 * u ^ 5 * zN 5 - 2 / 7 * u ^ 7 * zN 7|
      ≤ 4 * u ^ 9 * zN 9 := by
  have hS := summable_phiK hu0 (by linarith : u < 1)
  have hA := (summable_zN (by norm_num : 2 ≤ 3)).mul_left (2 / 3 * u ^ 3)
  have hB := (summable_zN (by norm_num : 2 ≤ 5)).mul_left (2 / 5 * u ^ 5)
  have hC := (summable_zN (by norm_num : 2 ≤ 7)).mul_left (2 / 7 * u ^ 7)
  have hD := (summable_zN (by norm_num : 2 ≤ 9)).mul_left (4 * u ^ 9)
  have hR := ((hS.sub hA).sub hB).sub hC
  have hsum : ∑' k, (phiK u k - 2 / 3 * u ^ 3 * (1 / ((k : ℝ) + 1) ^ 3)
        - 2 / 5 * u ^ 5 * (1 / ((k : ℝ) + 1) ^ 5) - 2 / 7 * u ^ 7 * (1 / ((k : ℝ) + 1) ^ 7))
      = ∑' k, phiK u k - 2 / 3 * u ^ 3 * zN 3 - 2 / 5 * u ^ 5 * zN 5 - 2 / 7 * u ^ 7 * zN 7 := by
    rw [((hS.sub hA).sub hB).tsum_sub hC, (hS.sub hA).tsum_sub hB, hS.tsum_sub hA, tsum_mul_left,
      tsum_mul_left, tsum_mul_left, zN, zN, zN]
  have hsumD : ∑' k : ℕ, 4 * u ^ 9 * (1 / ((k : ℝ) + 1) ^ 9) = 4 * u ^ 9 * zN 9 := by
    rw [tsum_mul_left, zN]
  have hle := fun k => abs_le.1 (abs_phiK_sub_le9 hu0 hu1 k)
  have h1 := Summable.tsum_le_tsum (fun k => (hle k).2) hR hD
  have h2 := Summable.tsum_le_tsum (fun k => (hle k).1) hD.neg hR
  rw [tsum_neg] at h2
  rw [hsum, hsumD] at h1 h2
  rw [abs_le]
  constructor <;> linarith

/-- **`|ℓ(s) - ζ(3)s³/12 - ζ(5)s⁵/80 - ζ(7)s⁷/448| ≤ s⁹/64`** for `0 < s ≤ 1`. -/
theorem ellQ_expansion9 {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    |ellQ s - zeta3 * s ^ 3 / 12 - zeta5 * s ^ 5 / 80 - zeta7 * s ^ 7 / 448| ≤ s ^ 9 / 64 := by
  have h := tsum_phiK_expansion9 (u := s / 2) (by positivity) (by linarith)
  have hz9 := zN_le_two (by norm_num : 2 ≤ 9)
  have e1 : zeta3 * s ^ 3 / 12 = 2 / 3 * (s / 2) ^ 3 * zN 3 := by
    rw [zN_three]
    ring
  have e2 : zeta5 * s ^ 5 / 80 = 2 / 5 * (s / 2) ^ 5 * zN 5 := by
    rw [zN_five]
    ring
  have e3 : zeta7 * s ^ 7 / 448 = 2 / 7 * (s / 2) ^ 7 * zN 7 := by
    rw [zN_seven]
    ring
  have e4 : 4 * (s / 2) ^ 9 * zN 9 ≤ s ^ 9 / 64 := by
    have hs9 : 0 ≤ s ^ 9 := by positivity
    have e : 4 * (s / 2) ^ 9 * zN 9 = s ^ 9 / 128 * zN 9 := by ring
    rw [e]
    nlinarith
  rw [e1, e2, e3, ellQ]
  exact h.trans e4

/-! ## The nodes through `Γ` -/

/-- `Λ(-u) + Λ(u - s) = -(s/(u(s-u))) (e^{w(u)} - 1)` for `0 < u < s ≤ 1`. -/
theorem lam_pair_eq {s u : ℝ} (hu0 : 0 < u) (hus : u < s) (hs1 : s ≤ 1) :
    lamS s (-u) + lamS s (u - s)
      = -(s / (u * (s - u))) * (Real.exp (ellQ u + ellQ (s - u) - ellQ s) - 1) := by
  have hs0 : 0 < s := by linarith
  have hsu : 0 < s - u := by linarith
  have hk : s / (u * (s - u)) * (u * (s - u) / s) = 1 := by
    rw [div_mul_div_comm, mul_comm s (u * (s - u)), div_self (mul_pos (mul_pos hu0 hsu) hs0).ne']
  rw [exp_w_sub_one hu0 hus hs1]
  calc lamS s (-u) + lamS s (u - s)
      = (s / (u * (s - u)) * (u * (s - u) / s)) * (lamS s (-u) + lamS s (u - s)) := by
        rw [hk, one_mul]
    _ = -(s / (u * (s - u))) * (-(u * (s - u) / s) * (lamS s (-u) + lamS s (u - s))) := by ring

/-- **The node sum through `Γ`**, `0 < s ≤ 1`. -/
theorem nodesL_eq_exp {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    nodesL s = -(4 / s) * wn1 s * (Real.exp (ellQ (s / 2) + ellQ (s - s / 2) - ellQ s) - 1)
      - 16 / (3 * s) * wn2 s * (Real.exp (ellQ (3 * s / 4) + ellQ (s - 3 * s / 4) - ellQ s) - 1)
      - 64 / (7 * s) * wn3 s * (Real.exp (ellQ (7 * s / 8) + ellQ (s - 7 * s / 8) - ellQ s) - 1) := by
  have hs : s ≠ 0 := hs0.ne'
  have p1 := lam_pair_eq (s := s) (u := s / 2) (by positivity) (by linarith) hs1
  have p2 := lam_pair_eq (s := s) (u := 3 * s / 4) (by positivity) (by linarith) hs1
  have p3 := lam_pair_eq (s := s) (u := 7 * s / 8) (by positivity) (by linarith) hs1
  have q1 : s / 2 - s = -(s / 2) := by ring
  have q2 : 3 * s / 4 - s = -(s / 4) := by ring
  have q3 : 7 * s / 8 - s = -(s / 8) := by ring
  have r1 : s / (s / 2 * (s - s / 2)) = 4 / s := by
    rw [show s - s / 2 = s / 2 by ring]
    field_simp
    all_goals ring
  have r2 : s / (3 * s / 4 * (s - 3 * s / 4)) = 16 / (3 * s) := by
    rw [show s - 3 * s / 4 = s / 4 by ring]
    field_simp
    all_goals ring
  have r3 : s / (7 * s / 8 * (s - 7 * s / 8)) = 64 / (7 * s) := by
    rw [show s - 7 * s / 8 = s / 8 by ring]
    field_simp
    all_goals ring
  rw [q1, r1] at p1
  rw [q2, r2] at p2
  rw [q3, r3] at p3
  unfold nodesL
  rw [p1, p2, p3]
  ring

end Tower.C6
