import Mathlib
import Tower.C6.AnchorKap
import Tower.C6.WordClosed
import Tower.C6.GeomPow

/-!
# The anchor, Ψ-side step 5: the `M` partners of `Ψ^S` as polynomials

Written by `tools/gen_anchorbern.py`.  Every `M` of `Ψ^S` is `MK K y n` with `(K, n)` among `(1,4), (2,4), (3,4), (1,6), …, (5,6)`, and its
Clausen index `n + 2 - K` has Bernoulli parity, so on `[0, 1]` it is `ζ(n+1)/π^{K-1}` times a rational polynomial (**`MK_poly_K_n`**), from the
explicit Bernoulli polynomials **`bernoulliFun_k_poly`** (`k = 3..7`) and the Fourier series `fC_four`, `fC_six`, `fS_seven`.
-/

namespace Tower.C6

open Real

theorem bernoulli_two_q : bernoulli 2 = 1 / 6 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_two]

theorem bernoulli_three_q : bernoulli 3 = 0 := by
  exact bernoulli_eq_zero_of_odd (by decide) (by norm_num)

theorem bernoulli_four_q : bernoulli 4 = -1 / 30 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_four]

theorem bernoulli_five_q : bernoulli 5 = 0 := by
  exact bernoulli_eq_zero_of_odd (by decide) (by norm_num)

theorem bernoulli_six_q : bernoulli 6 = 1 / 42 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_six]

theorem bernoulli_seven_q : bernoulli 7 = 0 := by
  exact bernoulli_eq_zero_of_odd (by decide) (by norm_num)

theorem bernoulliFun_three_poly (x : ℝ) : bernoulliFun 3 x = (1 : ℝ) * x ^ 3 + ((-3 : ℝ) / 2) * x ^ 2 + ((1 : ℝ) / 2) * x := by
  have c0 : Nat.choose 3 0 = 1 := by decide
  have c1 : Nat.choose 3 1 = 3 := by decide
  have c2 : Nat.choose 3 2 = 3 := by decide
  have c3 : Nat.choose 3 3 = 1 := by decide
  first
    | (norm_num [bernoulliFun, Polynomial.bernoulli_def, Finset.sum_range_succ, Finset.sum_range_zero, bernoulli_zero, bernoulli_one, bernoulli_two_q, bernoulli_three_q, c0, c1, c2, c3]; ring1)
    | (norm_num [bernoulliFun, Polynomial.bernoulli_def, Finset.sum_range_succ, Finset.sum_range_zero, bernoulli_zero, bernoulli_one, bernoulli_two_q, bernoulli_three_q, c0, c1, c2, c3]; done)
    | (simp [bernoulliFun, Polynomial.bernoulli_def, Finset.sum_range_succ, Finset.sum_range_zero, bernoulli_zero, bernoulli_one, bernoulli_two_q, bernoulli_three_q, c0, c1, c2, c3]; push_cast; ring1)

theorem bernoulliFun_four_poly (x : ℝ) : bernoulliFun 4 x = (1 : ℝ) * x ^ 4 + (-2 : ℝ) * x ^ 3 + (1 : ℝ) * x ^ 2 + ((-1 : ℝ) / 30) := by
  have c0 : Nat.choose 4 0 = 1 := by decide
  have c1 : Nat.choose 4 1 = 4 := by decide
  have c2 : Nat.choose 4 2 = 6 := by decide
  have c3 : Nat.choose 4 3 = 4 := by decide
  have c4 : Nat.choose 4 4 = 1 := by decide
  first
    | (norm_num [bernoulliFun, Polynomial.bernoulli_def, Finset.sum_range_succ, Finset.sum_range_zero, bernoulli_zero, bernoulli_one, bernoulli_two_q, bernoulli_three_q, bernoulli_four_q, c0, c1, c2, c3, c4]; ring1)
    | (norm_num [bernoulliFun, Polynomial.bernoulli_def, Finset.sum_range_succ, Finset.sum_range_zero, bernoulli_zero, bernoulli_one, bernoulli_two_q, bernoulli_three_q, bernoulli_four_q, c0, c1, c2, c3, c4]; done)
    | (simp [bernoulliFun, Polynomial.bernoulli_def, Finset.sum_range_succ, Finset.sum_range_zero, bernoulli_zero, bernoulli_one, bernoulli_two_q, bernoulli_three_q, bernoulli_four_q, c0, c1, c2, c3, c4]; push_cast; ring1)

theorem bernoulliFun_five_poly (x : ℝ) : bernoulliFun 5 x = (1 : ℝ) * x ^ 5 + ((-5 : ℝ) / 2) * x ^ 4 + ((5 : ℝ) / 3) * x ^ 3 + ((-1 : ℝ) / 6) * x := by
  have c0 : Nat.choose 5 0 = 1 := by decide
  have c1 : Nat.choose 5 1 = 5 := by decide
  have c2 : Nat.choose 5 2 = 10 := by decide
  have c3 : Nat.choose 5 3 = 10 := by decide
  have c4 : Nat.choose 5 4 = 5 := by decide
  have c5 : Nat.choose 5 5 = 1 := by decide
  first
    | (norm_num [bernoulliFun, Polynomial.bernoulli_def, Finset.sum_range_succ, Finset.sum_range_zero, bernoulli_zero, bernoulli_one, bernoulli_two_q, bernoulli_three_q, bernoulli_four_q, bernoulli_five_q, c0, c1, c2, c3, c4, c5]; ring1)
    | (norm_num [bernoulliFun, Polynomial.bernoulli_def, Finset.sum_range_succ, Finset.sum_range_zero, bernoulli_zero, bernoulli_one, bernoulli_two_q, bernoulli_three_q, bernoulli_four_q, bernoulli_five_q, c0, c1, c2, c3, c4, c5]; done)
    | (simp [bernoulliFun, Polynomial.bernoulli_def, Finset.sum_range_succ, Finset.sum_range_zero, bernoulli_zero, bernoulli_one, bernoulli_two_q, bernoulli_three_q, bernoulli_four_q, bernoulli_five_q, c0, c1, c2, c3, c4, c5]; push_cast; ring1)

theorem bernoulliFun_six_poly (x : ℝ) : bernoulliFun 6 x = (1 : ℝ) * x ^ 6 + (-3 : ℝ) * x ^ 5 + ((5 : ℝ) / 2) * x ^ 4 + ((-1 : ℝ) / 2) * x ^ 2 + ((1 : ℝ) / 42) := by
  have c0 : Nat.choose 6 0 = 1 := by decide
  have c1 : Nat.choose 6 1 = 6 := by decide
  have c2 : Nat.choose 6 2 = 15 := by decide
  have c3 : Nat.choose 6 3 = 20 := by decide
  have c4 : Nat.choose 6 4 = 15 := by decide
  have c5 : Nat.choose 6 5 = 6 := by decide
  have c6 : Nat.choose 6 6 = 1 := by decide
  first
    | (norm_num [bernoulliFun, Polynomial.bernoulli_def, Finset.sum_range_succ, Finset.sum_range_zero, bernoulli_zero, bernoulli_one, bernoulli_two_q, bernoulli_three_q, bernoulli_four_q, bernoulli_five_q, bernoulli_six_q, c0, c1, c2, c3, c4, c5, c6]; ring1)
    | (norm_num [bernoulliFun, Polynomial.bernoulli_def, Finset.sum_range_succ, Finset.sum_range_zero, bernoulli_zero, bernoulli_one, bernoulli_two_q, bernoulli_three_q, bernoulli_four_q, bernoulli_five_q, bernoulli_six_q, c0, c1, c2, c3, c4, c5, c6]; done)
    | (simp [bernoulliFun, Polynomial.bernoulli_def, Finset.sum_range_succ, Finset.sum_range_zero, bernoulli_zero, bernoulli_one, bernoulli_two_q, bernoulli_three_q, bernoulli_four_q, bernoulli_five_q, bernoulli_six_q, c0, c1, c2, c3, c4, c5, c6]; push_cast; ring1)

theorem bernoulliFun_seven_poly (x : ℝ) : bernoulliFun 7 x = (1 : ℝ) * x ^ 7 + ((-7 : ℝ) / 2) * x ^ 6 + ((7 : ℝ) / 2) * x ^ 5 + ((-7 : ℝ) / 6) * x ^ 3 + ((1 : ℝ) / 6) * x := by
  have c0 : Nat.choose 7 0 = 1 := by decide
  have c1 : Nat.choose 7 1 = 7 := by decide
  have c2 : Nat.choose 7 2 = 21 := by decide
  have c3 : Nat.choose 7 3 = 35 := by decide
  have c4 : Nat.choose 7 4 = 35 := by decide
  have c5 : Nat.choose 7 5 = 21 := by decide
  have c6 : Nat.choose 7 6 = 7 := by decide
  have c7 : Nat.choose 7 7 = 1 := by decide
  first
    | (norm_num [bernoulliFun, Polynomial.bernoulli_def, Finset.sum_range_succ, Finset.sum_range_zero, bernoulli_zero, bernoulli_one, bernoulli_two_q, bernoulli_three_q, bernoulli_four_q, bernoulli_five_q, bernoulli_six_q, bernoulli_seven_q, c0, c1, c2, c3, c4, c5, c6, c7]; ring1)
    | (norm_num [bernoulliFun, Polynomial.bernoulli_def, Finset.sum_range_succ, Finset.sum_range_zero, bernoulli_zero, bernoulli_one, bernoulli_two_q, bernoulli_three_q, bernoulli_four_q, bernoulli_five_q, bernoulli_six_q, bernoulli_seven_q, c0, c1, c2, c3, c4, c5, c6, c7]; done)
    | (simp [bernoulliFun, Polynomial.bernoulli_def, Finset.sum_range_succ, Finset.sum_range_zero, bernoulli_zero, bernoulli_one, bernoulli_two_q, bernoulli_three_q, bernoulli_four_q, bernoulli_five_q, bernoulli_six_q, bernoulli_seven_q, c0, c1, c2, c3, c4, c5, c6, c7]; push_cast; ring1)

theorem fC_four {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : fC 4 x = -((2 * π) ^ 4 / 48 * bernoulliFun 4 x) := by
  have h : HasSum (fun m : ℕ => Real.cos (2 * π * ((m : ℝ) + 1) * x) / ((m : ℝ) + 1) ^ 4)
      ((-1) ^ (2 + 1) * (2 * π) ^ 4 / 2 / ((Nat.factorial 4 : ℕ) : ℝ) * bernoulliFun 4 x) :=
    hasSum_fC_even (i := 2) (by norm_num) hx0 hx1
  have hf : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  unfold fC
  rw [h.tsum_eq, hf]
  ring

theorem fC_six {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : fC 6 x = (2 * π) ^ 6 / 1440 * bernoulliFun 6 x := by
  have h : HasSum (fun m : ℕ => Real.cos (2 * π * ((m : ℝ) + 1) * x) / ((m : ℝ) + 1) ^ 6)
      ((-1) ^ (3 + 1) * (2 * π) ^ 6 / 2 / ((Nat.factorial 6 : ℕ) : ℝ) * bernoulliFun 6 x) :=
    hasSum_fC_even (i := 3) (by norm_num) hx0 hx1
  have hf : ((Nat.factorial 6 : ℕ) : ℝ) = 720 := by norm_num [Nat.factorial]
  unfold fC
  rw [h.tsum_eq, hf]
  ring

theorem fS_seven {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : fS 7 x = (2 * π) ^ 7 / 10080 * bernoulliFun 7 x := by
  have h : HasSum (fun m : ℕ => Real.sin (2 * π * ((m : ℝ) + 1) * x) / ((m : ℝ) + 1) ^ 7)
      ((-1) ^ (3 + 1) * (2 * π) ^ 7 / 2 / ((Nat.factorial 7 : ℕ) : ℝ) * bernoulliFun 7 x) :=
    hasSum_fS_odd (i := 3) (by norm_num) hx0 hx1
  have hf : ((Nat.factorial 7 : ℕ) : ℝ) = 5040 := by norm_num [Nat.factorial]
  unfold fS
  rw [h.tsum_eq, hf]
  ring

theorem MK_poly_1_4 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    MK 1 x 4 = zr 5 * (((-1 : ℝ) / 10) * x ^ 5 + ((1 : ℝ) / 4) * x ^ 4 + ((-1 : ℝ) / 6) * x ^ 3 + ((1 : ℝ) / 60) * x) := by
  rw [MK_odd (K := 1) (n := 4) (by decide) (by norm_num) (by norm_num) x]
  rw [show (4 + 2 - 1 : ℕ) = 5 from rfl, show (4 + 1 : ℕ) = 5 from rfl, fS_five hx0 hx1,
    bernoulliFun_five_poly]
  have hf : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hf]
  have hp : π ≠ 0 := Real.pi_ne_zero
  first
    | (field_simp; ring1)
    | (field_simp; done)
    | ring1

theorem MK_poly_2_4 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    MK 2 x 4 = zr 5 * (((-1 : ℝ) / 4) * x ^ 4 + ((1 : ℝ) / 2) * x ^ 3 + ((-1 : ℝ) / 4) * x ^ 2 + ((1 : ℝ) / 120)) / π ^ 1 := by
  rw [MK_even (K := 2) (n := 4) (by decide) (by norm_num) (by norm_num) x]
  rw [show (4 + 2 - 2 : ℕ) = 4 from rfl, show (4 + 1 : ℕ) = 5 from rfl, fC_four hx0 hx1,
    bernoulliFun_four_poly]
  have hf : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hf]
  have hp : π ≠ 0 := Real.pi_ne_zero
  first
    | (field_simp; ring1)
    | (field_simp; done)
    | ring1

theorem MK_poly_3_4 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    MK 3 x 4 = zr 5 * (((1 : ℝ) / 2) * x ^ 3 + ((-3 : ℝ) / 4) * x ^ 2 + ((1 : ℝ) / 4) * x) / π ^ 2 := by
  rw [MK_odd (K := 3) (n := 4) (by decide) (by norm_num) (by norm_num) x]
  rw [show (4 + 2 - 3 : ℕ) = 3 from rfl, show (4 + 1 : ℕ) = 5 from rfl, fS_three hx0 hx1,
    bernoulliFun_three_poly]
  have hf : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hf]
  have hp : π ≠ 0 := Real.pi_ne_zero
  first
    | (field_simp; ring1)
    | (field_simp; done)
    | ring1

theorem MK_poly_1_6 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    MK 1 x 6 = zr 7 * (((1 : ℝ) / 14) * x ^ 7 + ((-1 : ℝ) / 4) * x ^ 6 + ((1 : ℝ) / 4) * x ^ 5 + ((-1 : ℝ) / 12) * x ^ 3 + ((1 : ℝ) / 84) * x) := by
  rw [MK_odd (K := 1) (n := 6) (by decide) (by norm_num) (by norm_num) x]
  rw [show (6 + 2 - 1 : ℕ) = 7 from rfl, show (6 + 1 : ℕ) = 7 from rfl, fS_seven hx0 hx1,
    bernoulliFun_seven_poly]
  have hf : ((Nat.factorial 6 : ℕ) : ℝ) = 720 := by norm_num [Nat.factorial]
  rw [hf]
  have hp : π ≠ 0 := Real.pi_ne_zero
  first
    | (field_simp; ring1)
    | (field_simp; done)
    | ring1

theorem MK_poly_2_6 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    MK 2 x 6 = zr 7 * (((1 : ℝ) / 4) * x ^ 6 + ((-3 : ℝ) / 4) * x ^ 5 + ((5 : ℝ) / 8) * x ^ 4 + ((-1 : ℝ) / 8) * x ^ 2 + ((1 : ℝ) / 168)) / π ^ 1 := by
  rw [MK_even (K := 2) (n := 6) (by decide) (by norm_num) (by norm_num) x]
  rw [show (6 + 2 - 2 : ℕ) = 6 from rfl, show (6 + 1 : ℕ) = 7 from rfl, fC_six hx0 hx1,
    bernoulliFun_six_poly]
  have hf : ((Nat.factorial 6 : ℕ) : ℝ) = 720 := by norm_num [Nat.factorial]
  rw [hf]
  have hp : π ≠ 0 := Real.pi_ne_zero
  first
    | (field_simp; ring1)
    | (field_simp; done)
    | ring1

theorem MK_poly_3_6 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    MK 3 x 6 = zr 7 * (((-3 : ℝ) / 4) * x ^ 5 + ((15 : ℝ) / 8) * x ^ 4 + ((-5 : ℝ) / 4) * x ^ 3 + ((1 : ℝ) / 8) * x) / π ^ 2 := by
  rw [MK_odd (K := 3) (n := 6) (by decide) (by norm_num) (by norm_num) x]
  rw [show (6 + 2 - 3 : ℕ) = 5 from rfl, show (6 + 1 : ℕ) = 7 from rfl, fS_five hx0 hx1,
    bernoulliFun_five_poly]
  have hf : ((Nat.factorial 6 : ℕ) : ℝ) = 720 := by norm_num [Nat.factorial]
  rw [hf]
  have hp : π ≠ 0 := Real.pi_ne_zero
  first
    | (field_simp; ring1)
    | (field_simp; done)
    | ring1

theorem MK_poly_4_6 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    MK 4 x 6 = zr 7 * (((-15 : ℝ) / 8) * x ^ 4 + ((15 : ℝ) / 4) * x ^ 3 + ((-15 : ℝ) / 8) * x ^ 2 + ((1 : ℝ) / 16)) / π ^ 3 := by
  rw [MK_even (K := 4) (n := 6) (by decide) (by norm_num) (by norm_num) x]
  rw [show (6 + 2 - 4 : ℕ) = 4 from rfl, show (6 + 1 : ℕ) = 7 from rfl, fC_four hx0 hx1,
    bernoulliFun_four_poly]
  have hf : ((Nat.factorial 6 : ℕ) : ℝ) = 720 := by norm_num [Nat.factorial]
  rw [hf]
  have hp : π ≠ 0 := Real.pi_ne_zero
  first
    | (field_simp; ring1)
    | (field_simp; done)
    | ring1

theorem MK_poly_5_6 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    MK 5 x 6 = zr 7 * (((15 : ℝ) / 4) * x ^ 3 + ((-45 : ℝ) / 8) * x ^ 2 + ((15 : ℝ) / 8) * x) / π ^ 4 := by
  rw [MK_odd (K := 5) (n := 6) (by decide) (by norm_num) (by norm_num) x]
  rw [show (6 + 2 - 5 : ℕ) = 3 from rfl, show (6 + 1 : ℕ) = 7 from rfl, fS_three hx0 hx1,
    bernoulliFun_three_poly]
  have hf : ((Nat.factorial 6 : ℕ) : ℝ) = 720 := by norm_num [Nat.factorial]
  rw [hf]
  have hp : π ≠ 0 := Real.pi_ne_zero
  first
    | (field_simp; ring1)
    | (field_simp; done)
    | ring1

end Tower.C6
