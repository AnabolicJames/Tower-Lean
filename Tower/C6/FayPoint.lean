import Mathlib
import Tower.C6.FayCoef

/-!
# The Gram rung, step 9 (part 1): the pointwise form of Fay's identity

Written by `tools/gen_fay_point.py`.  For the pairs `(i, j)` used by the Gram rung (`w = i + j + 2 ∈ {4, 5, 6}`) the
coefficient identity of Fay's identity, for all integers `m`, `n`:

`c_{i+1}(m) c_{j+1}(m+n) = g₀ [n = 0] c_w(m) + g₁ [m = 0] c_w(n) + g₂ [m + n = 0] c_w(m)
   + Σ_a (-1)^{i-a} C(i,a) c_{a+1}(m) c_{w-1-a}(n) + Σ_b (-1)^{j-b} C(j,b) c_{b+1}(m+n) c_{w-1-b}(-n)`,

with `c_k = cF k q`.  Off the lines `n = 0`, `m = 0`, `m + n = 0` it is a polynomial identity in `u(m)`, `u(m+n)`, `u(n)`
modulo `uq_mul` (the cofactor is written out), with `uq_neg`; on the lines and at the origin it is a polynomial identity
in one variable with the constants `c0`.
-/

namespace Tower.C6

open Real

/-- The pointwise form of `FAY_{0,2}` (weight 4). -/
theorem fayPt_0_2 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (m n : ℤ) :
    cF 1 q m * cF 3 q (m + n)
      = (1 / 3) * (if n = 0 then cF 4 q m else 0) + 1 * (if m = 0 then cF 4 q n else 0)
        + (1 / 3) * (if m + n = 0 then cF 4 q m else 0)
        + (1 * (cF 1 q m * cF 3 q n))
        + (1 * (cF 1 q (m + n) * cF 3 q (-n)) + (-2) * (cF 2 q (m + n) * cF 2 q (-n)) + 1 * (cF 3 q (m + n) * cF 1 q (-n))) := by
  by_cases hm : m = 0
  · by_cases hn : n = 0
    · have hmn : m + n = 0 := by omega
      have hn' : -n = 0 := by omega
      simp only [if_pos hn, if_pos hm, if_pos hmn, cF_eq_c0 hm, cF_eq_c0 hn, cF_eq_c0 hmn, cF_eq_c0 hn',
        c0_one, c0_two, c0_three, c0_four, c0_five, c0_six]
      norm_num
    · have hmn : m + n ≠ 0 := by omega
      have hn' : -n ≠ 0 := by omega
      have e : uq q (m + n) = uq q n := by rw [hm, zero_add]
      simp only [if_neg hn, if_pos hm, if_neg hmn, cF_eq_c0 hm, cF_of_ne hn, cF_of_ne hmn, cF_of_ne hn', e,
        uq_neg hq0 hq1 hn, pk_one, pk_two, pk_three, pk_four, pk_five, pk_six,
        c0_one, c0_two, c0_three, c0_four, c0_five, c0_six]
      ring
  · by_cases hn : n = 0
    · have hmn : m + n ≠ 0 := by omega
      have hn' : -n = 0 := by omega
      have e : uq q (m + n) = uq q m := by rw [hn, add_zero]
      simp only [if_pos hn, if_neg hm, if_neg hmn, cF_eq_c0 hn, cF_eq_c0 hn', cF_of_ne hm, cF_of_ne hmn, e,
        pk_one, pk_two, pk_three, pk_four, pk_five, pk_six,
        c0_one, c0_two, c0_three, c0_four, c0_five, c0_six]
      ring
    · by_cases hmn : m + n = 0
      · have hn' : -n ≠ 0 := by omega
        have e1 : -n = m := by omega
        have e2 : uq q (-n) = uq q m := by rw [e1]
        have e3 : uq q n = 1 - uq q m := by
          have h : n = -m := by omega
          rw [h]
          exact uq_neg hq0 hq1 hm
        simp only [if_neg hn, if_neg hm, if_pos hmn, cF_eq_c0 hmn, cF_of_ne hm, cF_of_ne hn, cF_of_ne hn', e2, e3,
          pk_one, pk_two, pk_three, pk_four, pk_five, pk_six,
          c0_one, c0_two, c0_three, c0_four, c0_five, c0_six]
        ring
      · have hn' : -n ≠ 0 := by omega
        have hrel := uq_mul hq0 hq1 hm hn hmn
        simp only [if_neg hn, if_neg hm, if_neg hmn, cF_of_ne hm, cF_of_ne hn, cF_of_ne hmn, cF_of_ne hn',
          uq_neg hq0 hq1 hn, pk_one, pk_two, pk_three, pk_four, pk_five, pk_six]
        linear_combination (-2 * uq q (m + n) ^ 2 - 2 * uq q (m + n) * uq q n + 3 * uq q (m + n) - 2 * uq q n ^ 2 + 3 * uq q n - 1) * hrel

/-- The pointwise form of `FAY_{1,1}` (weight 4). -/
theorem fayPt_1_1 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (m n : ℤ) :
    cF 2 q m * cF 2 q (m + n)
      = (1 / 6) * (if n = 0 then cF 4 q m else 0) + (-(1 / 2)) * (if m = 0 then cF 4 q n else 0)
        + (-(1 / 2)) * (if m + n = 0 then cF 4 q m else 0)
        + ((-1) * (cF 1 q m * cF 3 q n) + 1 * (cF 2 q m * cF 2 q n))
        + ((-1) * (cF 1 q (m + n) * cF 3 q (-n)) + 1 * (cF 2 q (m + n) * cF 2 q (-n))) := by
  by_cases hm : m = 0
  · by_cases hn : n = 0
    · have hmn : m + n = 0 := by omega
      have hn' : -n = 0 := by omega
      simp only [if_pos hn, if_pos hm, if_pos hmn, cF_eq_c0 hm, cF_eq_c0 hn, cF_eq_c0 hmn, cF_eq_c0 hn',
        c0_one, c0_two, c0_three, c0_four, c0_five, c0_six]
      norm_num
    · have hmn : m + n ≠ 0 := by omega
      have hn' : -n ≠ 0 := by omega
      have e : uq q (m + n) = uq q n := by rw [hm, zero_add]
      simp only [if_neg hn, if_pos hm, if_neg hmn, cF_eq_c0 hm, cF_of_ne hn, cF_of_ne hmn, cF_of_ne hn', e,
        uq_neg hq0 hq1 hn, pk_one, pk_two, pk_three, pk_four, pk_five, pk_six,
        c0_one, c0_two, c0_three, c0_four, c0_five, c0_six]
      ring
  · by_cases hn : n = 0
    · have hmn : m + n ≠ 0 := by omega
      have hn' : -n = 0 := by omega
      have e : uq q (m + n) = uq q m := by rw [hn, add_zero]
      simp only [if_pos hn, if_neg hm, if_neg hmn, cF_eq_c0 hn, cF_eq_c0 hn', cF_of_ne hm, cF_of_ne hmn, e,
        pk_one, pk_two, pk_three, pk_four, pk_five, pk_six,
        c0_one, c0_two, c0_three, c0_four, c0_five, c0_six]
      ring
    · by_cases hmn : m + n = 0
      · have hn' : -n ≠ 0 := by omega
        have e1 : -n = m := by omega
        have e2 : uq q (-n) = uq q m := by rw [e1]
        have e3 : uq q n = 1 - uq q m := by
          have h : n = -m := by omega
          rw [h]
          exact uq_neg hq0 hq1 hm
        simp only [if_neg hn, if_neg hm, if_pos hmn, cF_eq_c0 hmn, cF_of_ne hm, cF_of_ne hn, cF_of_ne hn', e2, e3,
          pk_one, pk_two, pk_three, pk_four, pk_five, pk_six,
          c0_one, c0_two, c0_three, c0_four, c0_five, c0_six]
        ring
      · have hn' : -n ≠ 0 := by omega
        have hrel := uq_mul hq0 hq1 hm hn hmn
        simp only [if_neg hn, if_neg hm, if_neg hmn, cF_of_ne hm, cF_of_ne hn, cF_of_ne hmn, cF_of_ne hn',
          uq_neg hq0 hq1 hn, pk_one, pk_two, pk_three, pk_four, pk_five, pk_six]
        linear_combination (-1 * uq q m * uq q (m + n) - 1 * uq q m * uq q n + 1 * uq q m + 1 * uq q (m + n) * uq q n + 2 * uq q n ^ 2 - 2 * uq q n) * hrel

/-- The pointwise form of `FAY_{0,3}` (weight 5). -/
theorem fayPt_0_3 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (m n : ℤ) :
    cF 1 q m * cF 4 q (m + n)
      = (1 / 4) * (if n = 0 then cF 5 q m else 0) + 1 * (if m = 0 then cF 5 q n else 0)
        + (-(1 / 4)) * (if m + n = 0 then cF 5 q m else 0)
        + (1 * (cF 1 q m * cF 4 q n))
        + ((-1) * (cF 1 q (m + n) * cF 4 q (-n)) + 3 * (cF 2 q (m + n) * cF 3 q (-n)) + (-3) * (cF 3 q (m + n) * cF 2 q (-n)) + 1 * (cF 4 q (m + n) * cF 1 q (-n))) := by
  by_cases hm : m = 0
  · by_cases hn : n = 0
    · have hmn : m + n = 0 := by omega
      have hn' : -n = 0 := by omega
      simp only [if_pos hn, if_pos hm, if_pos hmn, cF_eq_c0 hm, cF_eq_c0 hn, cF_eq_c0 hmn, cF_eq_c0 hn',
        c0_one, c0_two, c0_three, c0_four, c0_five, c0_six]
      norm_num
    · have hmn : m + n ≠ 0 := by omega
      have hn' : -n ≠ 0 := by omega
      have e : uq q (m + n) = uq q n := by rw [hm, zero_add]
      simp only [if_neg hn, if_pos hm, if_neg hmn, cF_eq_c0 hm, cF_of_ne hn, cF_of_ne hmn, cF_of_ne hn', e,
        uq_neg hq0 hq1 hn, pk_one, pk_two, pk_three, pk_four, pk_five, pk_six,
        c0_one, c0_two, c0_three, c0_four, c0_five, c0_six]
      ring
  · by_cases hn : n = 0
    · have hmn : m + n ≠ 0 := by omega
      have hn' : -n = 0 := by omega
      have e : uq q (m + n) = uq q m := by rw [hn, add_zero]
      simp only [if_pos hn, if_neg hm, if_neg hmn, cF_eq_c0 hn, cF_eq_c0 hn', cF_of_ne hm, cF_of_ne hmn, e,
        pk_one, pk_two, pk_three, pk_four, pk_five, pk_six,
        c0_one, c0_two, c0_three, c0_four, c0_five, c0_six]
      ring
    · by_cases hmn : m + n = 0
      · have hn' : -n ≠ 0 := by omega
        have e1 : -n = m := by omega
        have e2 : uq q (-n) = uq q m := by rw [e1]
        have e3 : uq q n = 1 - uq q m := by
          have h : n = -m := by omega
          rw [h]
          exact uq_neg hq0 hq1 hm
        simp only [if_neg hn, if_neg hm, if_pos hmn, cF_eq_c0 hmn, cF_of_ne hm, cF_of_ne hn, cF_of_ne hn', e2, e3,
          pk_one, pk_two, pk_three, pk_four, pk_five, pk_six,
          c0_one, c0_two, c0_three, c0_four, c0_five, c0_six]
        ring
      · have hn' : -n ≠ 0 := by omega
        have hrel := uq_mul hq0 hq1 hm hn hmn
        simp only [if_neg hn, if_neg hm, if_neg hmn, cF_of_ne hm, cF_of_ne hn, cF_of_ne hmn, cF_of_ne hn',
          uq_neg hq0 hq1 hn, pk_one, pk_two, pk_three, pk_four, pk_five, pk_six]
        linear_combination (-6 * uq q (m + n) ^ 3 - 6 * uq q (m + n) ^ 2 * uq q n + 12 * uq q (m + n) ^ 2 - 6 * uq q (m + n) * uq q n ^ 2 + 12 * uq q (m + n) * uq q n - 7 * uq q (m + n) - 6 * uq q n ^ 3 + 12 * uq q n ^ 2 - 7 * uq q n + 1) * hrel

/-- The pointwise form of `FAY_{1,2}` (weight 5). -/
theorem fayPt_1_2 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (m n : ℤ) :
    cF 2 q m * cF 3 q (m + n)
      = (1 / 12) * (if n = 0 then cF 5 q m else 0) + (-(1 / 2)) * (if m = 0 then cF 5 q n else 0)
        + (1 / 3) * (if m + n = 0 then cF 5 q m else 0)
        + ((-1) * (cF 1 q m * cF 4 q n) + 1 * (cF 2 q m * cF 3 q n))
        + (1 * (cF 1 q (m + n) * cF 4 q (-n)) + (-2) * (cF 2 q (m + n) * cF 3 q (-n)) + 1 * (cF 3 q (m + n) * cF 2 q (-n))) := by
  by_cases hm : m = 0
  · by_cases hn : n = 0
    · have hmn : m + n = 0 := by omega
      have hn' : -n = 0 := by omega
      simp only [if_pos hn, if_pos hm, if_pos hmn, cF_eq_c0 hm, cF_eq_c0 hn, cF_eq_c0 hmn, cF_eq_c0 hn',
        c0_one, c0_two, c0_three, c0_four, c0_five, c0_six]
      norm_num
    · have hmn : m + n ≠ 0 := by omega
      have hn' : -n ≠ 0 := by omega
      have e : uq q (m + n) = uq q n := by rw [hm, zero_add]
      simp only [if_neg hn, if_pos hm, if_neg hmn, cF_eq_c0 hm, cF_of_ne hn, cF_of_ne hmn, cF_of_ne hn', e,
        uq_neg hq0 hq1 hn, pk_one, pk_two, pk_three, pk_four, pk_five, pk_six,
        c0_one, c0_two, c0_three, c0_four, c0_five, c0_six]
      ring
  · by_cases hn : n = 0
    · have hmn : m + n ≠ 0 := by omega
      have hn' : -n = 0 := by omega
      have e : uq q (m + n) = uq q m := by rw [hn, add_zero]
      simp only [if_pos hn, if_neg hm, if_neg hmn, cF_eq_c0 hn, cF_eq_c0 hn', cF_of_ne hm, cF_of_ne hmn, e,
        pk_one, pk_two, pk_three, pk_four, pk_five, pk_six,
        c0_one, c0_two, c0_three, c0_four, c0_five, c0_six]
      ring
    · by_cases hmn : m + n = 0
      · have hn' : -n ≠ 0 := by omega
        have e1 : -n = m := by omega
        have e2 : uq q (-n) = uq q m := by rw [e1]
        have e3 : uq q n = 1 - uq q m := by
          have h : n = -m := by omega
          rw [h]
          exact uq_neg hq0 hq1 hm
        simp only [if_neg hn, if_neg hm, if_pos hmn, cF_eq_c0 hmn, cF_of_ne hm, cF_of_ne hn, cF_of_ne hn', e2, e3,
          pk_one, pk_two, pk_three, pk_four, pk_five, pk_six,
          c0_one, c0_two, c0_three, c0_four, c0_five, c0_six]
        ring
      · have hn' : -n ≠ 0 := by omega
        have hrel := uq_mul hq0 hq1 hm hn hmn
        simp only [if_neg hn, if_neg hm, if_neg hmn, cF_of_ne hm, cF_of_ne hn, cF_of_ne hmn, cF_of_ne hn',
          uq_neg hq0 hq1 hn, pk_one, pk_two, pk_three, pk_four, pk_five, pk_six]
        linear_combination (-2 * uq q m * uq q (m + n) ^ 2 - 2 * uq q m * uq q (m + n) * uq q n + 3 * uq q m * uq q (m + n) - 2 * uq q m * uq q n ^ 2 + 3 * uq q m * uq q n - 1 * uq q m + 2 * uq q (m + n) ^ 2 * uq q n + 4 * uq q (m + n) * uq q n ^ 2 - 5 * uq q (m + n) * uq q n + 6 * uq q n ^ 3 - 10 * uq q n ^ 2 + 4 * uq q n) * hrel

/-- The pointwise form of `FAY_{0,4}` (weight 6). -/
theorem fayPt_0_4 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (m n : ℤ) :
    cF 1 q m * cF 5 q (m + n)
      = (1 / 5) * (if n = 0 then cF 6 q m else 0) + 1 * (if m = 0 then cF 6 q n else 0)
        + (1 / 5) * (if m + n = 0 then cF 6 q m else 0)
        + (1 * (cF 1 q m * cF 5 q n))
        + (1 * (cF 1 q (m + n) * cF 5 q (-n)) + (-4) * (cF 2 q (m + n) * cF 4 q (-n)) + 6 * (cF 3 q (m + n) * cF 3 q (-n)) + (-4) * (cF 4 q (m + n) * cF 2 q (-n)) + 1 * (cF 5 q (m + n) * cF 1 q (-n))) := by
  by_cases hm : m = 0
  · by_cases hn : n = 0
    · have hmn : m + n = 0 := by omega
      have hn' : -n = 0 := by omega
      simp only [if_pos hn, if_pos hm, if_pos hmn, cF_eq_c0 hm, cF_eq_c0 hn, cF_eq_c0 hmn, cF_eq_c0 hn',
        c0_one, c0_two, c0_three, c0_four, c0_five, c0_six]
      norm_num
    · have hmn : m + n ≠ 0 := by omega
      have hn' : -n ≠ 0 := by omega
      have e : uq q (m + n) = uq q n := by rw [hm, zero_add]
      simp only [if_neg hn, if_pos hm, if_neg hmn, cF_eq_c0 hm, cF_of_ne hn, cF_of_ne hmn, cF_of_ne hn', e,
        uq_neg hq0 hq1 hn, pk_one, pk_two, pk_three, pk_four, pk_five, pk_six,
        c0_one, c0_two, c0_three, c0_four, c0_five, c0_six]
      ring
  · by_cases hn : n = 0
    · have hmn : m + n ≠ 0 := by omega
      have hn' : -n = 0 := by omega
      have e : uq q (m + n) = uq q m := by rw [hn, add_zero]
      simp only [if_pos hn, if_neg hm, if_neg hmn, cF_eq_c0 hn, cF_eq_c0 hn', cF_of_ne hm, cF_of_ne hmn, e,
        pk_one, pk_two, pk_three, pk_four, pk_five, pk_six,
        c0_one, c0_two, c0_three, c0_four, c0_five, c0_six]
      ring
    · by_cases hmn : m + n = 0
      · have hn' : -n ≠ 0 := by omega
        have e1 : -n = m := by omega
        have e2 : uq q (-n) = uq q m := by rw [e1]
        have e3 : uq q n = 1 - uq q m := by
          have h : n = -m := by omega
          rw [h]
          exact uq_neg hq0 hq1 hm
        simp only [if_neg hn, if_neg hm, if_pos hmn, cF_eq_c0 hmn, cF_of_ne hm, cF_of_ne hn, cF_of_ne hn', e2, e3,
          pk_one, pk_two, pk_three, pk_four, pk_five, pk_six,
          c0_one, c0_two, c0_three, c0_four, c0_five, c0_six]
        ring
      · have hn' : -n ≠ 0 := by omega
        have hrel := uq_mul hq0 hq1 hm hn hmn
        simp only [if_neg hn, if_neg hm, if_neg hmn, cF_of_ne hm, cF_of_ne hn, cF_of_ne hmn, cF_of_ne hn',
          uq_neg hq0 hq1 hn, pk_one, pk_two, pk_three, pk_four, pk_five, pk_six]
        linear_combination (-24 * uq q (m + n) ^ 4 - 24 * uq q (m + n) ^ 3 * uq q n + 60 * uq q (m + n) ^ 3 - 24 * uq q (m + n) ^ 2 * uq q n ^ 2 + 60 * uq q (m + n) ^ 2 * uq q n - 50 * uq q (m + n) ^ 2 - 24 * uq q (m + n) * uq q n ^ 3 + 60 * uq q (m + n) * uq q n ^ 2 - 50 * uq q (m + n) * uq q n + 15 * uq q (m + n) - 24 * uq q n ^ 4 + 60 * uq q n ^ 3 - 50 * uq q n ^ 2 + 15 * uq q n - 1) * hrel

/-- The pointwise form of `FAY_{1,3}` (weight 6). -/
theorem fayPt_1_3 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (m n : ℤ) :
    cF 2 q m * cF 4 q (m + n)
      = (1 / 20) * (if n = 0 then cF 6 q m else 0) + (-(1 / 2)) * (if m = 0 then cF 6 q n else 0)
        + (-(1 / 4)) * (if m + n = 0 then cF 6 q m else 0)
        + ((-1) * (cF 1 q m * cF 5 q n) + 1 * (cF 2 q m * cF 4 q n))
        + ((-1) * (cF 1 q (m + n) * cF 5 q (-n)) + 3 * (cF 2 q (m + n) * cF 4 q (-n)) + (-3) * (cF 3 q (m + n) * cF 3 q (-n)) + 1 * (cF 4 q (m + n) * cF 2 q (-n))) := by
  by_cases hm : m = 0
  · by_cases hn : n = 0
    · have hmn : m + n = 0 := by omega
      have hn' : -n = 0 := by omega
      simp only [if_pos hn, if_pos hm, if_pos hmn, cF_eq_c0 hm, cF_eq_c0 hn, cF_eq_c0 hmn, cF_eq_c0 hn',
        c0_one, c0_two, c0_three, c0_four, c0_five, c0_six]
      norm_num
    · have hmn : m + n ≠ 0 := by omega
      have hn' : -n ≠ 0 := by omega
      have e : uq q (m + n) = uq q n := by rw [hm, zero_add]
      simp only [if_neg hn, if_pos hm, if_neg hmn, cF_eq_c0 hm, cF_of_ne hn, cF_of_ne hmn, cF_of_ne hn', e,
        uq_neg hq0 hq1 hn, pk_one, pk_two, pk_three, pk_four, pk_five, pk_six,
        c0_one, c0_two, c0_three, c0_four, c0_five, c0_six]
      ring
  · by_cases hn : n = 0
    · have hmn : m + n ≠ 0 := by omega
      have hn' : -n = 0 := by omega
      have e : uq q (m + n) = uq q m := by rw [hn, add_zero]
      simp only [if_pos hn, if_neg hm, if_neg hmn, cF_eq_c0 hn, cF_eq_c0 hn', cF_of_ne hm, cF_of_ne hmn, e,
        pk_one, pk_two, pk_three, pk_four, pk_five, pk_six,
        c0_one, c0_two, c0_three, c0_four, c0_five, c0_six]
      ring
    · by_cases hmn : m + n = 0
      · have hn' : -n ≠ 0 := by omega
        have e1 : -n = m := by omega
        have e2 : uq q (-n) = uq q m := by rw [e1]
        have e3 : uq q n = 1 - uq q m := by
          have h : n = -m := by omega
          rw [h]
          exact uq_neg hq0 hq1 hm
        simp only [if_neg hn, if_neg hm, if_pos hmn, cF_eq_c0 hmn, cF_of_ne hm, cF_of_ne hn, cF_of_ne hn', e2, e3,
          pk_one, pk_two, pk_three, pk_four, pk_five, pk_six,
          c0_one, c0_two, c0_three, c0_four, c0_five, c0_six]
        ring
      · have hn' : -n ≠ 0 := by omega
        have hrel := uq_mul hq0 hq1 hm hn hmn
        simp only [if_neg hn, if_neg hm, if_neg hmn, cF_of_ne hm, cF_of_ne hn, cF_of_ne hmn, cF_of_ne hn',
          uq_neg hq0 hq1 hn, pk_one, pk_two, pk_three, pk_four, pk_five, pk_six]
        linear_combination (-6 * uq q m * uq q (m + n) ^ 3 - 6 * uq q m * uq q (m + n) ^ 2 * uq q n + 12 * uq q m * uq q (m + n) ^ 2 - 6 * uq q m * uq q (m + n) * uq q n ^ 2 + 12 * uq q m * uq q (m + n) * uq q n - 7 * uq q m * uq q (m + n) - 6 * uq q m * uq q n ^ 3 + 12 * uq q m * uq q n ^ 2 - 7 * uq q m * uq q n + 1 * uq q m + 6 * uq q (m + n) ^ 3 * uq q n + 12 * uq q (m + n) ^ 2 * uq q n ^ 2 - 18 * uq q (m + n) ^ 2 * uq q n + 18 * uq q (m + n) * uq q n ^ 3 - 36 * uq q (m + n) * uq q n ^ 2 + 19 * uq q (m + n) * uq q n + 24 * uq q n ^ 4 - 54 * uq q n ^ 3 + 38 * uq q n ^ 2 - 8 * uq q n) * hrel

/-- The pointwise form of `FAY_{2,2}` (weight 6). -/
theorem fayPt_2_2 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (m n : ℤ) :
    cF 3 q m * cF 3 q (m + n)
      = (1 / 30) * (if n = 0 then cF 6 q m else 0) + (1 / 3) * (if m = 0 then cF 6 q n else 0)
        + (1 / 3) * (if m + n = 0 then cF 6 q m else 0)
        + (1 * (cF 1 q m * cF 5 q n) + (-2) * (cF 2 q m * cF 4 q n) + 1 * (cF 3 q m * cF 3 q n))
        + (1 * (cF 1 q (m + n) * cF 5 q (-n)) + (-2) * (cF 2 q (m + n) * cF 4 q (-n)) + 1 * (cF 3 q (m + n) * cF 3 q (-n))) := by
  by_cases hm : m = 0
  · by_cases hn : n = 0
    · have hmn : m + n = 0 := by omega
      have hn' : -n = 0 := by omega
      simp only [if_pos hn, if_pos hm, if_pos hmn, cF_eq_c0 hm, cF_eq_c0 hn, cF_eq_c0 hmn, cF_eq_c0 hn',
        c0_one, c0_two, c0_three, c0_four, c0_five, c0_six]
      norm_num
    · have hmn : m + n ≠ 0 := by omega
      have hn' : -n ≠ 0 := by omega
      have e : uq q (m + n) = uq q n := by rw [hm, zero_add]
      simp only [if_neg hn, if_pos hm, if_neg hmn, cF_eq_c0 hm, cF_of_ne hn, cF_of_ne hmn, cF_of_ne hn', e,
        uq_neg hq0 hq1 hn, pk_one, pk_two, pk_three, pk_four, pk_five, pk_six,
        c0_one, c0_two, c0_three, c0_four, c0_five, c0_six]
      ring
  · by_cases hn : n = 0
    · have hmn : m + n ≠ 0 := by omega
      have hn' : -n = 0 := by omega
      have e : uq q (m + n) = uq q m := by rw [hn, add_zero]
      simp only [if_pos hn, if_neg hm, if_neg hmn, cF_eq_c0 hn, cF_eq_c0 hn', cF_of_ne hm, cF_of_ne hmn, e,
        pk_one, pk_two, pk_three, pk_four, pk_five, pk_six,
        c0_one, c0_two, c0_three, c0_four, c0_five, c0_six]
      ring
    · by_cases hmn : m + n = 0
      · have hn' : -n ≠ 0 := by omega
        have e1 : -n = m := by omega
        have e2 : uq q (-n) = uq q m := by rw [e1]
        have e3 : uq q n = 1 - uq q m := by
          have h : n = -m := by omega
          rw [h]
          exact uq_neg hq0 hq1 hm
        simp only [if_neg hn, if_neg hm, if_pos hmn, cF_eq_c0 hmn, cF_of_ne hm, cF_of_ne hn, cF_of_ne hn', e2, e3,
          pk_one, pk_two, pk_three, pk_four, pk_five, pk_six,
          c0_one, c0_two, c0_three, c0_four, c0_five, c0_six]
        ring
      · have hn' : -n ≠ 0 := by omega
        have hrel := uq_mul hq0 hq1 hm hn hmn
        simp only [if_neg hn, if_neg hm, if_neg hmn, cF_of_ne hm, cF_of_ne hn, cF_of_ne hmn, cF_of_ne hn',
          uq_neg hq0 hq1 hn, pk_one, pk_two, pk_three, pk_four, pk_five, pk_six]
        linear_combination (-4 * uq q m ^ 2 * uq q (m + n) ^ 2 - 4 * uq q m ^ 2 * uq q (m + n) * uq q n + 6 * uq q m ^ 2 * uq q (m + n) - 4 * uq q m ^ 2 * uq q n ^ 2 + 6 * uq q m ^ 2 * uq q n - 2 * uq q m ^ 2 + 4 * uq q m * uq q (m + n) ^ 2 * uq q n + 2 * uq q m * uq q (m + n) ^ 2 + 8 * uq q m * uq q (m + n) * uq q n ^ 2 - 8 * uq q m * uq q (m + n) * uq q n - 3 * uq q m * uq q (m + n) + 12 * uq q m * uq q n ^ 3 - 18 * uq q m * uq q n ^ 2 + 5 * uq q m * uq q n + 1 * uq q m - 4 * uq q (m + n) ^ 2 * uq q n ^ 2 + 2 * uq q (m + n) ^ 2 * uq q n - 12 * uq q (m + n) * uq q n ^ 3 + 18 * uq q (m + n) * uq q n ^ 2 - 5 * uq q (m + n) * uq q n - 24 * uq q n ^ 4 + 48 * uq q n ^ 3 - 28 * uq q n ^ 2 + 4 * uq q n) * hrel

end Tower.C6
