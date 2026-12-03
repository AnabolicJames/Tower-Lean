/-- **For `0 < δ ≤ 3` there is `C` with `sidePhi(e^u) ≤ C e^{-δu}` for every real `u`.** -/
theorem sidePhi_exp_le {δ : ℝ} (hδ : 0 < δ) (hδ3 : δ ≤ 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, sidePhi (Real.exp u) ≤ C * Real.exp (-δ * u) := by
  have hκ : 0 ≤ Real.exp 1 * besselK0 1 :=
    mul_nonneg (Real.exp_pos 1).le (besselK0_nonneg 1)
  have hB15 : (0 : ℝ) ≤ 27 / 8 * (Real.exp 1 * besselK0 1) ^ 5 :=
    mul_nonneg (by norm_num) (pow_nonneg hκ 5)
  have hB24 : (0 : ℝ) ≤ 27 / 8 * (Real.exp 1 * besselK0 1) ^ 4 :=
    mul_nonneg (by norm_num) (pow_nonneg hκ 4)
  have l15 : ∀ u : ℝ, 0 < u → |besselI0 (Real.exp u) ^ 0 * besselK0 (Real.exp u) ^ 5|
      ≤ 27 / 8 * (Real.exp 1 * besselK0 1) ^ 5 * Real.exp (-3 * u) :=
    fun u hu => besselIK_exp_abs_le_large 0 3 hu
  have l24 : ∀ u : ℝ, 0 < u → |besselI0 (Real.exp u) ^ 1 * besselK0 (Real.exp u) ^ 4|
      ≤ 27 / 8 * (Real.exp 1 * besselK0 1) ^ 4 * Real.exp (-3 * u) :=
    fun u hu => besselIK_exp_abs_le_large 1 1 hu
  have l33 : ∀ u : ℝ, 0 < u → |besselI0 (Real.exp u) ^ 2 * besselK0 (Real.exp u) ^ 3| ≤ Real.exp 1 * besselK0 1 * Real.exp (-3 * u) :=
    fun u hu => besselIK23_exp_abs_le_large hu
  obtain ⟨C15, hC15, k15⟩ := exists_besselIK_exp_le 0 5 hB15 l15 hδ hδ3
  obtain ⟨C24, hC24, k24⟩ := exists_besselIK_exp_le 1 4 hB24 l24 hδ hδ3
  obtain ⟨C33, hC33, k33⟩ := exists_besselIK_exp_le 2 3 hκ l33 hδ hδ3
  have hc : (0 : ℝ) ≤ 2 / π := (div_pos two_pos Real.pi_pos).le
  have hc15 : (0 : ℝ) ≤ 3 / 8 * (2 / π) ^ 5 := mul_nonneg (by norm_num) (pow_nonneg hc 5)
  have hc24 : (0 : ℝ) ≤ 15 / 8 * (2 / π) ^ 4 := mul_nonneg (by norm_num) (pow_nonneg hc 4)
  have hc33 : (0 : ℝ) ≤ 5 / 2 * (2 / π) ^ 3 := mul_nonneg (by norm_num) (pow_nonneg hc 3)
  refine ⟨3 / 8 * (2 / π) ^ 5 * C15 + 15 / 8 * (2 / π) ^ 4 * C24 + 5 / 2 * (2 / π) ^ 3 * C33,
    add_nonneg (add_nonneg (mul_nonneg hc15 hC15) (mul_nonneg hc24 hC24))
      (mul_nonneg hc33 hC33), fun u => ?_⟩
  have e1 : sidePhi (Real.exp u)
      = 3 / 8 * (2 / π) ^ 5 * (besselI0 (Real.exp u) ^ 0 * besselK0 (Real.exp u) ^ 5)
        + 15 / 8 * (2 / π) ^ 4 * (besselI0 (Real.exp u) ^ 1 * besselK0 (Real.exp u) ^ 4)
        + 5 / 2 * (2 / π) ^ 3 * (besselI0 (Real.exp u) ^ 2 * besselK0 (Real.exp u) ^ 3) := by
    show 3 / 8 * (2 / π * besselK0 (Real.exp u)) ^ 5
        + 15 / 8 * besselI0 (Real.exp u) * (2 / π * besselK0 (Real.exp u)) ^ 4
        + 5 / 2 * besselI0 (Real.exp u) ^ 2 * (2 / π * besselK0 (Real.exp u)) ^ 3
      = 3 / 8 * (2 / π) ^ 5 * (besselI0 (Real.exp u) ^ 0 * besselK0 (Real.exp u) ^ 5)
        + 15 / 8 * (2 / π) ^ 4 * (besselI0 (Real.exp u) ^ 1 * besselK0 (Real.exp u) ^ 4)
        + 5 / 2 * (2 / π) ^ 3 * (besselI0 (Real.exp u) ^ 2 * besselK0 (Real.exp u) ^ 3)
    ring
  have e2 : 3 / 8 * (2 / π) ^ 5 * (C15 * Real.exp (-δ * u))
        + 15 / 8 * (2 / π) ^ 4 * (C24 * Real.exp (-δ * u))
        + 5 / 2 * (2 / π) ^ 3 * (C33 * Real.exp (-δ * u))
      = (3 / 8 * (2 / π) ^ 5 * C15 + 15 / 8 * (2 / π) ^ 4 * C24 + 5 / 2 * (2 / π) ^ 3 * C33)
        * Real.exp (-δ * u) := by ring
  have h : 3 / 8 * (2 / π) ^ 5 * (besselI0 (Real.exp u) ^ 0 * besselK0 (Real.exp u) ^ 5)
        + 15 / 8 * (2 / π) ^ 4 * (besselI0 (Real.exp u) ^ 1 * besselK0 (Real.exp u) ^ 4)
        + 5 / 2 * (2 / π) ^ 3 * (besselI0 (Real.exp u) ^ 2 * besselK0 (Real.exp u) ^ 3)
      ≤ 3 / 8 * (2 / π) ^ 5 * (C15 * Real.exp (-δ * u))
        + 15 / 8 * (2 / π) ^ 4 * (C24 * Real.exp (-δ * u))
        + 5 / 2 * (2 / π) ^ 3 * (C33 * Real.exp (-δ * u)) :=
    add_le_add (add_le_add (mul_le_mul_of_nonneg_left (k15 u) hc15)
      (mul_le_mul_of_nonneg_left (k24 u) hc24)) (mul_le_mul_of_nonneg_left (k33 u) hc33)
  exact le_trans (le_of_eq e1) (le_trans h (le_of_eq e2))
