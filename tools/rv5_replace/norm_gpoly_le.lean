theorem norm_gpoly_le (J H : ℂ) :
    ‖gpoly J H‖
      ≤ 3 / 8 * ‖H‖ ^ 5 + 15 / 8 * ‖J‖ * ‖H‖ ^ 4 + 5 / 2 * ‖J‖ ^ 2 * ‖H‖ ^ 3 := by
  have c1 : ‖(3 / 8 : ℂ)‖ = 3 / 8 := by
    rw [norm_div, Complex.norm_ofNat, Complex.norm_ofNat]
  have c2 : ‖(15 / 8 : ℂ)‖ = 15 / 8 := by
    rw [norm_div, Complex.norm_ofNat, Complex.norm_ofNat]
  have c3 : ‖(5 / 2 : ℂ)‖ = 5 / 2 := by
    rw [norm_div, Complex.norm_ofNat, Complex.norm_ofNat]
  have n1 : ‖3 / 8 * H ^ 5‖ = 3 / 8 * ‖H‖ ^ 5 := by
    rw [norm_mul, norm_pow, c1]
  have n2 : ‖15 / 8 * J * H ^ 4‖ = 15 / 8 * ‖J‖ * ‖H‖ ^ 4 := by
    rw [norm_mul, norm_mul, norm_pow, c2]
  have n3 : ‖5 / 2 * J ^ 2 * H ^ 3‖ = 5 / 2 * ‖J‖ ^ 2 * ‖H‖ ^ 3 := by
    rw [norm_mul, norm_mul, norm_pow, norm_pow, c3]
  have t1 : ‖3 / 8 * H ^ 5 - 15 / 8 * J * H ^ 4 + 5 / 2 * J ^ 2 * H ^ 3‖
      ≤ ‖3 / 8 * H ^ 5 - 15 / 8 * J * H ^ 4‖ + ‖5 / 2 * J ^ 2 * H ^ 3‖ :=
    norm_add_le _ _
  have t2 : ‖3 / 8 * H ^ 5 - 15 / 8 * J * H ^ 4‖
      ≤ ‖3 / 8 * H ^ 5‖ + ‖15 / 8 * J * H ^ 4‖ := norm_sub_le _ _
  rw [n1, n2] at t2
  rw [n3] at t1
  show ‖3 / 8 * H ^ 5 - 15 / 8 * J * H ^ 4 + 5 / 2 * J ^ 2 * H ^ 3‖
    ≤ 3 / 8 * ‖H‖ ^ 5 + 15 / 8 * ‖J‖ * ‖H‖ ^ 4 + 5 / 2 * ‖J‖ ^ 2 * ‖H‖ ^ 3
  linarith
