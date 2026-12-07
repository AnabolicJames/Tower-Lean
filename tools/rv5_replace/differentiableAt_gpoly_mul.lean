theorem differentiableAt_gpoly_mul {J H E : ℂ → ℂ} {w : ℂ} (hJ : DifferentiableAt ℂ J w)
    (hH : DifferentiableAt ℂ H w) (hEx : DifferentiableAt ℂ E w) :
    DifferentiableAt ℂ (fun y : ℂ => gpoly (J y) (H y) * E y) w := by
  have t1 : DifferentiableAt ℂ (fun y : ℂ => 3 / 8 * H y ^ 5) w :=
    (hH.fun_pow 5).const_mul (3 / 8 : ℂ)
  have t2 : DifferentiableAt ℂ (fun y : ℂ => 15 / 8 * J y * H y ^ 4) w :=
    (hJ.const_mul (15 / 8 : ℂ)).fun_mul (hH.fun_pow 4)
  have t3 : DifferentiableAt ℂ (fun y : ℂ => 5 / 2 * J y ^ 2 * H y ^ 3) w :=
    ((hJ.fun_pow 2).const_mul (5 / 2 : ℂ)).fun_mul (hH.fun_pow 3)
  have t4 : DifferentiableAt ℂ (fun y : ℂ =>
      3 / 8 * H y ^ 5 - 15 / 8 * J y * H y ^ 4 + 5 / 2 * J y ^ 2 * H y ^ 3) w :=
    (t1.fun_sub t2).fun_add t3
  have t5 : DifferentiableAt ℂ (fun y : ℂ =>
      (3 / 8 * H y ^ 5 - 15 / 8 * J y * H y ^ 4 + 5 / 2 * J y ^ 2 * H y ^ 3) * E y) w :=
    t4.fun_mul hEx
  exact t5
