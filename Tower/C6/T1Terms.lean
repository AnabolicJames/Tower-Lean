import Mathlib
import Tower.C6.PiDeriv

/-!
# The Gram rung, step 11 (part 1): Lemma R′, the terms of `T1` and the substitution

For a word `RI2 (L_k α) (L_l β)` (`k + l` odd) the absolutely convergent part is
`T1 = ∫₀^∞ y^{-k} hT_k(α, 1/y) · Σ μ^{-1} ν^{l-2} τ(2πμβ) e^{-2πμνy} dy` (and the same at `1 - α`).
Its terms, indexed by `p = ((m, J), (μ, ν))` (shifted by one), are `t1Phi a b x β p` (`k = a + 2`, `l = b + 2`); in each
of them the substitution `y = ((J + x)/(μ + 1)) u` (`phi_subst`) gives the term `t1Psi a b x β p` of
`∫₀^∞ u^{-k} H_{k-1}(β, 1/u) · twr (l-2) 0 x u du`.  So the integrals of the terms agree (`integral_t1Phi_eq`, and with
absolute values, `integral_abs_t1Phi_eq`), and every term is integrable on `(0, ∞)` (`integrableOn_t1Phi`,
`integrableOn_t1Psi`, from `y^{-n} e^{-A/y} ≤ n!/A^n`).
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

/-- The trigonometric factor of `H_K`: `cos` for `K` even, `sin` for `K` odd. -/
noncomputable def trigK (K : ℕ) (θ : ℝ) : ℝ := if Even K then Real.cos θ else Real.sin θ

theorem abs_trigK_le (K : ℕ) (θ : ℝ) : |trigK K θ| ≤ 1 := by
  unfold trigK
  split_ifs
  · exact Real.abs_cos_le_one θ
  · exact Real.abs_sin_le_one θ

/-- The terms of `y^{-(a+2)} hT_{a+2}(x, 1/y) · Σ (μ+1)^{-1} (ν+1)^b τ e^{-2π(μ+1)(ν+1)y}`. -/
noncomputable def t1Phi (a b : ℕ) (x β : ℝ) (p : (ℕ × ℕ) × (ℕ × ℕ)) (y : ℝ) : ℝ :=
  ((p.1.2 : ℝ) + x) ^ (a + 1) * ((p.2.2 : ℝ) + 1) ^ b * trigK (a + 1) (2 * π * ((p.2.1 : ℝ) + 1) * β)
    / (((p.2.1 : ℝ) + 1) * y ^ (a + 2))
    * (Real.exp (-(2 * π * ((p.1.1 : ℝ) + 1) * ((p.1.2 : ℝ) + x) / y))
      * Real.exp (-(2 * π * ((p.2.1 : ℝ) + 1) * ((p.2.2 : ℝ) + 1) * y)))

/-- The terms of `u^{-(a+2)} H_{a+1}(β, 1/u) · twr b 0 x u`. -/
noncomputable def t1Psi (a b : ℕ) (x β : ℝ) (p : (ℕ × ℕ) × (ℕ × ℕ)) (u : ℝ) : ℝ :=
  ((p.2.1 : ℝ) + 1) ^ a * ((p.2.2 : ℝ) + 1) ^ b * trigK (a + 1) (2 * π * ((p.2.1 : ℝ) + 1) * β)
    / u ^ (a + 2)
    * (Real.exp (-(2 * π * ((p.2.1 : ℝ) + 1) * ((p.1.1 : ℝ) + 1) / u))
      * Real.exp (-(2 * π * ((p.2.2 : ℝ) + 1) * ((p.1.2 : ℝ) + x) * u)))

/-- The substitution in one term, in general form. -/
theorem phi_subst_aux (a b : ℕ) {A M Q N u : ℝ} (τ : ℝ) (hA : 0 < A) (hM : 0 < M) (hu : 0 < u) :
    A / M * (A ^ (a + 1) * N ^ b * τ / (M * (A / M * u) ^ (a + 2))
      * (Real.exp (-(2 * π * Q * A / (A / M * u))) * Real.exp (-(2 * π * M * N * (A / M * u)))))
    = M ^ a * N ^ b * τ / u ^ (a + 2) * (Real.exp (-(2 * π * M * Q / u)) * Real.exp (-(2 * π * N * A * u))) := by
  have hA' : A ≠ 0 := hA.ne'
  have hM' : M ≠ 0 := hM.ne'
  have hu' : u ≠ 0 := hu.ne'
  have hAi : A * A⁻¹ = 1 := mul_inv_cancel₀ hA'
  have hMi : M * M⁻¹ = 1 := mul_inv_cancel₀ hM'
  have e1 : 2 * π * Q * A / (A / M * u) = 2 * π * M * Q / u := by
    first
      | linear_combination (2 * π * Q * M * u⁻¹) * hAi
      | (field_simp; done)
      | (field_simp; ring)
  have e2 : 2 * π * M * N * (A / M * u) = 2 * π * N * A * u := by
    first
      | linear_combination (2 * π * N * A * u) * hMi
      | (field_simp; done)
      | (field_simp; ring)
  rw [e1, e2]
  have hAp : (A / M * u) ^ (a + 2) = A ^ (a + 2) * u ^ (a + 2) / M ^ (a + 2) := by
    rw [div_mul_eq_mul_div, div_pow, mul_pow]
  rw [hAp]
  first
    | (field_simp; done)
    | (field_simp; ring)

/-- **The substitution**: with `c = (J + x)/(μ + 1)`, `c · t1Phi(c u) = t1Psi(u)` for `u > 0`. -/
theorem phi_subst (a b : ℕ) {x : ℝ} (hx : 0 < x) (β : ℝ) (p : (ℕ × ℕ) × (ℕ × ℕ)) {u : ℝ} (hu : 0 < u) :
    ((p.1.2 : ℝ) + x) / ((p.2.1 : ℝ) + 1) * t1Phi a b x β p (((p.1.2 : ℝ) + x) / ((p.2.1 : ℝ) + 1) * u)
      = t1Psi a b x β p u := by
  have hA : 0 < (p.1.2 : ℝ) + x := by have := Nat.cast_nonneg (α := ℝ) p.1.2; linarith
  have hM : 0 < (p.2.1 : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) p.2.1; linarith
  unfold t1Phi t1Psi
  exact phi_subst_aux a b _ hA hM hu

theorem t1Phi_abs_subst (a b : ℕ) {x : ℝ} (hx : 0 < x) (β : ℝ) (p : (ℕ × ℕ) × (ℕ × ℕ)) {u : ℝ} (hu : 0 < u) :
    ((p.1.2 : ℝ) + x) / ((p.2.1 : ℝ) + 1) * |t1Phi a b x β p (((p.1.2 : ℝ) + x) / ((p.2.1 : ℝ) + 1) * u)|
      = |t1Psi a b x β p u| := by
  have hA : 0 < (p.1.2 : ℝ) + x := by have := Nat.cast_nonneg (α := ℝ) p.1.2; linarith
  have hM : 0 < (p.2.1 : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) p.2.1; linarith
  have hc : 0 < ((p.1.2 : ℝ) + x) / ((p.2.1 : ℝ) + 1) := div_pos hA hM
  rw [← phi_subst a b hx β p hu, abs_mul, abs_of_pos hc]

/-- A substitution in a set integral over `(0, ∞)`: `∫ g = ∫ c g(c u) du`. -/
theorem integral_Ioi_eq_smul_comp (g : ℝ → ℝ) {c : ℝ} (hc : 0 < c) :
    ∫ y in Ioi (0 : ℝ), g y = ∫ u in Ioi (0 : ℝ), c * g (c * u) := by
  have h := integral_comp_mul_left_Ioi g 0 hc
  rw [mul_zero, smul_eq_mul] at h
  rw [integral_const_mul, h, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]

/-- **The integrals of the terms agree.** -/
theorem integral_t1Phi_eq (a b : ℕ) {x : ℝ} (hx : 0 < x) (β : ℝ) (p : (ℕ × ℕ) × (ℕ × ℕ)) :
    ∫ y in Ioi (0 : ℝ), t1Phi a b x β p y = ∫ u in Ioi (0 : ℝ), t1Psi a b x β p u := by
  have hA : 0 < (p.1.2 : ℝ) + x := by have := Nat.cast_nonneg (α := ℝ) p.1.2; linarith
  have hM : 0 < (p.2.1 : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) p.2.1; linarith
  rw [integral_Ioi_eq_smul_comp (t1Phi a b x β p) (div_pos hA hM)]
  exact setIntegral_congr_fun measurableSet_Ioi (fun u hu => phi_subst a b hx β p hu)

theorem integral_abs_t1Phi_eq (a b : ℕ) {x : ℝ} (hx : 0 < x) (β : ℝ) (p : (ℕ × ℕ) × (ℕ × ℕ)) :
    ∫ y in Ioi (0 : ℝ), |t1Phi a b x β p y| = ∫ u in Ioi (0 : ℝ), |t1Psi a b x β p u| := by
  have hA : 0 < (p.1.2 : ℝ) + x := by have := Nat.cast_nonneg (α := ℝ) p.1.2; linarith
  have hM : 0 < (p.2.1 : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) p.2.1; linarith
  rw [integral_Ioi_eq_smul_comp (fun y => |t1Phi a b x β p y|) (div_pos hA hM)]
  exact setIntegral_congr_fun measurableSet_Ioi (fun u hu => t1Phi_abs_subst a b hx β p hu)

/-! ### Each term is integrable -/

/-- `y^{-n} e^{-A/y} ≤ n!/A^n` for `y > 0`, `A > 0`. -/
theorem inv_pow_mul_exp_le (n : ℕ) {A y : ℝ} (hA : 0 < A) (hy : 0 < y) :
    Real.exp (-(A / y)) / y ^ n ≤ (n.factorial : ℝ) / A ^ n := by
  have h := pow_mul_exp_le n hA (inv_pos.mpr hy).le
  have e : Real.exp (-(A / y)) / y ^ n = y⁻¹ ^ n * Real.exp (-(A * y⁻¹)) := by
    rw [div_eq_mul_inv A y, div_eq_mul_inv, inv_pow]
    ring
  rw [e]
  exact h

theorem measurable_t1Phi (a b : ℕ) (x β : ℝ) (p : (ℕ × ℕ) × (ℕ × ℕ)) : Measurable (t1Phi a b x β p) := by
  unfold t1Phi
  first
    | fun_prop
    | measurability

theorem measurable_t1Psi (a b : ℕ) (x β : ℝ) (p : (ℕ × ℕ) × (ℕ × ℕ)) : Measurable (t1Psi a b x β p) := by
  unfold t1Psi
  first
    | fun_prop
    | measurability

theorem integrableOn_t1Phi (a b : ℕ) {x : ℝ} (hx : 0 < x) (β : ℝ) (p : (ℕ × ℕ) × (ℕ × ℕ)) :
    IntegrableOn (t1Phi a b x β p) (Ioi 0) := by
  have hA : 0 < (p.1.2 : ℝ) + x := by have := Nat.cast_nonneg (α := ℝ) p.1.2; linarith
  have hM : 0 < (p.2.1 : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) p.2.1; linarith
  have hQ : 0 < (p.1.1 : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) p.1.1; linarith
  have hN : 0 < (p.2.2 : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) p.2.2; linarith
  have h2π : 0 < 2 * π := mul_pos two_pos Real.pi_pos
  have hAA : 0 < 2 * π * ((p.1.1 : ℝ) + 1) * ((p.1.2 : ℝ) + x) := mul_pos (mul_pos h2π hQ) hA
  have hB : 0 < 2 * π * ((p.2.1 : ℝ) + 1) * ((p.2.2 : ℝ) + 1) := mul_pos (mul_pos h2π hM) hN
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = ((p.1.2 : ℝ) + x) ^ (a + 1) * ((p.2.2 : ℝ) + 1) ^ b / ((p.2.1 : ℝ) + 1) :=
    ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by
    rw [hD]
    exact div_nonneg (mul_nonneg (pow_nonneg hA.le _) (pow_nonneg hN.le _)) hM.le
  obtain ⟨F, hF⟩ : ∃ F : ℝ,
      F = ((a + 2).factorial : ℝ) / (2 * π * ((p.1.1 : ℝ) + 1) * ((p.1.2 : ℝ) + x)) ^ (a + 2) := ⟨_, rfl⟩
  have hg : IntegrableOn
      (fun y : ℝ => D * F * Real.exp (-(2 * π * ((p.2.1 : ℝ) + 1) * ((p.2.2 : ℝ) + 1)) * y)) (Ioi 0) :=
    Integrable.const_mul (exp_neg_integrableOn_Ioi 0 hB) (D * F)
  refine hg.mono' (measurable_t1Phi a b x β p).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall (fun y hy => ?_))
  have hy0 : 0 < y := hy
  show ‖t1Phi a b x β p y‖ ≤ D * F * Real.exp (-(2 * π * ((p.2.1 : ℝ) + 1) * ((p.2.2 : ℝ) + 1)) * y)
  have hform : t1Phi a b x β p y = (D * trigK (a + 1) (2 * π * ((p.2.1 : ℝ) + 1) * β))
      * (Real.exp (-(2 * π * ((p.1.1 : ℝ) + 1) * ((p.1.2 : ℝ) + x) / y)) / y ^ (a + 2)
        * Real.exp (-(2 * π * ((p.2.1 : ℝ) + 1) * ((p.2.2 : ℝ) + 1)) * y)) := by
    rw [hD, neg_mul]
    unfold t1Phi
    rw [div_mul_eq_div_div]
    ring
  have hE2 : 0 < Real.exp (-(2 * π * ((p.2.1 : ℝ) + 1) * ((p.2.2 : ℝ) + 1)) * y) := Real.exp_pos _
  have hE1 : 0 ≤ Real.exp (-(2 * π * ((p.1.1 : ℝ) + 1) * ((p.1.2 : ℝ) + x) / y)) / y ^ (a + 2) :=
    div_nonneg (Real.exp_pos _).le (pow_nonneg hy0.le _)
  rw [hform, Real.norm_eq_abs, abs_mul (D * trigK (a + 1) (2 * π * ((p.2.1 : ℝ) + 1) * β)),
    abs_mul D, abs_of_nonneg hD0, abs_of_nonneg (mul_nonneg hE1 hE2.le)]
  have hT := abs_trigK_le (a + 1) (2 * π * ((p.2.1 : ℝ) + 1) * β)
  have hE : Real.exp (-(2 * π * ((p.1.1 : ℝ) + 1) * ((p.1.2 : ℝ) + x) / y)) / y ^ (a + 2) ≤ F := by
    rw [hF]
    exact inv_pow_mul_exp_le (a + 2) hAA hy0
  have h1 := mul_le_mul_of_nonneg_left hT hD0
  have h2 := mul_le_mul_of_nonneg_right hE hE2.le
  calc D * |trigK (a + 1) (2 * π * ((p.2.1 : ℝ) + 1) * β)|
        * (Real.exp (-(2 * π * ((p.1.1 : ℝ) + 1) * ((p.1.2 : ℝ) + x) / y)) / y ^ (a + 2)
          * Real.exp (-(2 * π * ((p.2.1 : ℝ) + 1) * ((p.2.2 : ℝ) + 1)) * y))
      ≤ D * 1 * (F * Real.exp (-(2 * π * ((p.2.1 : ℝ) + 1) * ((p.2.2 : ℝ) + 1)) * y)) :=
        mul_le_mul h1 h2 (mul_nonneg hE1 hE2.le) (by rw [mul_one]; exact hD0)
    _ = D * F * Real.exp (-(2 * π * ((p.2.1 : ℝ) + 1) * ((p.2.2 : ℝ) + 1)) * y) := by ring

theorem integrableOn_t1Psi (a b : ℕ) {x : ℝ} (hx : 0 < x) (β : ℝ) (p : (ℕ × ℕ) × (ℕ × ℕ)) :
    IntegrableOn (t1Psi a b x β p) (Ioi 0) := by
  have hA : 0 < (p.1.2 : ℝ) + x := by have := Nat.cast_nonneg (α := ℝ) p.1.2; linarith
  have hM : 0 < (p.2.1 : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) p.2.1; linarith
  have hQ : 0 < (p.1.1 : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) p.1.1; linarith
  have hN : 0 < (p.2.2 : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) p.2.2; linarith
  have h2π : 0 < 2 * π := mul_pos two_pos Real.pi_pos
  have hAA : 0 < 2 * π * ((p.2.1 : ℝ) + 1) * ((p.1.1 : ℝ) + 1) := mul_pos (mul_pos h2π hM) hQ
  have hB : 0 < 2 * π * ((p.2.2 : ℝ) + 1) * ((p.1.2 : ℝ) + x) := mul_pos (mul_pos h2π hN) hA
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = ((p.2.1 : ℝ) + 1) ^ a * ((p.2.2 : ℝ) + 1) ^ b := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by
    rw [hD]
    exact mul_nonneg (pow_nonneg hM.le _) (pow_nonneg hN.le _)
  obtain ⟨F, hF⟩ : ∃ F : ℝ,
      F = ((a + 2).factorial : ℝ) / (2 * π * ((p.2.1 : ℝ) + 1) * ((p.1.1 : ℝ) + 1)) ^ (a + 2) := ⟨_, rfl⟩
  have hg : IntegrableOn
      (fun u : ℝ => D * F * Real.exp (-(2 * π * ((p.2.2 : ℝ) + 1) * ((p.1.2 : ℝ) + x)) * u)) (Ioi 0) :=
    Integrable.const_mul (exp_neg_integrableOn_Ioi 0 hB) (D * F)
  refine hg.mono' (measurable_t1Psi a b x β p).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall (fun u hu => ?_))
  have hu0 : 0 < u := hu
  show ‖t1Psi a b x β p u‖ ≤ D * F * Real.exp (-(2 * π * ((p.2.2 : ℝ) + 1) * ((p.1.2 : ℝ) + x)) * u)
  have hform : t1Psi a b x β p u = (D * trigK (a + 1) (2 * π * ((p.2.1 : ℝ) + 1) * β))
      * (Real.exp (-(2 * π * ((p.2.1 : ℝ) + 1) * ((p.1.1 : ℝ) + 1) / u)) / u ^ (a + 2)
        * Real.exp (-(2 * π * ((p.2.2 : ℝ) + 1) * ((p.1.2 : ℝ) + x)) * u)) := by
    rw [hD, neg_mul]
    unfold t1Psi
    ring
  have hE2 : 0 < Real.exp (-(2 * π * ((p.2.2 : ℝ) + 1) * ((p.1.2 : ℝ) + x)) * u) := Real.exp_pos _
  have hE1 : 0 ≤ Real.exp (-(2 * π * ((p.2.1 : ℝ) + 1) * ((p.1.1 : ℝ) + 1) / u)) / u ^ (a + 2) :=
    div_nonneg (Real.exp_pos _).le (pow_nonneg hu0.le _)
  rw [hform, Real.norm_eq_abs, abs_mul (D * trigK (a + 1) (2 * π * ((p.2.1 : ℝ) + 1) * β)),
    abs_mul D, abs_of_nonneg hD0, abs_of_nonneg (mul_nonneg hE1 hE2.le)]
  have hT := abs_trigK_le (a + 1) (2 * π * ((p.2.1 : ℝ) + 1) * β)
  have hE : Real.exp (-(2 * π * ((p.2.1 : ℝ) + 1) * ((p.1.1 : ℝ) + 1) / u)) / u ^ (a + 2) ≤ F := by
    rw [hF]
    exact inv_pow_mul_exp_le (a + 2) hAA hu0
  have h1 := mul_le_mul_of_nonneg_left hT hD0
  have h2 := mul_le_mul_of_nonneg_right hE hE2.le
  calc D * |trigK (a + 1) (2 * π * ((p.2.1 : ℝ) + 1) * β)|
        * (Real.exp (-(2 * π * ((p.2.1 : ℝ) + 1) * ((p.1.1 : ℝ) + 1) / u)) / u ^ (a + 2)
          * Real.exp (-(2 * π * ((p.2.2 : ℝ) + 1) * ((p.1.2 : ℝ) + x)) * u))
      ≤ D * 1 * (F * Real.exp (-(2 * π * ((p.2.2 : ℝ) + 1) * ((p.1.2 : ℝ) + x)) * u)) :=
        mul_le_mul h1 h2 (mul_nonneg hE1 hE2.le) (by rw [mul_one]; exact hD0)
    _ = D * F * Real.exp (-(2 * π * ((p.2.2 : ℝ) + 1) * ((p.1.2 : ℝ) + x)) * u) := by ring

end Tower.C6
