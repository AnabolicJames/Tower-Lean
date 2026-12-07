import Mathlib
import Tower.C6.MstarLevel1

/-!
# The Gram rung, step 15 (part 1): the Lipschitz formula on the imaginary axis

With `aₙ = 2π(n+1)`, `axT m u n = Re(2 (u - i aₙ)^{-m})`, `axS m u = Σₙ axT m u n` and
`PhiS j u = Σ_{n ≥ 1} n^j e^{-nu}`:

* **`hasSum_axT_one`** (Mittag-Leffler for the cotangent at `x = iu/(2π)`): `Σₙ 2u/(u² + aₙ²) = 1/(e^u - 1) - 1/u + 1/2`;
* `hasDerivAt_axS`: `∂ᵤ axS m = -m axS (m+1)` (termwise, `|axT m u n| ≤ 2/aₙ^m`); `hasDerivAt_PhiS`: `∂ᵤ PhiS j = -PhiS (j+1)`;
* **`lipschitz_axis`**: `PhiS j u - j!/u^{j+1} (+ 1/2 if j = 0) = j! axS (j+1) u` for `u > 0` (induction on `j`);
* `abs_axS_le`: `|axS m u| ≤ 2 zr(m)/(2π)^m` for `m ≥ 2`.

So `ψ_k(u) = Σ n^{k-1} e^{-nu} - (k-1)!/u^k` is bounded on `(0, ∞)`: the input for `M*(lO_k α, 2)`.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

/-- `aₙ = 2π(n+1)`. -/
noncomputable def aN (n : ℕ) : ℝ := 2 * π * ((n : ℝ) + 1)

theorem aN_pos (n : ℕ) : 0 < aN n := by
  unfold aN
  positivity

/-- `axT m u n = Re(2 (u - i aₙ)^{-m})`. -/
noncomputable def axT (m : ℕ) (u : ℝ) (n : ℕ) : ℝ :=
  (2 * ((u : ℂ) - Complex.I * (aN n : ℂ)) ^ (-(m : ℤ))).re

/-- `axS m u = Σₙ Re(2 (u - i aₙ)^{-m})`. -/
noncomputable def axS (m : ℕ) (u : ℝ) : ℝ := ∑' n : ℕ, axT m u n

/-- `PhiS j u = Σ_{n ≥ 1} n^j e^{-nu}`. -/
noncomputable def PhiS (j : ℕ) (u : ℝ) : ℝ := ∑' n : ℕ, ((n : ℝ) + 1) ^ j * Real.exp (-(((n : ℝ) + 1) * u))

theorem axW_im (u : ℝ) (n : ℕ) : ((u : ℂ) - Complex.I * (aN n : ℂ)).im = -aN n := by
  simp

theorem axW_re (u : ℝ) (n : ℕ) : ((u : ℂ) - Complex.I * (aN n : ℂ)).re = u := by
  simp

theorem axW_ne (u : ℝ) (n : ℕ) : (u : ℂ) - Complex.I * (aN n : ℂ) ≠ 0 := by
  intro h
  have h1 := congrArg Complex.im h
  rw [axW_im, Complex.zero_im] at h1
  have := aN_pos n
  linarith

theorem norm_axW_ge (u : ℝ) (n : ℕ) : aN n ≤ ‖(u : ℂ) - Complex.I * (aN n : ℂ)‖ := by
  have h := Complex.abs_im_le_norm ((u : ℂ) - Complex.I * (aN n : ℂ))
  rw [axW_im, abs_neg, abs_of_pos (aN_pos n)] at h
  exact h

theorem abs_axT_le (m : ℕ) (u : ℝ) (n : ℕ) : |axT m u n| ≤ 2 / aN n ^ m := by
  unfold axT
  have hw := norm_axW_ge u n
  have ha := aN_pos n
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  calc |(2 * ((u : ℂ) - Complex.I * (aN n : ℂ)) ^ (-(m : ℤ))).re|
      ≤ ‖2 * ((u : ℂ) - Complex.I * (aN n : ℂ)) ^ (-(m : ℤ))‖ := Complex.abs_re_le_norm _
    _ = 2 / ‖(u : ℂ) - Complex.I * (aN n : ℂ)‖ ^ m := by
        rw [norm_mul, norm_zpow, zpow_neg, zpow_natCast, h2, div_eq_mul_inv]
    _ ≤ 2 / aN n ^ m := div_le_div_of_nonneg_left (by norm_num) (pow_pos ha m) (pow_le_pow_left₀ ha.le hw m)

theorem axT_one_eq (u : ℝ) (n : ℕ) : axT 1 u n = 2 * u / (u ^ 2 + aN n ^ 2) := by
  unfold axT
  have hz : (-((1 : ℕ) : ℤ)) = -1 := by norm_num
  rw [hz, zpow_neg_one]
  have h2 : ∀ z : ℂ, (2 * z).re = 2 * z.re := fun z => by simp
  have hns : Complex.normSq ((u : ℂ) - Complex.I * (aN n : ℂ)) = u ^ 2 + aN n ^ 2 := by
    rw [Complex.normSq_apply, axW_re, axW_im]
    ring
  rw [h2, Complex.inv_re, axW_re, hns]
  ring

theorem summable_two_div_aN_pow {k : ℕ} (hk : 2 ≤ k) : Summable (fun n : ℕ => 2 / aN n ^ k) := by
  refine ((summable_one_div_succ_pow hk).mul_left (2 / (2 * π) ^ k)).congr (fun n => ?_)
  have hpi : (0 : ℝ) < 2 * π := by positivity
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hp : aN n ^ k = (2 * π) ^ k * ((n : ℝ) + 1) ^ k := by
    unfold aN
    exact mul_pow (2 * π) ((n : ℝ) + 1) k
  rw [hp]
  ring

theorem hasSum_two_div_aN_pow {k : ℕ} (hk : 2 ≤ k) :
    HasSum (fun n : ℕ => 2 / aN n ^ k) (2 * zr k / (2 * π) ^ k) := by
  have h := ((summable_one_div_succ_pow hk).hasSum).mul_left (2 / (2 * π) ^ k)
  have e : 2 / (2 * π) ^ k * zr k = 2 * zr k / (2 * π) ^ k := by ring
  unfold zr at e
  rw [e] at h
  have e2 : (fun n : ℕ => 2 / aN n ^ k) = fun n : ℕ => 2 / (2 * π) ^ k * (1 / ((n : ℝ) + 1) ^ k) := by
    funext n
    have hpi : (0 : ℝ) < 2 * π := by positivity
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hp : aN n ^ k = (2 * π) ^ k * ((n : ℝ) + 1) ^ k := by
      unfold aN
      exact mul_pow (2 * π) ((n : ℝ) + 1) k
    rw [hp]
    ring
  rw [e2]
  exact h

/-! ### Derivatives of the lattice side -/

theorem hasDerivAt_axT {m : ℕ} (n : ℕ) (u : ℝ) :
    HasDerivAt (fun x => axT m x n) (-(m : ℝ) * axT (m + 1) u n) u := by
  have hne := axW_ne u n
  have h1 : HasDerivAt (fun w : ℂ => w - Complex.I * (aN n : ℂ)) 1 (u : ℂ) :=
    (hasDerivAt_id _).sub_const _
  have h2 := (hasDerivAt_zpow (-(m : ℤ)) ((u : ℂ) - Complex.I * (aN n : ℂ)) (Or.inl hne)).comp (u : ℂ) h1
  have h3 := (h2.const_mul 2).real_of_complex
  have h4 : HasDerivAt (fun x : ℝ => axT m x n)
      (2 * ((((-(m : ℤ)) : ℤ) : ℂ) * ((u : ℂ) - Complex.I * (aN n : ℂ)) ^ (-(m : ℤ) - 1) * 1)).re u := h3
  refine h4.congr_deriv ?_
  unfold axT
  have ez : (-((m + 1 : ℕ) : ℤ)) = -(m : ℤ) - 1 := by push_cast; ring
  rw [ez]
  have e : (2 * ((((-(m : ℤ)) : ℤ) : ℂ) * ((u : ℂ) - Complex.I * (aN n : ℂ)) ^ (-(m : ℤ) - 1) * 1))
      = ((-(m : ℝ) : ℝ) : ℂ) * (2 * ((u : ℂ) - Complex.I * (aN n : ℂ)) ^ (-(m : ℤ) - 1)) := by
    push_cast
    ring
  rw [e, Complex.re_ofReal_mul]

theorem summable_axT_zero {m : ℕ} (hm : 1 ≤ m) : Summable (fun n : ℕ => axT m 0 n) := by
  rcases Nat.lt_or_ge m 2 with h | h
  · have hm1 : m = 1 := by omega
    subst hm1
    have e : (fun n : ℕ => axT 1 0 n) = fun _ => 0 := by
      funext n
      rw [axT_one_eq]
      ring
    rw [e]
    exact summable_zero
  · refine Summable.of_norm_bounded (summable_two_div_aN_pow h) (fun n => ?_)
    rw [Real.norm_eq_abs]
    exact abs_axT_le m 0 n

theorem hasDerivAt_axS {m : ℕ} (hm : 1 ≤ m) (u : ℝ) :
    HasDerivAt (axS m) (-(m : ℝ) * axS (m + 1) u) u := by
  have hsum : Summable (fun n : ℕ => (m : ℝ) * (2 / aN n ^ (m + 1))) :=
    (summable_two_div_aN_pow (by omega : 2 ≤ m + 1)).mul_left _
  have h := hasDerivAt_tsum hsum (fun n y => hasDerivAt_axT (m := m) n y)
    (fun n y => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left (abs_axT_le (m + 1) y n) (Nat.cast_nonneg m))
    (summable_axT_zero hm) u
  rw [tsum_mul_left] at h
  exact h

/-! ### The `q`-series side -/

theorem summable_PhiS_term (j : ℕ) {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ j * Real.exp (-(((n : ℝ) + 1) * c))) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_pow_mul_exp_neg_nat_mul j hc)
  refine h.congr (fun n => ?_)
  push_cast
  ring_nf

theorem PhiS_zero {u : ℝ} (hu : 0 < u) : PhiS 0 u = 1 / (Real.exp u - 1) := by
  unfold PhiS
  have e : ∀ n : ℕ, ((n : ℝ) + 1) ^ 0 * Real.exp (-(((n : ℝ) + 1) * u)) = Real.exp (-u) * Real.exp (-u) ^ n := by
    intro n
    rw [pow_zero, one_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  have hlt : Real.exp (-u) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  rw [tsum_congr e, tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hlt]
  have h1 : 1 < Real.exp u := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr hu
  have h2 : Real.exp u - 1 ≠ 0 := by linarith
  have he : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
  have h4 : 1 - (Real.exp u)⁻¹ ≠ 0 := by
    have : (Real.exp u)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
    linarith
  rw [Real.exp_neg]
  first | (field_simp; done) | (field_simp; ring)

theorem hasDerivAt_PhiS (j : ℕ) {u : ℝ} (hu : 0 < u) : HasDerivAt (PhiS j) (-PhiS (j + 1) u) u := by
  have hu2 : 0 < u / 2 := half_pos hu
  have hb := summable_PhiS_term (j + 1) hu2
  have hd : ∀ (n : ℕ) (y : ℝ), y ∈ Ioi (u / 2) → HasDerivAt
      (fun y => ((n : ℝ) + 1) ^ j * Real.exp (-(((n : ℝ) + 1) * y)))
      (-(((n : ℝ) + 1) ^ (j + 1) * Real.exp (-(((n : ℝ) + 1) * y)))) y := by
    intro n y _
    have e : (fun y : ℝ => -(((n : ℝ) + 1) * y)) = fun y => y * (-((n : ℝ) + 1)) := by
      funext y
      ring
    have hl : HasDerivAt (fun y : ℝ => -(((n : ℝ) + 1) * y)) (-((n : ℝ) + 1)) y := by
      rw [e]
      exact hasDerivAt_mul_const _
    have h := (hl.exp).const_mul (((n : ℝ) + 1) ^ j)
    refine h.congr_deriv ?_
    rw [pow_succ]
    ring
  have hbd : ∀ (n : ℕ) (y : ℝ), y ∈ Ioi (u / 2) →
      ‖-(((n : ℝ) + 1) ^ (j + 1) * Real.exp (-(((n : ℝ) + 1) * y)))‖
        ≤ ((n : ℝ) + 1) ^ (j + 1) * Real.exp (-(((n : ℝ) + 1) * (u / 2))) := by
    intro n y hy
    have hy' : u / 2 < y := hy
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have : ((n : ℝ) + 1) * (u / 2) ≤ ((n : ℝ) + 1) * y := mul_le_mul_of_nonneg_left hy'.le hn.le
    linarith
  have hmem : u ∈ Ioi (u / 2) := by
    show u / 2 < u
    linarith
  have h := hasDerivAt_tsum_of_isPreconnected hb isOpen_Ioi isPreconnected_Ioi hd hbd hmem
    (summable_PhiS_term j hu) hmem
  rw [tsum_neg] at h
  exact h

/-! ### Mittag-Leffler on the imaginary axis -/

theorem div_mul_I_eq (A B : ℂ) (hB : B ≠ 0) : A / (B * Complex.I) = -(A / B) * Complex.I := by
  rw [div_eq_iff (mul_ne_zero hB Complex.I_ne_zero)]
  have e : -(A / B) * Complex.I * (B * Complex.I) = (A / B * B) * (-(Complex.I * Complex.I)) := by ring
  rw [e, Complex.I_mul_I, neg_neg, mul_one, div_mul_cancel₀ A hB]

theorem cosh_div_sinh_half {u : ℝ} (hu : 0 < u) :
    Real.cosh (u / 2) / Real.sinh (u / 2) = 2 * (1 / (Real.exp u - 1)) + 1 := by
  rw [Real.cosh_eq, Real.sinh_eq]
  have hp := Real.exp_pos (u / 2)
  have e1 : Real.exp (u / 2) * Real.exp (u / 2) = Real.exp u := by
    rw [← Real.exp_add]
    congr 1
    ring
  have e2 : Real.exp (-(u / 2)) * Real.exp (u / 2) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h1 : 1 < Real.exp u := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr hu
  have h2 : Real.exp u - 1 ≠ 0 := by linarith
  have hq : 1 < Real.exp (u / 2) := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hm : Real.exp (-(u / 2)) = (Real.exp (u / 2))⁻¹ := by
    rw [Real.exp_neg]
  have h3 : Real.exp (u / 2) - Real.exp (-(u / 2)) ≠ 0 := by
    rw [hm]
    have : (Real.exp (u / 2))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
    linarith
  rw [← e1]
  rw [hm]
  have hp' : Real.exp (u / 2) ≠ 0 := hp.ne'
  have h4 : Real.exp (u / 2) * Real.exp (u / 2) - 1 ≠ 0 := by rw [e1]; exact h2
  have h4' : Real.exp (u / 2) ^ 2 - 1 ≠ 0 := by rw [sq, e1]; exact h2
  have h5 : Real.exp (u / 2) - (Real.exp (u / 2))⁻¹ ≠ 0 := by rw [← hm]; exact h3
  have h6 : Real.exp (u / 2) * Real.exp (u / 2) + 1 ≠ 0 := by positivity
  rw [div_div_div_cancel_right₀ (two_ne_zero : (2 : ℝ) ≠ 0)]
  rw [div_eq_iff h5]
  field_simp
  ring

/-- **Mittag-Leffler on the imaginary axis.** -/
theorem hasSum_axT_one {u : ℝ} (hu : 0 < u) :
    HasSum (fun n : ℕ => axT 1 u n) (1 / (Real.exp u - 1) - 1 / u + 1 / 2) := by
  have hpi : 0 < π := Real.pi_pos
  have hv : 0 < u / (2 * π) := by positivity
  obtain ⟨x, hx⟩ : ∃ x : ℂ, x = ((u / (2 * π) : ℝ) : ℂ) * Complex.I := ⟨_, rfl⟩
  have hz : x ∈ Complex.integerComplement := by
    rw [Complex.mem_integerComplement_iff]
    rintro ⟨k, hk⟩
    have h2 : ((k : ℂ)).im = x.im := by rw [hk]
    rw [hx, Complex.intCast_im, Complex.mul_I_im, Complex.ofReal_re] at h2
    linarith
  have hc : HasSum (fun n : ℕ => cotTerm x n) (π * Complex.cot (π * x) - 1 / x) :=
    (Summable.hasSum_iff_tendsto_nat (summable_cotTerm hz)).mpr (tendsto_logDeriv_euler_cot_sub hz)
  -- the terms
  have hterm : ∀ n : ℕ, cotTerm x n = (-(2 * π) * Complex.I) * ((axT 1 u n : ℝ) : ℂ) := by
    intro n
    have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hprod : (x + ((n : ℂ) + 1)) * (x - ((n : ℂ) + 1))
        = ((-((u / (2 * π)) ^ 2 + ((n : ℝ) + 1) ^ 2) : ℝ) : ℂ) := by
      rw [hx]
      push_cast
      linear_combination ((u : ℂ) / (2 * (π : ℂ))) ^ 2 * Complex.I_sq
    have hreal : 2 * (u / (2 * π)) * (1 / (-((u / (2 * π)) ^ 2 + ((n : ℝ) + 1) ^ 2)))
        = -(2 * π) * axT 1 u n := by
      rw [axT_one_eq]
      unfold aN
      have h1 : (u / (2 * π)) ^ 2 + ((n : ℝ) + 1) ^ 2 ≠ 0 := by positivity
      have h2 : u ^ 2 + (2 * π * ((n : ℝ) + 1)) ^ 2 ≠ 0 := by positivity
      first | (field_simp; done) | (field_simp; ring)
    rw [cotTerm_identity hz n, hprod, hx]
    calc 2 * (((u / (2 * π) : ℝ) : ℂ) * Complex.I) * (1 / (((-((u / (2 * π)) ^ 2 + ((n : ℝ) + 1) ^ 2) : ℝ) : ℂ)))
        = ((2 * (u / (2 * π)) * (1 / (-((u / (2 * π)) ^ 2 + ((n : ℝ) + 1) ^ 2))) : ℝ) : ℂ) * Complex.I := by
          push_cast
          ring
      _ = (-(2 * π) * Complex.I) * ((axT 1 u n : ℝ) : ℂ) := by
          rw [hreal]
          push_cast
          ring
  -- the limit
  have hlim : π * Complex.cot (π * x) - 1 / x
      = (-(2 * π) * Complex.I) * (((1 / (Real.exp u - 1) - 1 / u + 1 / 2 : ℝ)) : ℂ) := by
    have hpx : (π : ℂ) * x = ((u / 2 : ℝ) : ℂ) * Complex.I := by
      rw [hx]
      have hpc : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi.ne'
      push_cast
      first | (field_simp; done) | (field_simp; ring)
    have hS : Real.sinh (u / 2) ≠ 0 := (Real.sinh_pos_iff.mpr (by linarith)).ne'
    have hSc : ((Real.sinh (u / 2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hS
    have hvc : ((u / (2 * π) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
    rw [hpx, Complex.cot_eq_cos_div_sin, Complex.cos_mul_I, Complex.sin_mul_I, ← Complex.ofReal_cosh,
      ← Complex.ofReal_sinh, hx, div_mul_I_eq _ _ hSc, div_mul_I_eq _ _ hvc]
    have hr : -(π * (Real.cosh (u / 2) / Real.sinh (u / 2))) + 1 / (u / (2 * π))
        = -(2 * π) * (1 / (Real.exp u - 1) - 1 / u + 1 / 2) := by
      rw [cosh_div_sinh_half hu]
      have hu0 : u ≠ 0 := hu.ne'
      have he1 : 1 < Real.exp u := by
        rw [← Real.exp_zero]
        exact Real.exp_lt_exp.mpr hu
      have he2 : Real.exp u - 1 ≠ 0 := by linarith
      field_simp
      ring
    calc (π : ℂ) * (-(((Real.cosh (u / 2) : ℝ) : ℂ) / ((Real.sinh (u / 2) : ℝ) : ℂ)) * Complex.I)
          - -(1 / ((u / (2 * π) : ℝ) : ℂ)) * Complex.I
        = ((-(π * (Real.cosh (u / 2) / Real.sinh (u / 2))) + 1 / (u / (2 * π)) : ℝ) : ℂ) * Complex.I := by
          push_cast
          ring
      _ = (-(2 * π) * Complex.I) * (((1 / (Real.exp u - 1) - 1 / u + 1 / 2 : ℝ)) : ℂ) := by
          rw [hr]
          push_cast
          ring
  -- divide by `-2πi`
  have hc0 : (-(2 * π) * Complex.I : ℂ) ≠ 0 := by
    apply mul_ne_zero _ Complex.I_ne_zero
    have : (2 * π : ℂ) ≠ 0 := by
      have h := Complex.ofReal_ne_zero.mpr (by positivity : (2 * π : ℝ) ≠ 0)
      push_cast at h
      exact h
    exact neg_ne_zero.mpr this
  have h1 : HasSum (fun n : ℕ => (-(2 * π) * Complex.I) * ((axT 1 u n : ℝ) : ℂ))
      ((-(2 * π) * Complex.I) * (((1 / (Real.exp u - 1) - 1 / u + 1 / 2 : ℝ)) : ℂ)) := by
    rw [← hlim]
    have e : (fun n : ℕ => (-(2 * π) * Complex.I) * ((axT 1 u n : ℝ) : ℂ)) = fun n => cotTerm x n := by
      funext n
      exact (hterm n).symm
    rw [e]
    exact hc
  have h3 := h1.mul_left ((-(2 * π) * Complex.I)⁻¹)
  have h2 : HasSum (fun n : ℕ => ((axT 1 u n : ℝ) : ℂ)) (((1 / (Real.exp u - 1) - 1 / u + 1 / 2 : ℝ)) : ℂ) := by
    convert h3 using 1
    · funext n
      show ((axT 1 u n : ℝ) : ℂ) = (-(2 * π) * Complex.I)⁻¹ * ((-(2 * π) * Complex.I) * ((axT 1 u n : ℝ) : ℂ))
      rw [← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
    · rw [← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
  exact Complex.hasSum_ofReal.mp h2

/-! ### The Lipschitz relation -/

theorem hasDerivAt_factorial_div_pow (j : ℕ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun v : ℝ => (j.factorial : ℝ) * (v ^ (j + 1))⁻¹) (-(((j + 1).factorial : ℝ) * (u ^ (j + 1 + 1))⁻¹)) u := by
  have hne : u ^ (j + 1) ≠ 0 := pow_ne_zero _ hu.ne'
  have h := ((hasDerivAt_pow (j + 1) u).inv hne).const_mul (j.factorial : ℝ)
  refine h.congr_deriv ?_
  rw [Nat.add_sub_cancel, Nat.factorial_succ]
  have hu0 : u ≠ 0 := hu.ne'
  push_cast
  field_simp
  ring

/-- **The Lipschitz formula on the imaginary axis.** -/
theorem lipschitz_axis (j : ℕ) {u : ℝ} (hu : 0 < u) :
    PhiS j u - (j.factorial : ℝ) / u ^ (j + 1) + (if j = 0 then 1 / 2 else 0)
      = (j.factorial : ℝ) * axS (j + 1) u := by
  induction j generalizing u with
  | zero =>
    have h := (hasSum_axT_one hu).tsum_eq
    rw [PhiS_zero hu]
    show 1 / (Real.exp u - 1) - ((Nat.factorial 0 : ℕ) : ℝ) / u ^ (0 + 1) + (if (0 : ℕ) = 0 then (1 : ℝ) / 2 else 0)
      = ((Nat.factorial 0 : ℕ) : ℝ) * ∑' n : ℕ, axT 1 u n
    rw [h, Nat.factorial_zero, Nat.cast_one, if_pos (rfl : (0 : ℕ) = 0), zero_add, pow_one]
    ring
  | succ j ih =>
    rw [if_neg (Nat.succ_ne_zero j)]
    -- the two sides of `ih` as functions
    have hL : HasDerivAt (fun v : ℝ => PhiS j v - (j.factorial : ℝ) * (v ^ (j + 1))⁻¹ + (if j = 0 then 1 / 2 else 0))
        (-PhiS (j + 1) u - -(((j + 1).factorial : ℝ) * (u ^ (j + 1 + 1))⁻¹)) u :=
      ((hasDerivAt_PhiS j hu).sub (hasDerivAt_factorial_div_pow j hu)).add_const _
    have hR : HasDerivAt (fun v : ℝ => (j.factorial : ℝ) * axS (j + 1) v)
        ((j.factorial : ℝ) * (-((j + 1 : ℕ) : ℝ) * axS (j + 1 + 1) u)) u :=
      (hasDerivAt_axS (by omega : 1 ≤ j + 1) u).const_mul _
    have heq : (fun v : ℝ => (j.factorial : ℝ) * axS (j + 1) v)
        =ᶠ[𝓝 u] fun v : ℝ => PhiS j v - (j.factorial : ℝ) * (v ^ (j + 1))⁻¹ + (if j = 0 then 1 / 2 else 0) := by
      filter_upwards [Ioi_mem_nhds hu] with v hv
      have h := ih (u := v) hv
      rw [div_eq_mul_inv] at h
      exact h.symm
    have hu' := hL.unique (hR.congr_of_eventuallyEq heq.symm)
    rw [Nat.factorial_succ] at hu' ⊢
    push_cast at hu' ⊢
    linear_combination -hu'

/-- `|axS m u| ≤ 2 zr(m)/(2π)^m` for `m ≥ 2`. -/
theorem abs_axS_le {m : ℕ} (hm : 2 ≤ m) (u : ℝ) : |axS m u| ≤ 2 * zr m / (2 * π) ^ m := by
  have h := tsum_of_norm_bounded (f := fun n : ℕ => axT m u n) (hasSum_two_div_aN_pow hm) (fun n => by
    rw [Real.norm_eq_abs]
    exact abs_axT_le m u n)
  rw [Real.norm_eq_abs] at h
  exact h

end Tower.C6
