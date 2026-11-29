import Mathlib
import Tower.C6.RegInt

/-!
# The Gram rung, step G5 (part 2): products and the regularised words

Functions with pure-power expansions at both ends (`IsPP`) form an algebra (`IsPP.add`, `IsPP.const_mul`,
**`IsPP.mul`**).  A *letter* is such a function whose expansion at `0` has no constant and no `1/y` term
(`IsLetter`); a letter times any `IsPP` function is again a letter, and the regularised primitive of a letter is
`IsPP`.  The regularised words, with the first letter at the smallest variable, are
`RI₁ f = CT₀(rp f)`, `RI₂ f g = CT₀(rp(f · rp g))`, `RI₃ f g h = CT₀(rp(f · rp(g · rp h)))`;
they are multilinear in their letters (`RI3_add_left`, …, `RI2_const_mul_right`) and depend only on the letters on
`(0, ∞)` (`RI3_congr`, `RI2_congr`).  With `dτ = i dy`, Brunault–Zudilin's `Λ(E₁, E₂, E₃)` is `-i RI₃` of the letters
`y ↦ E_j(iy)`.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

/-! ### The algebra of functions with pure-power expansions -/

theorem IsPP.add {f g : ℝ → ℝ} {A B A' B' : Polynomial ℝ} (hf : IsPP f A B) (hg : IsPP g A' B') :
    IsPP (fun y => f y + g y) (A + A') (B + B') := by
  obtain ⟨hcf, K, κ, hK, hκ, h0, hinf⟩ := hf
  obtain ⟨hcg, K', κ', hK', hκ', h0', hinf'⟩ := hg
  refine ⟨hcf.add hcg, K + K', min κ κ', by positivity, lt_min hκ hκ', fun y hy hy1 => ?_, fun y hy => ?_⟩
  · have e1 : Real.exp (-(κ / y)) ≤ Real.exp (-(min κ κ' / y)) :=
      Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right (min_le_left _ _) hy.le))
    have e2 : Real.exp (-(κ' / y)) ≤ Real.exp (-(min κ κ' / y)) :=
      Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right (min_le_right _ _) hy.le))
    have h1 := (h0 y hy hy1).trans (mul_le_mul_of_nonneg_left e1 hK)
    have h2 := (h0' y hy hy1).trans (mul_le_mul_of_nonneg_left e2 hK')
    have e : f y + g y - (A + A').eval y⁻¹ = (f y - A.eval y⁻¹) + (g y - A'.eval y⁻¹) := by
      rw [Polynomial.eval_add]
      ring
    show |f y + g y - (A + A').eval y⁻¹| ≤ (K + K') * Real.exp (-(min κ κ' / y))
    rw [e]
    have h3 := abs_add_le (f y - A.eval y⁻¹) (g y - A'.eval y⁻¹)
    have h4 : (K + K') * Real.exp (-(min κ κ' / y))
        = K * Real.exp (-(min κ κ' / y)) + K' * Real.exp (-(min κ κ' / y)) := by ring
    linarith
  · have hy0 : (0 : ℝ) ≤ y := by linarith
    have e1 : Real.exp (-(κ * y)) ≤ Real.exp (-(min κ κ' * y)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hy0))
    have e2 : Real.exp (-(κ' * y)) ≤ Real.exp (-(min κ κ' * y)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) hy0))
    have h1 := (hinf y hy).trans (mul_le_mul_of_nonneg_left e1 hK)
    have h2 := (hinf' y hy).trans (mul_le_mul_of_nonneg_left e2 hK')
    have e : f y + g y - (B + B').eval y = (f y - B.eval y) + (g y - B'.eval y) := by
      rw [Polynomial.eval_add]
      ring
    show |f y + g y - (B + B').eval y| ≤ (K + K') * Real.exp (-(min κ κ' * y))
    rw [e]
    have h3 := abs_add_le (f y - B.eval y) (g y - B'.eval y)
    have h4 : (K + K') * Real.exp (-(min κ κ' * y))
        = K * Real.exp (-(min κ κ' * y)) + K' * Real.exp (-(min κ κ' * y)) := by ring
    linarith

theorem IsPP.const_mul {f : ℝ → ℝ} {A B : Polynomial ℝ} (hf : IsPP f A B) (a : ℝ) :
    IsPP (fun y => a * f y) (Polynomial.C a * A) (Polynomial.C a * B) := by
  obtain ⟨hc, K, κ, hK, hκ, h0, hinf⟩ := hf
  refine ⟨continuousOn_const.mul hc, |a| * K, κ, by positivity, hκ, fun y hy hy1 => ?_, fun y hy => ?_⟩
  · have e : a * f y - (Polynomial.C a * A).eval y⁻¹ = a * (f y - A.eval y⁻¹) := by
      rw [Polynomial.eval_mul, Polynomial.eval_C]
      ring
    show |a * f y - (Polynomial.C a * A).eval y⁻¹| ≤ |a| * K * Real.exp (-(κ / y))
    rw [e, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h0 y hy hy1) (abs_nonneg a)
  · have e : a * f y - (Polynomial.C a * B).eval y = a * (f y - B.eval y) := by
      rw [Polynomial.eval_mul, Polynomial.eval_C]
      ring
    show |a * f y - (Polynomial.C a * B).eval y| ≤ |a| * K * Real.exp (-(κ * y))
    rw [e, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hinf y hy) (abs_nonneg a)

theorem IsPP.congr {f g : ℝ → ℝ} {A B : Polynomial ℝ} (hf : IsPP f A B) (h : ∀ y, 0 < y → f y = g y) :
    IsPP g A B := by
  obtain ⟨hc, K, κ, hK, hκ, h0, hinf⟩ := hf
  refine ⟨hc.congr (fun y hy => (h y hy).symm), K, κ, hK, hκ, fun y hy hy1 => ?_, fun y hy => ?_⟩
  · rw [← h y hy]
    exact h0 y hy hy1
  · rw [← h y (by linarith)]
    exact hinf y hy

theorem isPP_zero : IsPP (fun _ => 0) 0 0 := by
  refine ⟨continuousOn_const, 0, 1, le_refl 0, one_pos, fun y _ _ => ?_, fun y _ => ?_⟩ <;> simp

/-- Growth at infinity: `|f(y)| ≤ M y^N` on `[1, ∞)`. -/
theorem IsPP.bound_top {f : ℝ → ℝ} {A B : Polynomial ℝ} (hf : IsPP f A B) :
    ∃ M, 0 ≤ M ∧ ∀ y : ℝ, 1 ≤ y → |f y| ≤ M * y ^ B.natDegree := by
  obtain ⟨-, K, κ, hK, hκ, -, hinf⟩ := hf
  obtain ⟨KB, hKB, hB⟩ := poly_bound B
  refine ⟨KB + K, by positivity, fun y hy => ?_⟩
  have h1 := hinf y hy
  have h2 := hB y hy
  have hpow : 1 ≤ y ^ B.natDegree := one_le_pow₀ hy
  have he : Real.exp (-(κ * y)) ≤ 1 := Real.exp_le_one_iff.mpr (by
    have := mul_pos hκ (by linarith : (0 : ℝ) < y)
    linarith)
  have h3 : K * Real.exp (-(κ * y)) ≤ K * y ^ B.natDegree := mul_le_mul_of_nonneg_left (he.trans hpow) hK
  have h4 := abs_sub_abs_le_abs_sub (f y) (B.eval y)
  have h5 : (KB + K) * y ^ B.natDegree = KB * y ^ B.natDegree + K * y ^ B.natDegree := by ring
  linarith

/-- Growth at zero: `|f(y)| ≤ M (1/y)^N` on `(0, 1]`. -/
theorem IsPP.bound_zero {f : ℝ → ℝ} {A B : Polynomial ℝ} (hf : IsPP f A B) :
    ∃ M, 0 ≤ M ∧ ∀ y : ℝ, 0 < y → y ≤ 1 → |f y| ≤ M * y⁻¹ ^ A.natDegree := by
  obtain ⟨-, K, κ, hK, hκ, h0, -⟩ := hf
  obtain ⟨KA, hKA, hA⟩ := poly_bound A
  refine ⟨KA + K, by positivity, fun y hy hy1 => ?_⟩
  have hu : 1 ≤ y⁻¹ := (one_le_inv₀ hy).mpr hy1
  have h1 := h0 y hy hy1
  have h2 := hA y⁻¹ hu
  have hpow : 1 ≤ y⁻¹ ^ A.natDegree := one_le_pow₀ hu
  have he : Real.exp (-(κ / y)) ≤ 1 := Real.exp_le_one_iff.mpr (by
    have := div_pos hκ hy
    linarith)
  have h3 : K * Real.exp (-(κ / y)) ≤ K * y⁻¹ ^ A.natDegree := mul_le_mul_of_nonneg_left (he.trans hpow) hK
  have h4 := abs_sub_abs_le_abs_sub (f y) (A.eval y⁻¹)
  have h5 : (KA + K) * y⁻¹ ^ A.natDegree = KA * y⁻¹ ^ A.natDegree + K * y⁻¹ ^ A.natDegree := by ring
  linarith

/-- The remainder of a product: `|ab - PQ| ≤ |a - P||b| + |P||b - Q|`, with exponential remainders and polynomial
growth in a variable `u ≥ 1`. -/
theorem prod_rem_bound {a b P Q K K' Mb MP κ κ' u : ℝ} (N : ℕ) (hu : 1 ≤ u) (hK : 0 ≤ K) (hK' : 0 ≤ K')
    (hMb : 0 ≤ Mb) (hMP : 0 ≤ MP) (hκ : 0 < κ) (hκ' : 0 < κ')
    (ha : |a - P| ≤ K * Real.exp (-(κ * u))) (hb : |b - Q| ≤ K' * Real.exp (-(κ' * u)))
    (hbM : |b| ≤ Mb * u ^ N) (hPM : |P| ≤ MP * u ^ N) :
    |a * b - P * Q| ≤ (K * Mb + MP * K') * ((2 / min κ κ') ^ N * N.factorial
      * Real.exp (-(min κ κ' / 2 * u))) := by
  have hm0 : 0 < min κ κ' := lt_min hκ hκ'
  have hu0 : 0 ≤ u := by linarith
  have e1 : Real.exp (-(κ * u)) ≤ Real.exp (-(min κ κ' * u)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hu0))
  have e2 : Real.exp (-(κ' * u)) ≤ Real.exp (-(min κ κ' * u)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) hu0))
  have hE := (Real.exp_pos (-(min κ κ' * u))).le
  have hUN : 0 ≤ u ^ N := by positivity
  have h1 : |a * b - P * Q| ≤ |a - P| * |b| + |P| * |b - Q| := by
    have e : a * b - P * Q = (a - P) * b + P * (b - Q) := by ring
    rw [e, ← abs_mul, ← abs_mul]
    exact abs_add_le _ _
  have h2 : |a - P| * |b| ≤ K * Real.exp (-(min κ κ' * u)) * (Mb * u ^ N) :=
    mul_le_mul (ha.trans (mul_le_mul_of_nonneg_left e1 hK)) hbM (abs_nonneg _) (mul_nonneg hK hE)
  have h3 : |P| * |b - Q| ≤ (MP * u ^ N) * (K' * Real.exp (-(min κ κ' * u))) :=
    mul_le_mul hPM (hb.trans (mul_le_mul_of_nonneg_left e2 hK')) (abs_nonneg _) (mul_nonneg hMP hUN)
  have h4 : K * Real.exp (-(min κ κ' * u)) * (Mb * u ^ N) + (MP * u ^ N) * (K' * Real.exp (-(min κ κ' * u)))
      = (K * Mb + MP * K') * (u ^ N * Real.exp (-(min κ κ' * u))) := by ring
  have h5 : (K * Mb + MP * K') * (u ^ N * Real.exp (-(min κ κ' * u)))
      ≤ (K * Mb + MP * K') * ((2 / min κ κ') ^ N * N.factorial * Real.exp (-(min κ κ' / 2 * u))) :=
    mul_le_mul_of_nonneg_left (pow_mul_exp_neg_le N hm0 hu0) (by positivity)
  linarith

theorem IsPP.mul {f g : ℝ → ℝ} {A B A' B' : Polynomial ℝ} (hf : IsPP f A B) (hg : IsPP g A' B') :
    IsPP (fun y => f y * g y) (A * A') (B * B') := by
  obtain ⟨Mg, hMg, hgtop⟩ := hg.bound_top
  obtain ⟨Mg0, hMg0, hgzero⟩ := hg.bound_zero
  obtain ⟨KB, hKB, hB⟩ := poly_bound B
  obtain ⟨KA, hKA, hA⟩ := poly_bound A
  obtain ⟨hcf, K, κ, hK, hκ, h0, hinf⟩ := hf
  obtain ⟨hcg, K', κ', hK', hκ', h0', hinf'⟩ := hg
  set N := B.natDegree + B'.natDegree with hN
  set N0 := A.natDegree + A'.natDegree with hN0
  set C1 := (K * Mg + KB * K') * ((2 / min κ κ') ^ N * N.factorial) with hC1
  set C0 := (K * Mg0 + KA * K') * ((2 / min κ κ') ^ N0 * N0.factorial) with hC0
  have hm0 : 0 < min κ κ' := lt_min hκ hκ'
  have hC1n : 0 ≤ C1 := by positivity
  have hC0n : 0 ≤ C0 := by positivity
  refine ⟨hcf.mul hcg, C1 + C0, min κ κ' / 2, add_nonneg hC1n hC0n, half_pos hm0, fun y hy hy1 => ?_,
    fun y hy => ?_⟩
  · have hu : 1 ≤ y⁻¹ := (one_le_inv₀ hy).mpr hy1
    have hdiv : ∀ c : ℝ, c / y = c * y⁻¹ := fun c => div_eq_mul_inv c y
    have ha : |f y - A.eval y⁻¹| ≤ K * Real.exp (-(κ * y⁻¹)) := by
      rw [← hdiv]
      exact h0 y hy hy1
    have hb : |g y - A'.eval y⁻¹| ≤ K' * Real.exp (-(κ' * y⁻¹)) := by
      rw [← hdiv]
      exact h0' y hy hy1
    have hbM : |g y| ≤ Mg0 * y⁻¹ ^ N0 :=
      (hgzero y hy hy1).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu (by omega)) hMg0)
    have hPM : |A.eval y⁻¹| ≤ KA * y⁻¹ ^ N0 :=
      (hA y⁻¹ hu).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu (by omega)) hKA)
    have key := prod_rem_bound N0 hu hK hK' hMg0 hKA hκ hκ' ha hb hbM hPM
    show |f y * g y - (A * A').eval y⁻¹| ≤ (C1 + C0) * Real.exp (-(min κ κ' / 2 / y))
    rw [Polynomial.eval_mul, hdiv]
    have hE := (Real.exp_pos (-(min κ κ' / 2 * y⁻¹))).le
    have h6 : (K * Mg0 + KA * K') * ((2 / min κ κ') ^ N0 * N0.factorial * Real.exp (-(min κ κ' / 2 * y⁻¹)))
        = C0 * Real.exp (-(min κ κ' / 2 * y⁻¹)) := by
      rw [hC0]
      ring
    have h7 : (C1 + C0) * Real.exp (-(min κ κ' / 2 * y⁻¹))
        = C1 * Real.exp (-(min κ κ' / 2 * y⁻¹)) + C0 * Real.exp (-(min κ κ' / 2 * y⁻¹)) := by ring
    have h8 : 0 ≤ C1 * Real.exp (-(min κ κ' / 2 * y⁻¹)) := mul_nonneg hC1n hE
    linarith
  · have hbM : |g y| ≤ Mg * y ^ N :=
      (hgtop y hy).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy (by omega)) hMg)
    have hPM : |B.eval y| ≤ KB * y ^ N :=
      (hB y hy).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy (by omega)) hKB)
    have key := prod_rem_bound N hy hK hK' hMg hKB hκ hκ' (hinf y hy) (hinf' y hy) hbM hPM
    show |f y * g y - (B * B').eval y| ≤ (C1 + C0) * Real.exp (-(min κ κ' / 2 * y))
    rw [Polynomial.eval_mul]
    have hE := (Real.exp_pos (-(min κ κ' / 2 * y))).le
    have h6 : (K * Mg + KB * K') * ((2 / min κ κ') ^ N * N.factorial * Real.exp (-(min κ κ' / 2 * y)))
        = C1 * Real.exp (-(min κ κ' / 2 * y)) := by
      rw [hC1]
      ring
    have h7 : (C1 + C0) * Real.exp (-(min κ κ' / 2 * y))
        = C1 * Real.exp (-(min κ κ' / 2 * y)) + C0 * Real.exp (-(min κ κ' / 2 * y)) := by ring
    have h8 : 0 ≤ C0 * Real.exp (-(min κ κ' / 2 * y)) := mul_nonneg hC0n hE
    linarith

/-! ### Letters -/

/-- `f` has pure-power expansions at both ends. -/
def HasPP (f : ℝ → ℝ) : Prop := ∃ A B : Polynomial ℝ, IsPP f A B

/-- A letter: pure-power expansions, without constant and without `1/y` term at `0`. -/
def IsLetter (f : ℝ → ℝ) : Prop :=
  ∃ A B : Polynomial ℝ, IsPP f A B ∧ A.coeff 0 = 0 ∧ A.coeff 1 = 0

theorem IsLetter.hasPP {f : ℝ → ℝ} (hf : IsLetter f) : HasPP f := by
  obtain ⟨A, B, h, -, -⟩ := hf
  exact ⟨A, B, h⟩

theorem IsLetter.hasPP_rp {f : ℝ → ℝ} (hf : IsLetter f) : HasPP (rp f) := by
  obtain ⟨A, B, h, h0, h1⟩ := hf
  exact ⟨_, _, h.isPP_rp h0 h1⟩

theorem HasPP.hasCTzero {f : ℝ → ℝ} (hf : HasPP f) : ∃ c, HasCTzero f c := by
  obtain ⟨A, B, h⟩ := hf
  exact ⟨_, h.hasCTzero⟩

theorem HasPP.rp_add {f g : ℝ → ℝ} (hf : HasPP f) (hg : HasPP g) {y : ℝ} (hy : 0 < y) :
    rp (fun t => f t + g t) y = rp f y + rp g y := by
  obtain ⟨A, B, h⟩ := hf
  obtain ⟨A', B', h'⟩ := hg
  exact h.rp_add h' hy

theorem HasPP.rp_const_mul {f : ℝ → ℝ} (hf : HasPP f) (a : ℝ) {y : ℝ} (hy : 0 < y) :
    rp (fun t => a * f t) y = a * rp f y := by
  obtain ⟨A, B, h⟩ := hf
  exact h.rp_const_mul a hy

theorem IsLetter.mul {f g : ℝ → ℝ} (hf : IsLetter f) (hg : HasPP g) : IsLetter (fun y => f y * g y) := by
  obtain ⟨A, B, h, h0, h1⟩ := hf
  obtain ⟨A', B', h'⟩ := hg
  have hdvd : Polynomial.X ^ 2 ∣ A := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    interval_cases d
    · exact h0
    · exact h1
  have hdvd' : Polynomial.X ^ 2 ∣ A * A' := dvd_mul_of_dvd_left hdvd A'
  rw [Polynomial.X_pow_dvd_iff] at hdvd'
  exact ⟨A * A', B * B', h.mul h', hdvd' 0 (by norm_num), hdvd' 1 (by norm_num)⟩

theorem IsLetter.add {f g : ℝ → ℝ} (hf : IsLetter f) (hg : IsLetter g) : IsLetter (fun y => f y + g y) := by
  obtain ⟨A, B, h, h0, h1⟩ := hf
  obtain ⟨A', B', h', h0', h1'⟩ := hg
  exact ⟨A + A', B + B', h.add h', by rw [Polynomial.coeff_add, h0, h0', add_zero],
    by rw [Polynomial.coeff_add, h1, h1', add_zero]⟩

theorem IsLetter.const_mul {f : ℝ → ℝ} (hf : IsLetter f) (a : ℝ) : IsLetter (fun y => a * f y) := by
  obtain ⟨A, B, h, h0, h1⟩ := hf
  exact ⟨_, _, h.const_mul a, by rw [Polynomial.coeff_C_mul, h0, mul_zero],
    by rw [Polynomial.coeff_C_mul, h1, mul_zero]⟩

theorem IsLetter.congr {f g : ℝ → ℝ} (hf : IsLetter f) (h : ∀ y, 0 < y → f y = g y) : IsLetter g := by
  obtain ⟨A, B, hPP, h0, h1⟩ := hf
  exact ⟨A, B, hPP.congr h, h0, h1⟩

theorem CTzero_add' {F G : ℝ → ℝ} (hF : ∃ c, HasCTzero F c) (hG : ∃ c, HasCTzero G c) :
    CTzero (fun y => F y + G y) = CTzero F + CTzero G := by
  obtain ⟨c, hc⟩ := hF
  obtain ⟨d, hd⟩ := hG
  rw [CTzero_eq (hc.add hd), CTzero_eq hc, CTzero_eq hd]

theorem CTzero_const_mul' {F : ℝ → ℝ} (hF : ∃ c, HasCTzero F c) (a : ℝ) :
    CTzero (fun y => a * F y) = a * CTzero F := by
  obtain ⟨c, hc⟩ := hF
  rw [CTzero_eq (hc.const_mul a), CTzero_eq hc]

/-! ### Regularised words -/

/-- `Reg ∫_{0 < y < ∞} f`. -/
noncomputable def RI1 (f : ℝ → ℝ) : ℝ := CTzero (rp f)

/-- `Reg ∫_{0 < y₁ < y₂ < ∞} f(y₁) g(y₂)`. -/
noncomputable def RI2 (f g : ℝ → ℝ) : ℝ := CTzero (rp (fun y => f y * rp g y))

/-- `Reg ∫_{0 < y₁ < y₂ < y₃ < ∞} f(y₁) g(y₂) h(y₃)`. -/
noncomputable def RI3 (f g h : ℝ → ℝ) : ℝ := CTzero (rp (fun y => f y * rp (fun z => g z * rp h z) y))

theorem RI1_eq {f : ℝ → ℝ} {A B : Polynomial ℝ} (hf : IsPP f A B) (hA0 : A.coeff 0 = 0)
    (hA1 : A.coeff 1 = 0) : RI1 f = czero f A B := by
  have h := (hf.isPP_rp hA0 hA1).hasCTzero
  rw [RI1, CTzero_eq h, Polynomial.coeff_add, intA_coeff_zero, Polynomial.coeff_C_zero, zero_add]

theorem RI3_congr {f g h f' g' h' : ℝ → ℝ} (hf : ∀ y, 0 < y → f y = f' y) (hg : ∀ y, 0 < y → g y = g' y)
    (hh : ∀ y, 0 < y → h y = h' y) : RI3 f g h = RI3 f' g' h' := by
  have hin : ∀ t, 0 < t → rp (fun z => g z * rp h z) t = rp (fun z => g' z * rp h' z) t := fun t ht =>
    rp_congr (fun s hs => by rw [hg s hs, rp_congr hh hs]) ht
  unfold RI3
  refine CTzero_congr (fun y hy => rp_congr (fun t ht => ?_) hy)
  rw [hf t ht, hin t ht]

theorem RI2_congr {f g f' g' : ℝ → ℝ} (hf : ∀ y, 0 < y → f y = f' y) (hg : ∀ y, 0 < y → g y = g' y) :
    RI2 f g = RI2 f' g' := by
  unfold RI2
  refine CTzero_congr (fun y hy => rp_congr (fun t ht => ?_) hy)
  rw [hf t ht, rp_congr hg ht]

theorem RI3_add_left {f f' g h : ℝ → ℝ} (hf : IsLetter f) (hf' : IsLetter f') (hg : IsLetter g)
    (hh : IsLetter h) : RI3 (fun y => f y + f' y) g h = RI3 f g h + RI3 f' g h := by
  have hG : HasPP (fun y => rp (fun z => g z * rp h z) y) := (hg.mul hh.hasPP_rp).hasPP_rp
  have m1 := hf.mul hG
  have m2 := hf'.mul hG
  unfold RI3
  rw [← CTzero_add' m1.hasPP_rp.hasCTzero m2.hasPP_rp.hasCTzero]
  refine CTzero_congr (fun y hy => ?_)
  rw [← m1.hasPP.rp_add m2.hasPP hy]
  refine rp_congr (fun t _ => ?_) hy
  beta_reduce
  ring

theorem RI3_add_mid {f g g' h : ℝ → ℝ} (hf : IsLetter f) (hg : IsLetter g) (hg' : IsLetter g')
    (hh : IsLetter h) : RI3 f (fun y => g y + g' y) h = RI3 f g h + RI3 f g' h := by
  have k1 := hg.mul hh.hasPP_rp
  have k2 := hg'.mul hh.hasPP_rp
  have m1 := hf.mul k1.hasPP_rp
  have m2 := hf.mul k2.hasPP_rp
  have hin : ∀ z, 0 < z → rp (fun z => (g z + g' z) * rp h z) z
      = rp (fun z => g z * rp h z) z + rp (fun z => g' z * rp h z) z := by
    intro z hz
    rw [← k1.hasPP.rp_add k2.hasPP hz]
    refine rp_congr (fun t _ => ?_) hz
    ring
  unfold RI3
  rw [← CTzero_add' m1.hasPP_rp.hasCTzero m2.hasPP_rp.hasCTzero]
  refine CTzero_congr (fun y hy => ?_)
  rw [← m1.hasPP.rp_add m2.hasPP hy]
  refine rp_congr (fun t ht => ?_) hy
  beta_reduce
  rw [hin t ht]
  ring

theorem RI3_add_right {f g h h' : ℝ → ℝ} (hf : IsLetter f) (hg : IsLetter g) (hh : IsLetter h)
    (hh' : IsLetter h') : RI3 f g (fun y => h y + h' y) = RI3 f g h + RI3 f g h' := by
  have k1 := hg.mul hh.hasPP_rp
  have k2 := hg.mul hh'.hasPP_rp
  have m1 := hf.mul k1.hasPP_rp
  have m2 := hf.mul k2.hasPP_rp
  have hin0 : ∀ z, 0 < z → rp (fun z => h z + h' z) z = rp h z + rp h' z := fun z hz =>
    hh.hasPP.rp_add hh'.hasPP hz
  have hin : ∀ z, 0 < z → rp (fun z => g z * rp (fun z => h z + h' z) z) z
      = rp (fun z => g z * rp h z) z + rp (fun z => g z * rp h' z) z := by
    intro z hz
    rw [← k1.hasPP.rp_add k2.hasPP hz]
    refine rp_congr (fun t ht => ?_) hz
    rw [hin0 t ht]
    ring
  unfold RI3
  rw [← CTzero_add' m1.hasPP_rp.hasCTzero m2.hasPP_rp.hasCTzero]
  refine CTzero_congr (fun y hy => ?_)
  rw [← m1.hasPP.rp_add m2.hasPP hy]
  refine rp_congr (fun t ht => ?_) hy
  beta_reduce
  rw [hin t ht]
  ring

theorem RI3_const_mul_left {f g h : ℝ → ℝ} (hf : IsLetter f) (hg : IsLetter g) (hh : IsLetter h) (a : ℝ) :
    RI3 (fun y => a * f y) g h = a * RI3 f g h := by
  have hG : HasPP (fun y => rp (fun z => g z * rp h z) y) := (hg.mul hh.hasPP_rp).hasPP_rp
  have m1 := hf.mul hG
  unfold RI3
  rw [← CTzero_const_mul' m1.hasPP_rp.hasCTzero a]
  refine CTzero_congr (fun y hy => ?_)
  rw [← m1.hasPP.rp_const_mul a hy]
  refine rp_congr (fun t _ => ?_) hy
  beta_reduce
  ring

theorem RI3_const_mul_mid {f g h : ℝ → ℝ} (hf : IsLetter f) (hg : IsLetter g) (hh : IsLetter h) (a : ℝ) :
    RI3 f (fun y => a * g y) h = a * RI3 f g h := by
  have k1 := hg.mul hh.hasPP_rp
  have m1 := hf.mul k1.hasPP_rp
  have hin : ∀ z, 0 < z → rp (fun z => a * g z * rp h z) z = a * rp (fun z => g z * rp h z) z := by
    intro z hz
    rw [← k1.hasPP.rp_const_mul a hz]
    refine rp_congr (fun t _ => ?_) hz
    ring
  unfold RI3
  rw [← CTzero_const_mul' m1.hasPP_rp.hasCTzero a]
  refine CTzero_congr (fun y hy => ?_)
  rw [← m1.hasPP.rp_const_mul a hy]
  refine rp_congr (fun t ht => ?_) hy
  beta_reduce
  rw [hin t ht]
  ring

theorem RI3_const_mul_right {f g h : ℝ → ℝ} (hf : IsLetter f) (hg : IsLetter g) (hh : IsLetter h) (a : ℝ) :
    RI3 f g (fun y => a * h y) = a * RI3 f g h := by
  have k1 := hg.mul hh.hasPP_rp
  have m1 := hf.mul k1.hasPP_rp
  have hin0 : ∀ z, 0 < z → rp (fun z => a * h z) z = a * rp h z := fun z hz => hh.hasPP.rp_const_mul a hz
  have hin : ∀ z, 0 < z → rp (fun z => g z * rp (fun z => a * h z) z) z
      = a * rp (fun z => g z * rp h z) z := by
    intro z hz
    rw [← k1.hasPP.rp_const_mul a hz]
    refine rp_congr (fun t ht => ?_) hz
    rw [hin0 t ht]
    ring
  unfold RI3
  rw [← CTzero_const_mul' m1.hasPP_rp.hasCTzero a]
  refine CTzero_congr (fun y hy => ?_)
  rw [← m1.hasPP.rp_const_mul a hy]
  refine rp_congr (fun t ht => ?_) hy
  beta_reduce
  rw [hin t ht]
  ring

theorem RI2_add_left {f f' g : ℝ → ℝ} (hf : IsLetter f) (hf' : IsLetter f') (hg : IsLetter g) :
    RI2 (fun y => f y + f' y) g = RI2 f g + RI2 f' g := by
  have m1 := hf.mul hg.hasPP_rp
  have m2 := hf'.mul hg.hasPP_rp
  unfold RI2
  rw [← CTzero_add' m1.hasPP_rp.hasCTzero m2.hasPP_rp.hasCTzero]
  refine CTzero_congr (fun y hy => ?_)
  rw [← m1.hasPP.rp_add m2.hasPP hy]
  refine rp_congr (fun t _ => ?_) hy
  beta_reduce
  ring

theorem RI2_add_right {f g g' : ℝ → ℝ} (hf : IsLetter f) (hg : IsLetter g) (hg' : IsLetter g') :
    RI2 f (fun y => g y + g' y) = RI2 f g + RI2 f g' := by
  have m1 := hf.mul hg.hasPP_rp
  have m2 := hf.mul hg'.hasPP_rp
  have hin0 : ∀ z, 0 < z → rp (fun z => g z + g' z) z = rp g z + rp g' z := fun z hz =>
    hg.hasPP.rp_add hg'.hasPP hz
  unfold RI2
  rw [← CTzero_add' m1.hasPP_rp.hasCTzero m2.hasPP_rp.hasCTzero]
  refine CTzero_congr (fun y hy => ?_)
  rw [← m1.hasPP.rp_add m2.hasPP hy]
  refine rp_congr (fun t ht => ?_) hy
  beta_reduce
  rw [hin0 t ht]
  ring

theorem RI2_const_mul_left {f g : ℝ → ℝ} (hf : IsLetter f) (hg : IsLetter g) (a : ℝ) :
    RI2 (fun y => a * f y) g = a * RI2 f g := by
  have m1 := hf.mul hg.hasPP_rp
  unfold RI2
  rw [← CTzero_const_mul' m1.hasPP_rp.hasCTzero a]
  refine CTzero_congr (fun y hy => ?_)
  rw [← m1.hasPP.rp_const_mul a hy]
  refine rp_congr (fun t _ => ?_) hy
  beta_reduce
  ring

theorem RI2_const_mul_right {f g : ℝ → ℝ} (hf : IsLetter f) (hg : IsLetter g) (a : ℝ) :
    RI2 f (fun y => a * g y) = a * RI2 f g := by
  have m1 := hf.mul hg.hasPP_rp
  have hin0 : ∀ z, 0 < z → rp (fun z => a * g z) z = a * rp g z := fun z hz => hg.hasPP.rp_const_mul a hz
  unfold RI2
  rw [← CTzero_const_mul' m1.hasPP_rp.hasCTzero a]
  refine CTzero_congr (fun y hy => ?_)
  rw [← m1.hasPP.rp_const_mul a hy]
  refine rp_congr (fun t ht => ?_) hy
  beta_reduce
  rw [hin0 t ht]
  ring

end Tower.C6
