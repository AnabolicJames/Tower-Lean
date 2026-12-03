import Mathlib
import Tower.C6.WeightOne

/-!
# The Gram rung, step 7 (part 8): the constant of the weight-one letter is `cot(πx)/2`

`cone x = lO 1 x y - lO1G x y` for every `y > 0`; as `y → ∞` the letter tends to `0` and
`lO1G x y = y⁻¹ B₁(x) - Y (twr 0 0 x Y - twr 0 0 (1-x) Y)` with `Y = y⁻¹ → 0+`.  Summing over `m` first,
`twr 0 0 x Y = Σ_J e^{-s_J}/(1 - e^{-s_J})`, `s_J = 2π(J+x)Y` (`hasSum_twr_zero_zero_J`), so that
`Y (twr 0 0 x Y - twr 0 0 (1-x) Y) = Σ_J (G_Y(J+x) - G_Y(J+1-x))` with `G_Y(a) = Y/(1 - e^{-2πaY}) → 1/(2πa)`
(`tendsto_gY`) and `|G_Y(a) - G_Y(b)| ≤ |b-a|/(2π lo²)` (`gY_diff_abs_le`, from `s² e^{-s} ≤ (1 - e^{-s})²`).  Dominated
convergence and the Mittag-Leffler expansion `Σ_J (1/(J+x) - 1/(J+1-x)) = π cot(πx)` (`hasSum_cot_real`, from Mathlib's
complex statement) give `cone x = cot(πx)/2` (`cone_eq`).
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

/-- `s² e^{-s} ≤ (1 - e^{-s})²` for `s ≥ 0`. -/
theorem sq_mul_exp_neg_le {s : ℝ} (hs : 0 ≤ s) : s ^ 2 * Real.exp (-s) ≤ (1 - Real.exp (-s)) ^ 2 := by
  have h1 : s / 2 ≤ Real.sinh (s / 2) := Real.self_le_sinh_iff.mpr (by linarith)
  rw [Real.sinh_eq] at h1
  have hp := Real.exp_pos (-(s / 2))
  have e1 : Real.exp (s / 2) * Real.exp (-(s / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have e2 : Real.exp (-(s / 2)) * Real.exp (-(s / 2)) = Real.exp (-s) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h2 : s * Real.exp (-(s / 2)) ≤ 1 - Real.exp (-s) := by
    have h3 : s * Real.exp (-(s / 2)) ≤ (Real.exp (s / 2) - Real.exp (-(s / 2))) * Real.exp (-(s / 2)) :=
      mul_le_mul_of_nonneg_right (by linarith) hp.le
    rw [sub_mul, e1, e2] at h3
    exact h3
  have h4 : 0 ≤ s * Real.exp (-(s / 2)) := mul_nonneg hs hp.le
  have h5 := pow_le_pow_left₀ h4 h2 2
  rw [mul_pow, sq (Real.exp (-(s / 2))), e2] at h5
  exact h5

/-- With `G_Y(a) = Y/(1 - e^{-2πaY})`: for `0 < a ≤ b`, `0 ≤ G_Y(a) - G_Y(b) ≤ (b - a)/(2πa²)`. -/
theorem gY_diff_bounds {Y a b : ℝ} (hY : 0 < Y) (ha : 0 < a) (hab : a ≤ b) :
    0 ≤ Y * (1 - Real.exp (-(2 * π * a * Y)))⁻¹ - Y * (1 - Real.exp (-(2 * π * b * Y)))⁻¹ ∧
      Y * (1 - Real.exp (-(2 * π * a * Y)))⁻¹ - Y * (1 - Real.exp (-(2 * π * b * Y)))⁻¹
        ≤ (b - a) / (2 * π * a ^ 2) := by
  have hπ := Real.pi_pos
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have h2πY : 0 ≤ 2 * π * Y := by positivity
  have hsa : 0 < 2 * π * a * Y := by positivity
  have hsb : 0 < 2 * π * b * Y := by positivity
  have hsab : 2 * π * a * Y ≤ 2 * π * b * Y := by
    have := mul_nonneg h2πY (sub_nonneg.mpr hab)
    nlinarith [this]
  have hba' : 0 ≤ b - a := sub_nonneg.mpr hab
  have hkey2 : (2 * π * a * Y) ^ 2 * Real.exp (-(2 * π * a * Y)) ≤ (1 - Real.exp (-(2 * π * a * Y))) ^ 2 :=
    sq_mul_exp_neg_le hsa.le
  have hadd := Real.add_one_le_exp (-(2 * π * (b - a) * Y))
  have hsplit : Real.exp (-(2 * π * b * Y))
      = Real.exp (-(2 * π * a * Y)) * Real.exp (-(2 * π * (b - a) * Y)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hea1 : Real.exp (-(2 * π * a * Y)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have heb1 : Real.exp (-(2 * π * b * Y)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hle : Real.exp (-(2 * π * b * Y)) ≤ Real.exp (-(2 * π * a * Y)) :=
    Real.exp_le_exp.mpr (by linarith)
  obtain ⟨ea, hea⟩ : ∃ ea, ea = Real.exp (-(2 * π * a * Y)) := ⟨_, rfl⟩
  obtain ⟨eb, heb⟩ : ∃ eb, eb = Real.exp (-(2 * π * b * Y)) := ⟨_, rfl⟩
  rw [← hea] at hkey2 hsplit hea1 hle
  rw [← heb] at hsplit heb1 hle
  rw [← hea, ← heb]
  have hea0 : 0 < ea := by
    rw [hea]
    exact Real.exp_pos _
  have hkey1 : ea - eb ≤ ea * (2 * π * (b - a) * Y) := by
    have h := mul_le_mul_of_nonneg_left hadd hea0.le
    rw [hsplit]
    linarith
  have hu : 0 < 1 - ea := by linarith
  have hv : 0 < 1 - eb := by linarith
  have huv : 1 - ea ≤ 1 - eb := by linarith
  have e0 : Y * (1 - ea)⁻¹ - Y * (1 - eb)⁻¹ = Y * ((ea - eb) / ((1 - ea) * (1 - eb))) := by
    rw [← mul_sub, inv_sub_inv hu.ne' hv.ne', show 1 - eb - (1 - ea) = ea - eb by ring]
  rw [e0]
  constructor
  · exact mul_nonneg hY.le (div_nonneg (by linarith) (mul_pos hu hv).le)
  · have h1 : (ea - eb) / ((1 - ea) * (1 - eb)) ≤ (ea - eb) / ((1 - ea) * (1 - ea)) :=
      div_le_div_of_nonneg_left (by linarith) (mul_pos hu hu) (mul_le_mul_of_nonneg_left huv hu.le)
    have h2 : (ea - eb) / ((1 - ea) * (1 - ea)) ≤ ea * (2 * π * (b - a) * Y) / ((1 - ea) * (1 - ea)) :=
      div_le_div_of_nonneg_right hkey1 (mul_pos hu hu).le
    have hden : 0 < 2 * π * a ^ 2 := by positivity
    have h3 : Y * (ea * (2 * π * (b - a) * Y) / ((1 - ea) * (1 - ea))) ≤ (b - a) / (2 * π * a ^ 2) := by
      rw [← mul_div_assoc, div_le_div_iff₀ (mul_pos hu hu) hden]
      have h4 := mul_le_mul_of_nonneg_left hkey2 hba'
      nlinarith [h4]
    calc Y * ((ea - eb) / ((1 - ea) * (1 - eb)))
        ≤ Y * ((ea - eb) / ((1 - ea) * (1 - ea))) := mul_le_mul_of_nonneg_left h1 hY.le
      _ ≤ Y * (ea * (2 * π * (b - a) * Y) / ((1 - ea) * (1 - ea))) := mul_le_mul_of_nonneg_left h2 hY.le
      _ ≤ (b - a) / (2 * π * a ^ 2) := h3

theorem gY_diff_abs_le {Y a b lo : ℝ} (hY : 0 < Y) (hlo : 0 < lo) (ha : lo ≤ a) (hb : lo ≤ b) :
    |Y * (1 - Real.exp (-(2 * π * a * Y)))⁻¹ - Y * (1 - Real.exp (-(2 * π * b * Y)))⁻¹|
      ≤ |b - a| / (2 * π * lo ^ 2) := by
  have hπ := Real.pi_pos
  have h2π : (0 : ℝ) ≤ 2 * π := by positivity
  have hden : 0 < 2 * π * lo ^ 2 := by positivity
  rcases le_total a b with hab | hba
  · obtain ⟨h0, h1⟩ := gY_diff_bounds hY (lt_of_lt_of_le hlo ha) hab
    rw [abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr hab)]
    exact h1.trans (div_le_div_of_nonneg_left (sub_nonneg.mpr hab) hden
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlo.le ha 2) h2π))
  · obtain ⟨h0, h1⟩ := gY_diff_bounds hY (lt_of_lt_of_le hlo hb) hba
    rw [abs_sub_comm, abs_of_nonneg h0, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hba)]
    exact h1.trans (div_le_div_of_nonneg_left (sub_nonneg.mpr hba) hden
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlo.le hb 2) h2π))

/-- `G_Y(a) → 1/(2πa)` as `Y → 0+`. -/
theorem tendsto_gY {a : ℝ} (ha : 0 < a) :
    Tendsto (fun Y : ℝ => Y * (1 - Real.exp (-(2 * π * a * Y)))⁻¹) (𝓝[>] 0) (𝓝 ((2 * π * a)⁻¹)) := by
  have hc : 0 < 2 * π * a := by positivity
  have h := (tendsto_qd.comp (tendsto_mul_nhdsGT hc)).const_mul ((2 * π * a)⁻¹)
  rw [mul_one] at h
  refine h.congr (fun Y => ?_)
  show (2 * π * a)⁻¹ * qd (2 * π * a * Y) = Y * (1 - Real.exp (-(2 * π * a * Y)))⁻¹
  unfold qd
  rw [mul_assoc (2 * π * a) Y, inv_mul_cancel_left₀ hc.ne']

/-! ### The cotangent series over the reals -/

theorem hasSum_telescope_inv {x : ℝ} (hx0 : 0 < x) :
    HasSum (fun J : ℕ => 1 / ((J : ℝ) + x) - 1 / (((J + 1 : ℕ) : ℝ) + x)) (1 / x) := by
  have hnn : ∀ J : ℕ, 0 ≤ 1 / ((J : ℝ) + x) - 1 / (((J + 1 : ℕ) : ℝ) + x) := by
    intro J
    have hJ : (0 : ℝ) ≤ (J : ℝ) := Nat.cast_nonneg J
    have h1 : (0 : ℝ) < (J : ℝ) + x := by linarith
    have h2 : (J : ℝ) + x ≤ ((J + 1 : ℕ) : ℝ) + x := by
      push_cast
      linarith
    have := one_div_le_one_div_of_le h1 h2
    linarith
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
  have hsum : (fun n : ℕ => ∑ i ∈ Finset.range n, (1 / ((i : ℝ) + x) - 1 / (((i + 1 : ℕ) : ℝ) + x)))
      = fun n : ℕ => 1 / (((0 : ℕ) : ℝ) + x) - 1 / ((n : ℝ) + x) := by
    funext n
    exact Finset.sum_range_sub' (fun J : ℕ => 1 / ((J : ℝ) + x)) n
  rw [hsum]
  have hlim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + x)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) + x) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    exact (tendsto_inv_atTop_zero.comp h1).congr (fun n => (one_div _).symm)
  have hc0 : Tendsto (fun _ : ℕ => 1 / (((0 : ℕ) : ℝ) + x)) atTop (𝓝 (1 / (((0 : ℕ) : ℝ) + x))) :=
    tendsto_const_nhds
  have h := hc0.sub hlim
  have e : 1 / (((0 : ℕ) : ℝ) + x) - 0 = 1 / x := by
    rw [Nat.cast_zero, zero_add, sub_zero]
  rw [e] at h
  exact h

/-- **The Mittag-Leffler expansion of the cotangent on `(0, 1)`**: `Σ_J (1/(J+x) - 1/(J+1-x)) = π cot(πx)`. -/
theorem hasSum_cot_real {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasSum (fun J : ℕ => 1 / ((J : ℝ) + x) - 1 / ((J : ℝ) + 1 - x)) (π * Real.cot (π * x)) := by
  have hz : (x : ℂ) ∈ Complex.integerComplement := by
    rw [Complex.mem_integerComplement_iff]
    rintro ⟨n, hn⟩
    have hn' : (n : ℝ) = x := by exact_mod_cast hn
    have h1 : (0 : ℝ) < (n : ℝ) := by
      rw [hn']
      exact hx0
    have h2 : (n : ℝ) < 1 := by
      rw [hn']
      exact hx1
    have h3 : (0 : ℤ) < n := by exact_mod_cast h1
    have h4 : n < 1 := by exact_mod_cast h2
    omega
  have hc : HasSum (fun n : ℕ => cotTerm (x : ℂ) n) (π * Complex.cot (π * x) - 1 / x) :=
    (Summable.hasSum_iff_tendsto_nat (summable_cotTerm hz)).mpr (tendsto_logDeriv_euler_cot_sub hz)
  have hr : HasSum (fun n : ℕ => 1 / (x - ((n : ℝ) + 1)) + 1 / (x + ((n : ℝ) + 1)))
      (π * Real.cot (π * x) - 1 / x) := by
    have hc' := hc
    try simp only [cotTerm] at hc'
    first
      | exact_mod_cast hc'
      | (rw [← Complex.hasSum_ofReal]; push_cast; exact hc')
  have ht := hasSum_telescope_inv hx0
  have h := hr.add ht
  have e : π * Real.cot (π * x) - 1 / x + 1 / x = π * Real.cot (π * x) := by ring
  rw [e] at h
  have hfun : (fun J : ℕ => 1 / ((J : ℝ) + x) - 1 / ((J : ℝ) + 1 - x))
      = fun J : ℕ => 1 / (x - ((J : ℝ) + 1)) + 1 / (x + ((J : ℝ) + 1))
        + (1 / ((J : ℝ) + x) - 1 / (((J + 1 : ℕ) : ℝ) + x)) := by
    funext J
    have e1 : x - ((J : ℝ) + 1) = -((J : ℝ) + 1 - x) := by ring
    have e2 : ((J + 1 : ℕ) : ℝ) + x = x + ((J : ℝ) + 1) := by
      push_cast
      ring
    rw [e1, e2, div_neg]
    ring
  rw [hfun]
  exact h

/-! ### The tower of weight one as a series over `J` -/

theorem hasSum_twr_zero_zero_J {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) {Y : ℝ} (hY : 0 < Y) :
    HasSum (fun J : ℕ => Real.exp (-(2 * π * ((J : ℝ) + x) * Y))
      * (1 - Real.exp (-(2 * π * ((J : ℝ) + x) * Y)))⁻¹) (twr 0 0 x Y) := by
  have hf : Summable (fun p : ℕ × ℕ => Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * Y * ((p.2 : ℝ) + x)))) :=
    (summable_tw 0 0 hx0 ⟨le_rfl, hx1⟩ hY).congr (fun p => by simp only [pow_zero, one_mul])
  have h0 := (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hf.hasSum
  have hG : HasSum (fun q : ℕ × ℕ => Real.exp (-(2 * π * ((q.2 : ℝ) + 1) * Y * ((q.1 : ℝ) + x))))
      (twr 0 0 x Y) := by
    rw [twr_zero_zero]
    exact h0
  refine hG.prod_fiberwise (fun J => ?_)
  show HasSum (fun m : ℕ => Real.exp (-(2 * π * ((m : ℝ) + 1) * Y * ((J : ℝ) + x))))
    (Real.exp (-(2 * π * ((J : ℝ) + x) * Y)) * (1 - Real.exp (-(2 * π * ((J : ℝ) + x) * Y)))⁻¹)
  have hJ : (0 : ℝ) ≤ (J : ℝ) := Nat.cast_nonneg J
  have hs : 0 < 2 * π * ((J : ℝ) + x) * Y :=
    mul_pos (mul_pos (mul_pos two_pos Real.pi_pos) (by linarith)) hY
  have hr0 : 0 ≤ Real.exp (-(2 * π * ((J : ℝ) + x) * Y)) := (Real.exp_pos _).le
  have hr1 : Real.exp (-(2 * π * ((J : ℝ) + x) * Y)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (Real.exp (-(2 * π * ((J : ℝ) + x) * Y)))
  have hfun : (fun m : ℕ => Real.exp (-(2 * π * ((m : ℝ) + 1) * Y * ((J : ℝ) + x))))
      = fun m : ℕ => Real.exp (-(2 * π * ((J : ℝ) + x) * Y))
        * Real.exp (-(2 * π * ((J : ℝ) + x) * Y)) ^ m := by
    funext m
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  rw [hfun]
  exact h

/-- `Y (twr 0 0 x Y - twr 0 0 (1-x) Y) → cot(πx)/2` as `Y → 0+`. -/
theorem tendsto_mul_tw_diff {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Tendsto (fun Y : ℝ => Y * (twr 0 0 x Y - twr 0 0 (1 - x) Y)) (𝓝[>] 0) (𝓝 (Real.cot (π * x) / 2)) := by
  obtain ⟨x0, hx0def⟩ : ∃ x0, x0 = min x (1 - x) := ⟨_, rfl⟩
  have hx0p : 0 < x0 := by
    rw [hx0def]
    exact lt_min hx0 (by linarith)
  have hxa : x0 ≤ x := by
    rw [hx0def]
    exact min_le_left _ _
  have hxb : x0 ≤ 1 - x := by
    rw [hx0def]
    exact min_le_right _ _
  have hπ := Real.pi_pos
  have hbs : Summable (fun J : ℕ => (2 * π)⁻¹ * (1 / |(J : ℝ) + x0| ^ (2 : ℝ))) :=
    ((Real.summable_one_div_nat_add_rpow x0 2).mpr (by norm_num)).mul_left _
  have hlim : ∀ J : ℕ, Tendsto (fun Y : ℝ => Y * (1 - Real.exp (-(2 * π * ((J : ℝ) + x) * Y)))⁻¹
      - Y * (1 - Real.exp (-(2 * π * ((J : ℝ) + (1 - x)) * Y)))⁻¹) (𝓝[>] 0)
      (𝓝 ((2 * π * ((J : ℝ) + x))⁻¹ - (2 * π * ((J : ℝ) + (1 - x)))⁻¹)) := by
    intro J
    have hJ : (0 : ℝ) ≤ (J : ℝ) := Nat.cast_nonneg J
    exact (tendsto_gY (by linarith)).sub (tendsto_gY (by linarith))
  have hbound : ∀ᶠ Y in 𝓝[>] (0 : ℝ), ∀ J : ℕ,
      ‖Y * (1 - Real.exp (-(2 * π * ((J : ℝ) + x) * Y)))⁻¹
        - Y * (1 - Real.exp (-(2 * π * ((J : ℝ) + (1 - x)) * Y)))⁻¹‖
      ≤ (2 * π)⁻¹ * (1 / |(J : ℝ) + x0| ^ (2 : ℝ)) := by
    filter_upwards [self_mem_nhdsWithin] with Y hY
    intro J
    have hY0 : 0 < Y := hY
    have hJ : (0 : ℝ) ≤ (J : ℝ) := Nat.cast_nonneg J
    have hlo : 0 < (J : ℝ) + x0 := by linarith
    have h := gY_diff_abs_le hY0 hlo (by linarith : (J : ℝ) + x0 ≤ (J : ℝ) + x)
      (by linarith : (J : ℝ) + x0 ≤ (J : ℝ) + (1 - x))
    have hd : |(J : ℝ) + (1 - x) - ((J : ℝ) + x)| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    have hden : 0 < 2 * π * ((J : ℝ) + x0) ^ 2 := by positivity
    rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]
    calc |Y * (1 - Real.exp (-(2 * π * ((J : ℝ) + x) * Y)))⁻¹
          - Y * (1 - Real.exp (-(2 * π * ((J : ℝ) + (1 - x)) * Y)))⁻¹|
        ≤ |(J : ℝ) + (1 - x) - ((J : ℝ) + x)| / (2 * π * ((J : ℝ) + x0) ^ 2) := h
      _ ≤ 1 / (2 * π * ((J : ℝ) + x0) ^ 2) := div_le_div_of_nonneg_right hd hden.le
      _ = (2 * π)⁻¹ * (1 / ((J : ℝ) + x0) ^ 2) := by
          rw [one_div, one_div, mul_inv (2 * π) (((J : ℝ) + x0) ^ 2)]
  have key := tendsto_tsum_of_dominated_convergence hbs hlim hbound
  have hval : ∑' J : ℕ, ((2 * π * ((J : ℝ) + x))⁻¹ - (2 * π * ((J : ℝ) + (1 - x)))⁻¹)
      = Real.cot (π * x) / 2 := by
    have hc := (hasSum_cot_real hx0 hx1).mul_left ((2 * π)⁻¹)
    have hfun : (fun J : ℕ => (2 * π)⁻¹ * (1 / ((J : ℝ) + x) - 1 / ((J : ℝ) + 1 - x)))
        = fun J : ℕ => (2 * π * ((J : ℝ) + x))⁻¹ - (2 * π * ((J : ℝ) + (1 - x)))⁻¹ := by
      funext J
      rw [add_sub_assoc, mul_inv (2 * π) ((J : ℝ) + x), mul_inv (2 * π) ((J : ℝ) + (1 - x)), one_div, one_div,
        mul_sub]
    rw [hfun] at hc
    rw [hc.tsum_eq, mul_inv, mul_assoc, inv_mul_cancel_left₀ hπ.ne', div_eq_inv_mul]
  rw [hval] at key
  refine key.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Y hY
  have hY0 : 0 < Y := hY
  have h1 := hasSum_twr_zero_zero_J hx0 hx1.le hY0
  have h2 := hasSum_twr_zero_zero_J (x := 1 - x) (by linarith) (by linarith) hY0
  have h3 := (h1.sub h2).mul_left Y
  have hfun2 : (fun J : ℕ => Y * (1 - Real.exp (-(2 * π * ((J : ℝ) + x) * Y)))⁻¹
        - Y * (1 - Real.exp (-(2 * π * ((J : ℝ) + (1 - x)) * Y)))⁻¹)
      = fun J : ℕ => Y * (Real.exp (-(2 * π * ((J : ℝ) + x) * Y))
          * (1 - Real.exp (-(2 * π * ((J : ℝ) + x) * Y)))⁻¹
        - Real.exp (-(2 * π * ((J : ℝ) + (1 - x)) * Y))
          * (1 - Real.exp (-(2 * π * ((J : ℝ) + (1 - x)) * Y)))⁻¹) := by
    funext J
    have hJ : (0 : ℝ) ≤ (J : ℝ) := Nat.cast_nonneg J
    have hsa : 0 < 2 * π * ((J : ℝ) + x) * Y :=
      mul_pos (mul_pos (mul_pos two_pos hπ) (by linarith)) hY0
    have hsb : 0 < 2 * π * ((J : ℝ) + (1 - x)) * Y :=
      mul_pos (mul_pos (mul_pos two_pos hπ) (by linarith)) hY0
    have ha : Real.exp (-(2 * π * ((J : ℝ) + x) * Y)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hb : Real.exp (-(2 * π * ((J : ℝ) + (1 - x)) * Y)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have e1 := mul_inv_cancel₀ (sub_pos.mpr ha).ne'
    have e2 := mul_inv_cancel₀ (sub_pos.mpr hb).ne'
    linear_combination Y * e1 - Y * e2
  have h4 : HasSum (fun J : ℕ => Y * (1 - Real.exp (-(2 * π * ((J : ℝ) + x) * Y)))⁻¹
      - Y * (1 - Real.exp (-(2 * π * ((J : ℝ) + (1 - x)) * Y)))⁻¹)
      (Y * (twr 0 0 x Y - twr 0 0 (1 - x) Y)) := by
    rw [hfun2]
    exact h3
  exact h4.tsum_eq

theorem tendsto_lO_one_atTop (x : ℝ) : Tendsto (fun y => lO 1 x y) atTop (𝓝 0) := by
  have hg : Tendsto (fun y : ℝ => 2 * lcA 1 * Real.exp (-(π * y))) atTop (𝓝 0) := by
    have he : Tendsto (fun y : ℝ => Real.exp (-(π * y))) atTop (𝓝 0) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop Real.pi_pos)).congr
        (fun y => rfl)
    have h := he.const_mul (2 * lcA 1)
    rwa [mul_zero] at h
  refine squeeze_zero_norm' ?_ hg
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
  have h := abs_ls_le 1 x hy
  rw [Real.norm_eq_abs]
  show |lO 1 x y| ≤ 2 * lcA 1 * Real.exp (-(π * y))
  unfold lO
  rw [abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
  linarith

/-- **The constant of the weight-one letter**: `cone x = cot(πx)/2` for `0 < x < 1`. -/
theorem cone_eq {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : cone x = Real.cot (π * x) / 2 := by
  have h1 := tendsto_lO_one_atTop x
  have h2 : Tendsto (fun y : ℝ => y⁻¹ * bernoulliFun 1 x) atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.mul_const (bernoulliFun 1 x)
    rwa [zero_mul] at h
  have h3 : Tendsto (fun y : ℝ => y⁻¹ * (twr 0 0 x y⁻¹ - twr 0 0 (1 - x) y⁻¹)) atTop
      (𝓝 (Real.cot (π * x) / 2)) :=
    (tendsto_mul_tw_diff hx0 hx1).comp tendsto_inv_atTop_nhdsGT_zero
  have h4 := h1.sub (h2.sub h3)
  have hev : (fun _ : ℝ => cone x) =ᶠ[atTop] fun y => lO 1 x y
      - (y⁻¹ * bernoulliFun 1 x - y⁻¹ * (twr 0 0 x y⁻¹ - twr 0 0 (1 - x) y⁻¹)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have he := lO_one_eq hx0 hx1 hy
    unfold lO1G at he
    show cone x = lO 1 x y - (y⁻¹ * bernoulliFun 1 x - y⁻¹ * (twr 0 0 x y⁻¹ - twr 0 0 (1 - x) y⁻¹))
    linear_combination (-1 : ℝ) * he
  have h5 := tendsto_nhds_unique (tendsto_const_nhds.congr' hev) h4
  rw [h5]
  ring

/-- The weight-one letter with its constant: `lO 1 x y = lO1G x y + cot(πx)/2`. -/
theorem lO_one_eq_cot {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {y : ℝ} (hy : 0 < y) :
    lO 1 x y = lO1G x y + Real.cot (π * x) / 2 := by
  rw [← cone_eq hx0 hx1]
  exact lO_one_eq hx0 hx1 hy

end Tower.C6
