import Mathlib
import Tower.C6.GSigmaReal

/-!
# The Gram rung, step G3 for `k = 2`: the constant `lim_{Y → 0⁺} Y² hT₂(x, Y) = 1/24`

For `a > 0`, `Σ_{J ≥ 0} (J + x) e^{-a(J+x)} = tw x a` in closed form (`tsum_tower_one`), so that
`Y² hT₂(x, Y) = Σ_m φ(2π(m+1)Y)/(2π(m+1))²` with `φ(a) = a² tw x a` (`sq_mul_hT_two`).  Since `φ(a) → 1` as `a → 0⁺`
(`tendsto_phiT`) and `0 ≤ φ ≤ 3 + 2/x` (`phiT_bounds`), dominated convergence and `ζ(2) = π²/6` give
**`tendsto_sq_mul_hT_two`**: `Y² hT₂(x, Y) → Σ_m 1/(2π(m+1))² = 1/24` as `Y → 0⁺`, for `0 < x ≤ 1`.
-/

namespace Tower.C6

open Real Filter Topology Set

/-- The closed form of `Σ_{J ≥ 0} (J + x) e^{-a(J+x)}`. -/
noncomputable def tw (x a : ℝ) : ℝ :=
  Real.exp (-(a * x)) * (x * (1 - Real.exp (-a))⁻¹ + Real.exp (-a) * ((1 - Real.exp (-a))⁻¹) ^ 2)

theorem tsum_tower_one {a : ℝ} (ha : 0 < a) (x : ℝ) :
    ∑' J : ℕ, ((J : ℝ) + x) * Real.exp (-(a * ((J : ℝ) + x))) = tw x a := by
  have hr0 : 0 ≤ Real.exp (-a) := (Real.exp_pos _).le
  have hr1 : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hn : ‖Real.exp (-a)‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1
  have h1 : HasSum (fun n : ℕ => (n : ℝ) * Real.exp (-a) ^ n) (Real.exp (-a) * ((1 - Real.exp (-a))⁻¹) ^ 2) := by
    have h := hasSum_coe_mul_geometric_of_norm_lt_one hn
    rw [div_eq_mul_inv, ← inv_pow] at h
    exact h
  have h2 := hasSum_geometric_of_lt_one hr0 hr1
  have h3 : HasSum (fun J : ℕ => Real.exp (-(a * x)) * (x * Real.exp (-a) ^ J + (J : ℝ) * Real.exp (-a) ^ J))
      (tw x a) :=
    ((h2.mul_left x).add h1).mul_left (Real.exp (-(a * x)))
  have hfun : (fun J : ℕ => ((J : ℝ) + x) * Real.exp (-(a * ((J : ℝ) + x))))
      = fun J : ℕ => Real.exp (-(a * x)) * (x * Real.exp (-a) ^ J + (J : ℝ) * Real.exp (-a) ^ J) := by
    funext J
    have he : Real.exp (-(a * ((J : ℝ) + x))) = Real.exp (-a) ^ J * Real.exp (-(a * x)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring
    rw [he]
    ring
  rw [hfun]
  exact h3.tsum_eq

/-- The tower of weight two as a series over `m` of closed forms. -/
theorem hT_two_eq {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) {Y : ℝ} (hY : 0 < Y) :
    hT 2 x Y = ∑' m : ℕ, tw x (2 * π * ((m : ℝ) + 1) * Y) := by
  unfold hT
  rw [(summable_hT_term 2 hx0 hx1 hY).tsum_prod]
  refine tsum_congr (fun m => ?_)
  rw [← tsum_tower_one (a := 2 * π * ((m : ℝ) + 1) * Y) (by positivity) x]
  refine tsum_congr (fun J => ?_)
  first | dsimp only | skip
  rw [show -(2 * π * ((m : ℝ) + 1) * ((J : ℝ) + x) * Y) = -(2 * π * ((m : ℝ) + 1) * Y * ((J : ℝ) + x)) by ring]
  first
    | (norm_num; done)
    | (simp; done)
    | (rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one])

/-! ## The function `a/(1 - e^{-a})` -/

/-- `a/(1 - e^{-a})`. -/
noncomputable def qd (a : ℝ) : ℝ := a * (1 - Real.exp (-a))⁻¹

theorem qd_bounds {a : ℝ} (ha : 0 < a) : 1 ≤ qd a ∧ qd a ≤ 1 + a := by
  have hr1 : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hd : 0 < 1 - Real.exp (-a) := by linarith
  have hl := Real.add_one_le_exp (-a)
  have h3 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp a) (Real.exp_pos (-a)).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h3
  unfold qd
  rw [← div_eq_mul_inv]
  constructor
  · rw [le_div_iff₀ hd]
    linarith
  · rw [div_le_iff₀ hd]
    nlinarith

theorem tendsto_qd : Tendsto qd (𝓝[>] 0) (𝓝 1) := by
  have hup : Tendsto (fun a : ℝ => 1 + a) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun a : ℝ => 1 + a) := by fun_prop
    have h := hc.tendsto 0
    rw [add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with a ha
    exact (qd_bounds ha).1
  · filter_upwards [self_mem_nhdsWithin] with a ha
    exact (qd_bounds ha).2

/-! ## The function `φ(a) = a² tw x a` -/

/-- `φ(a) = a² tw x a`, so that `Y² tw x (cY) = φ(cY)/c²`. -/
noncomputable def phiT (x a : ℝ) : ℝ := a ^ 2 * tw x a

theorem phiT_eq (x a : ℝ) :
    phiT x a = Real.exp (-(a * x)) * (x * a * qd a + Real.exp (-a) * qd a ^ 2) := by
  unfold phiT tw qd
  ring

theorem tendsto_phiT (x : ℝ) : Tendsto (phiT x) (𝓝[>] 0) (𝓝 1) := by
  have he : Tendsto (fun a : ℝ => Real.exp (-(a * x))) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun a : ℝ => Real.exp (-(a * x))) := by fun_prop
    have h := hc.tendsto 0
    simp only [zero_mul, neg_zero, Real.exp_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hr : Tendsto (fun a : ℝ => Real.exp (-a)) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun a : ℝ => Real.exp (-a)) := by fun_prop
    have h := hc.tendsto 0
    simp only [neg_zero, Real.exp_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hl : Tendsto (fun a : ℝ => x * a) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun a : ℝ => x * a) := by fun_prop
    have h := hc.tendsto 0
    simp only [mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have h := (he.mul ((hl.mul tendsto_qd).add (hr.mul (tendsto_qd.pow 2)))).congr
    (fun a => (phiT_eq x a).symm)
  convert h using 2
  all_goals norm_num

theorem phiT_bounds {x : ℝ} (hx : 0 < x) {a : ℝ} (ha : 0 < a) : 0 ≤ phiT x a ∧ phiT x a ≤ 3 + 2 / x := by
  obtain ⟨hq1, hq2⟩ := qd_bounds ha
  have hq0 : 0 < qd a := by linarith
  have he : 0 < Real.exp (-(a * x)) := Real.exp_pos _
  have hr : 0 < Real.exp (-a) := Real.exp_pos _
  have hax : 0 ≤ a * x := (mul_pos ha hx).le
  have hx' : x ≠ 0 := hx.ne'
  rw [phiT_eq]
  constructor
  · exact mul_nonneg he.le
      (add_nonneg (mul_nonneg (mul_nonneg hx.le ha.le) hq0.le) (mul_nonneg hr.le (sq_nonneg _)))
  · have hex : Real.exp (-(a * x)) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith)
    have hq := Real.quadratic_le_exp_of_nonneg hax
    have hq' := Real.quadratic_le_exp_of_nonneg ha.le
    have h1 : Real.exp (-(a * x)) * (a * x) ≤ 1 := by
      have hle : a * x ≤ Real.exp (a * x) := by nlinarith [sq_nonneg (a * x)]
      calc Real.exp (-(a * x)) * (a * x) ≤ Real.exp (-(a * x)) * Real.exp (a * x) :=
            mul_le_mul_of_nonneg_left hle he.le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h2 : Real.exp (-(a * x)) * (a * x) ^ 2 ≤ 2 := by
      have hle : (a * x) ^ 2 ≤ 2 * Real.exp (a * x) := by nlinarith
      calc Real.exp (-(a * x)) * (a * x) ^ 2 ≤ Real.exp (-(a * x)) * (2 * Real.exp (a * x)) :=
            mul_le_mul_of_nonneg_left hle he.le
        _ = 2 := by rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    have h3 : Real.exp (-a) * (1 + a) ^ 2 ≤ 2 := by
      have hle : (1 + a) ^ 2 ≤ 2 * Real.exp a := by nlinarith
      calc Real.exp (-a) * (1 + a) ^ 2 ≤ Real.exp (-a) * (2 * Real.exp a) :=
            mul_le_mul_of_nonneg_left hle hr.le
        _ = 2 := by rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    have hA : Real.exp (-(a * x)) * (x * a * qd a) ≤ 1 + 2 / x := by
      have hxa : 0 ≤ Real.exp (-(a * x)) * (x * a) := mul_nonneg he.le (mul_nonneg hx.le ha.le)
      have hdiv : Real.exp (-(a * x)) * (a * x) ^ 2 / x = Real.exp (-(a * x)) * (a * x) * a := by
        rw [div_eq_iff hx']
        ring
      have hsplit : Real.exp (-(a * x)) * (x * a) * (1 + a)
          = Real.exp (-(a * x)) * (a * x) + Real.exp (-(a * x)) * (a * x) ^ 2 / x := by
        rw [hdiv]
        ring
      have h2' : Real.exp (-(a * x)) * (a * x) ^ 2 / x ≤ 2 / x := div_le_div_of_nonneg_right h2 hx.le
      calc Real.exp (-(a * x)) * (x * a * qd a) = Real.exp (-(a * x)) * (x * a) * qd a := by ring
        _ ≤ Real.exp (-(a * x)) * (x * a) * (1 + a) := mul_le_mul_of_nonneg_left hq2 hxa
        _ ≤ 1 + 2 / x := by rw [hsplit]; linarith
    have hB : Real.exp (-(a * x)) * (Real.exp (-a) * qd a ^ 2) ≤ 2 := by
      have hq2' : qd a ^ 2 ≤ (1 + a) ^ 2 := pow_le_pow_left₀ hq0.le hq2 2
      have hB1 : Real.exp (-a) * qd a ^ 2 ≤ Real.exp (-a) * (1 + a) ^ 2 :=
        mul_le_mul_of_nonneg_left hq2' hr.le
      have hB0 : 0 ≤ Real.exp (-a) * qd a ^ 2 := mul_nonneg hr.le (sq_nonneg _)
      calc Real.exp (-(a * x)) * (Real.exp (-a) * qd a ^ 2) ≤ 1 * (Real.exp (-a) * qd a ^ 2) :=
            mul_le_mul_of_nonneg_right hex hB0
        _ ≤ 2 := by linarith
    rw [mul_add]
    linarith

/-! ## Dominated convergence -/

theorem tendsto_mul_nhdsGT {c : ℝ} (hc : 0 < c) : Tendsto (fun Y : ℝ => c * Y) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have hcont : Continuous (fun Y : ℝ => c * Y) := by fun_prop
    have h := hcont.tendsto 0
    rw [mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with Y hY
    exact mul_pos hc hY

/-- `Σ_{m ≥ 0} 1/(2π(m+1))² = ζ(2)/(4π²) = 1/24`. -/
theorem hasSum_inv_sq_two_pi : HasSum (fun m : ℕ => 1 / (2 * π * ((m : ℝ) + 1)) ^ 2) (1 / 24) := by
  have h : HasSum (fun m : ℕ => 1 / ((m : ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
    have := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    simpa using this
  have hπ : π ≠ 0 := Real.pi_ne_zero
  have h3 : HasSum (fun m : ℕ => 1 / (4 * π ^ 2) * (1 / ((m : ℝ) + 1) ^ 2)) (1 / (4 * π ^ 2) * (π ^ 2 / 6)) :=
    h.mul_left _
  have hf : (fun m : ℕ => 1 / (4 * π ^ 2) * (1 / ((m : ℝ) + 1) ^ 2))
      = fun m : ℕ => 1 / (2 * π * ((m : ℝ) + 1)) ^ 2 := by
    funext m
    have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
    first
      | (field_simp; ring)
      | (field_simp; done)
      | (rw [mul_pow, mul_pow, one_div_mul_one_div]; norm_num)
  have hv : 1 / (4 * π ^ 2) * (π ^ 2 / 6) = (1 / 24 : ℝ) := by
    first
      | (field_simp; ring)
      | (field_simp; done)
  rw [hf, hv] at h3
  exact h3

theorem sq_mul_hT_two {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) {Y : ℝ} (hY : 0 < Y) :
    Y ^ 2 * hT 2 x Y = ∑' m : ℕ, phiT x (2 * π * ((m : ℝ) + 1) * Y) / (2 * π * ((m : ℝ) + 1)) ^ 2 := by
  rw [hT_two_eq hx0 hx1 hY, ← tsum_mul_left]
  refine tsum_congr (fun m => ?_)
  have hc : (2 * π * ((m : ℝ) + 1)) ≠ 0 := by positivity
  unfold phiT
  rw [eq_div_iff (pow_ne_zero 2 hc)]
  ring

/-- **The `k = 2` constant**: `Y² hT₂(x, Y) → 1/24` as `Y → 0⁺`, for `0 < x ≤ 1`. -/
theorem tendsto_sq_mul_hT_two {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    Tendsto (fun Y : ℝ => Y ^ 2 * hT 2 x Y) (𝓝[>] 0) (𝓝 (1 / 24)) := by
  have hz := hasSum_inv_sq_two_pi
  have hlim : ∀ m : ℕ, Tendsto (fun Y : ℝ => phiT x (2 * π * ((m : ℝ) + 1) * Y) / (2 * π * ((m : ℝ) + 1)) ^ 2)
      (𝓝[>] 0) (𝓝 (1 / (2 * π * ((m : ℝ) + 1)) ^ 2)) := by
    intro m
    have hc : 0 < 2 * π * ((m : ℝ) + 1) := by positivity
    exact ((tendsto_phiT x).comp (tendsto_mul_nhdsGT hc)).div_const _
  have hbound : ∀ᶠ Y in 𝓝[>] (0 : ℝ), ∀ m : ℕ,
      ‖phiT x (2 * π * ((m : ℝ) + 1) * Y) / (2 * π * ((m : ℝ) + 1)) ^ 2‖
        ≤ (3 + 2 / x) * (1 / (2 * π * ((m : ℝ) + 1)) ^ 2) := by
    filter_upwards [self_mem_nhdsWithin] with Y hY
    intro m
    have hc : 0 < 2 * π * ((m : ℝ) + 1) := by positivity
    have hb := phiT_bounds hx0 (mul_pos hc hY)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hb.1 (sq_nonneg (2 * π * ((m : ℝ) + 1)))),
      div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_right hb.2 (by positivity)
  have key := tendsto_tsum_of_dominated_convergence (hz.summable.mul_left (3 + 2 / x)) hlim hbound
  rw [hz.tsum_eq] at key
  refine key.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Y hY
  exact (sq_mul_hT_two hx0 hx1 hY).symm

end Tower.C6
