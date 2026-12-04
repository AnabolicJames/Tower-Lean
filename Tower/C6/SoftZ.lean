import Mathlib
import Tower.C6.PairSoft

/-!
# Wave C6-L139: soft letters in the `Z`-frame (design v5)

The data a soft letter hands to `pair_soft_tendsto`.  **`rp_soft_inv`**: if `Y(1/u) = a u^{q+2} + ρ u^{q+2}(s ε^{q+1} S(εu) + H(u))`
for `u ≥ 1`, then `rp Y (1/Z) = c₀(Y) + a/(q+1) Z^{q+1} - ρ s F̃_q(εZ) - ρ ∫_Z^∞ u^q H` (`Z ≥ 1`).  The tails
`∫_Z^∞ u^q H` are `O(e^{-cZ/2})` (**`abs_tail_le`**) and tend to `0` with `H` (**`tendsto_tail`**).  **`SoftL`** packages a
soft family (`X(1/Z) = ρ Z^k (α + s ε^{k-1} S(εZ) + H)`, bounds, expansion), and **`pm_tendsto`** is the pair-soft theorem
with `R = rp Y` for two soft families.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

/-! ### The Bose tower of any weight -/

theorem integral_Sb_scale_gen (q : ℕ) {ε : ℝ} (hε0 : 0 < ε) (Z : ℝ) :
    ∫ u in Ioi Z, u ^ q * (ε ^ (q + 1) * Sb (ε * u)) = Fbt q (ε * Z) := by
  have h := integral_comp_mul_left_Ioi (fun v : ℝ => v ^ q * Sb v) Z hε0
  have e : ∀ u : ℝ, u ^ q * (ε ^ (q + 1) * Sb (ε * u)) = ε * ((ε * u) ^ q * Sb (ε * u)) := fun u => by ring
  simp_rw [e]
  rw [integral_const_mul, h, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hε0.ne', one_mul]
  rfl

theorem integrableOn_Sb_scale_gen (q : ℕ) {ε : ℝ} (hε0 : 0 < ε) {Z : ℝ} (hZ : 0 < Z) :
    IntegrableOn (fun u => u ^ q * (ε ^ (q + 1) * Sb (ε * u))) (Ioi Z) := by
  have h := (integrableOn_Ioi_comp_mul_left_iff (fun v : ℝ => v ^ q * Sb v) Z hε0).mpr
    (integrableOn_pow_mul_Sb_Ioi q (mul_pos hε0 hZ))
  have h2 : IntegrableOn (fun u : ℝ => ε * ((ε * u) ^ q * Sb (ε * u))) (Ioi Z) := h.const_mul ε
  refine h2.congr_fun (fun u _ => ?_) measurableSet_Ioi
  show ε * ((ε * u) ^ q * Sb (ε * u)) = u ^ q * (ε ^ (q + 1) * Sb (ε * u))
  ring

/-! ### The regularised primitive of a soft letter -/

theorem rp_soft_inv {Y H : ℝ → ℝ} {a ρ s ε : ℝ} {q : ℕ} (hε0 : 0 < ε)
    (hY : IsPP Y (Polynomial.C a * Polynomial.X ^ (q + 2)) 0)
    (hYz : ∀ u, 1 ≤ u → Y u⁻¹ = a * u ^ (q + 2) + ρ * u ^ (q + 2) * (s * ε ^ (q + 1) * Sb (ε * u) + H u))
    (hHi : IntegrableOn (fun u => u ^ q * H u) (Ioi 1)) {Z : ℝ} (hZ : 1 ≤ Z) :
    rp Y Z⁻¹ = czero Y (Polynomial.C a * Polynomial.X ^ (q + 2)) 0 + a / ((q : ℝ) + 1) * Z ^ (q + 1)
      - ρ * s * Fbt q (ε * Z) - ρ * ∫ u in Ioi Z, u ^ q * H u := by
  have hZ0 : 0 < Z := by linarith
  obtain ⟨c0, c1⟩ := coeff_CX_pow_zero_one a (k := q + 2) (by omega)
  have hy0 : 0 < Z⁻¹ := inv_pos.mpr hZ0
  have hy1 : Z⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hZ
  have hI : ∀ u ∈ Ioi Z, rzero Y (Polynomial.C a * Polynomial.X ^ (q + 2)) u⁻¹ * (u ^ 2)⁻¹
      = ρ * s * (u ^ q * (ε ^ (q + 1) * Sb (ε * u))) + ρ * (u ^ q * H u) := by
    intro u hu
    have hu1 : 1 ≤ u := le_trans hZ (le_of_lt hu)
    have hu0 : 0 < u := by linarith
    unfold rzero
    rw [inv_inv, hYz u hu1]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have e : u ^ (q + 2) * (u ^ 2)⁻¹ = u ^ q := by
      rw [pow_add, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hu0.ne'), mul_one]
    linear_combination (ρ * (s * ε ^ (q + 1) * Sb (ε * u) + H u)) * e
  have i1 : IntegrableOn (fun u => ρ * s * (u ^ q * (ε ^ (q + 1) * Sb (ε * u)))) (Ioi Z) :=
    (integrableOn_Sb_scale_gen q hε0 hZ0).const_mul (ρ * s)
  have i2 : IntegrableOn (fun u => ρ * (u ^ q * H u)) (Ioi Z) := (hHi.mono_set (Ioi_subset_Ioi hZ)).const_mul ρ
  have hint : ∫ u in Ioi Z, rzero Y (Polynomial.C a * Polynomial.X ^ (q + 2)) u⁻¹ * (u ^ 2)⁻¹
      = ρ * s * Fbt q (ε * Z) + ρ * ∫ u in Ioi Z, u ^ q * H u := by
    rw [setIntegral_congr_fun measurableSet_Ioi hI, integral_add i1 i2, integral_const_mul, integral_const_mul,
      integral_Sb_scale_gen q hε0 Z]
  have hA : intA (Polynomial.C a * Polynomial.X ^ (q + 2)) = Polynomial.C (a / ((q : ℝ) + 1)) * Polynomial.X ^ (q + 1) := by
    rw [intA_CXpow a (m := q + 2) (by omega), show q + 2 - 1 = q + 1 by omega]
    congr 2
    push_cast
    ring
  rw [hY.rp_eq_of_le_one c0 c1 hy0 hy1, hA, intervalIntegral.integral_of_le hy0.le, integral_Ioc_inv_gen _ hy0,
    inv_inv, hint]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, inv_inv]
  ring

/-! ### Tails -/

theorem abs_tail_le {H : ℝ → ℝ} {C c : ℝ} (q : ℕ) (hc : 0 < c) (hC : 0 ≤ C)
    (hH : ∀ u, 1 ≤ u → |H u| ≤ C * Real.exp (-(c * u))) {Z : ℝ} (hZ : 1 ≤ Z) :
    |∫ u in Ioi Z, u ^ q * H u| ≤ C * ((2 / c) ^ q * q.factorial * (2 / c)) * Real.exp (-(c / 2 * Z)) := by
  have hc2 : -(c / 2) < 0 := by linarith
  have hg : IntegrableOn (fun u => C * ((2 / c) ^ q * q.factorial) * Real.exp (-(c / 2) * u)) (Ioi Z) :=
    (integrableOn_exp_mul_Ioi hc2 Z).const_mul _
  have hle : ∀ u ∈ Ioi Z, ‖u ^ q * H u‖ ≤ C * ((2 / c) ^ q * q.factorial) * Real.exp (-(c / 2) * u) := by
    intro u hu
    have hu1 : 1 ≤ u := le_trans hZ (le_of_lt hu)
    have hu0 : 0 ≤ u := by linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hu0 _)]
    have hp := pow_mul_exp_neg_le q hc hu0
    calc u ^ q * |H u| ≤ u ^ q * (C * Real.exp (-(c * u))) := mul_le_mul_of_nonneg_left (hH u hu1) (pow_nonneg hu0 _)
      _ = C * (u ^ q * Real.exp (-(c * u))) := by ring
      _ ≤ C * ((2 / c) ^ q * q.factorial * Real.exp (-(c / 2 * u))) := mul_le_mul_of_nonneg_left hp hC
      _ = C * ((2 / c) ^ q * q.factorial) * Real.exp (-(c / 2) * u) := by rw [neg_mul]; ring
  have h := norm_integral_le_of_norm_le hg (ae_restrict_of_forall_mem measurableSet_Ioi hle)
  rw [integral_const_mul, integral_exp_mul_Ioi hc2 Z] at h
  rw [← Real.norm_eq_abs]
  calc ‖∫ u in Ioi Z, u ^ q * H u‖ ≤ C * ((2 / c) ^ q * q.factorial) * (-Real.exp (-(c / 2) * Z) / -(c / 2)) := h
    _ = C * ((2 / c) ^ q * q.factorial * (2 / c)) * Real.exp (-(c / 2 * Z)) := by
        rw [neg_div_neg_eq, neg_mul, div_div_eq_mul_div]
        ring

theorem tendsto_tail {H : ℝ → ℝ → ℝ} {C c : ℝ} (q : ℕ) (hc : 0 < c) (hC : 0 ≤ C)
    (hH : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u, 1 ≤ u → |H ε u| ≤ C * Real.exp (-(c * u)))
    (hHi : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IntegrableOn (fun u => u ^ q * H ε u) (Ioi 1))
    (hlim : ∀ u, 1 ≤ u → Tendsto (fun ε => H ε u) (𝓝[>] 0) (𝓝 0)) {Z : ℝ} (hZ : 1 ≤ Z) :
    Tendsto (fun ε => ∫ u in Ioi Z, u ^ q * H ε u) (𝓝[>] 0) (𝓝 0) := by
  have hc2 : -(c / 2) < 0 := by linarith
  have hmeas : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (fun u => u ^ q * H ε u) (volume.restrict (Ioi Z)) := by
    filter_upwards [hHi] with ε hi
    exact (hi.mono_set (Ioi_subset_Ioi hZ)).aestronglyMeasurable
  have hbd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ u ∂(volume.restrict (Ioi Z)),
      ‖u ^ q * H ε u‖ ≤ C * ((2 / c) ^ q * q.factorial) * Real.exp (-(c / 2) * u) := by
    filter_upwards [hH] with ε hh
    refine ae_restrict_of_forall_mem measurableSet_Ioi (fun u hu => ?_)
    have hu1 : 1 ≤ u := le_trans hZ (le_of_lt hu)
    have hu0 : 0 ≤ u := by linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hu0 _)]
    have hp := pow_mul_exp_neg_le q hc hu0
    calc u ^ q * |H ε u| ≤ u ^ q * (C * Real.exp (-(c * u))) := mul_le_mul_of_nonneg_left (hh u hu1) (pow_nonneg hu0 _)
      _ = C * (u ^ q * Real.exp (-(c * u))) := by ring
      _ ≤ C * ((2 / c) ^ q * q.factorial * Real.exp (-(c / 2 * u))) := mul_le_mul_of_nonneg_left hp hC
      _ = C * ((2 / c) ^ q * q.factorial) * Real.exp (-(c / 2) * u) := by rw [neg_mul]; ring
  have hint : Integrable (fun u => C * ((2 / c) ^ q * q.factorial) * Real.exp (-(c / 2) * u)) (volume.restrict (Ioi Z)) :=
    (integrableOn_exp_mul_Ioi hc2 Z).const_mul _
  have hl : ∀ᵐ u ∂(volume.restrict (Ioi Z)), Tendsto (fun ε => u ^ q * H ε u) (𝓝[>] 0) (𝓝 0) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi (fun u hu => ?_)
    have h := (hlim u (le_trans hZ (le_of_lt hu))).const_mul (u ^ q)
    rwa [mul_zero] at h
  have h := tendsto_integral_filter_of_dominated_convergence _ hmeas hbd hint hl
  simpa using h

/-! ### The pair-soft theorem with `R = rp Y` -/

theorem intA_CXpow_succ (a : ℝ) (q : ℕ) :
    intA (Polynomial.C a * Polynomial.X ^ (q + 2)) = Polynomial.C (a / ((q : ℝ) + 1)) * Polynomial.X ^ (q + 1) := by
  rw [intA_CXpow a (m := q + 2) (by omega), show q + 2 - 1 = q + 1 by omega]
  congr 2
  push_cast
  ring

theorem integrableOn_tail_of_bound {H : ℝ → ℝ} {C c : ℝ} (q : ℕ) (hc : 0 < c)
    (hHc : ContinuousOn H (Ici 1)) (hH : ∀ u, 1 ≤ u → |H u| ≤ C * Real.exp (-(c * u))) :
    IntegrableOn (fun u => u ^ q * H u) (Ioi 1) := by
  have hg : IntegrableOn (fun u : ℝ => C * (u ^ q * Real.exp (-(c * u)))) (Ioi 1) :=
    ((integrableOn_pow_mul_exp_neg hc q).mono_set (Ioi_subset_Ioi zero_le_one)).const_mul C
  have hcont : ContinuousOn (fun u => u ^ q * H u) (Ioi 1) :=
    (continuous_pow q).continuousOn.mul (hHc.mono Ioi_subset_Ici_self)
  refine Integrable.mono' hg (hcont.aestronglyMeasurable measurableSet_Ioi)
    (ae_restrict_of_forall_mem measurableSet_Ioi (fun u hu => ?_))
  have hu1 : 1 ≤ u := le_of_lt hu
  have hu0 : 0 ≤ u := by linarith
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hu0 _)]
  calc u ^ q * |H u| ≤ u ^ q * (C * Real.exp (-(c * u))) := mul_le_mul_of_nonneg_left (hH u hu1) (pow_nonneg hu0 _)
    _ = C * (u ^ q * Real.exp (-(c * u))) := by ring

theorem pm_tendsto {X Y HX HY : ℝ → ℝ → ℝ} {αX αY μ : ℝ → ℝ} {BX : ℝ → Polynomial ℝ} {a q r p : ℕ}
    {ρX sX ρY sY C c : ℝ}
    (ha : 2 ≤ a) (hq : 1 ≤ q) (hp : 1 ≤ p) (hpr : a + r = p + 2) (hc : 0 < c) (hC : 0 ≤ C)
    (hXpp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsPP (X ε) (Polynomial.C (ρX * αX ε) * Polynomial.X ^ a) (BX ε))
    (hXz : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ Z, 1 ≤ Z →
      X ε Z⁻¹ = ρX * Z ^ a * (αX ε + sX * ε ^ (a - 1) * Sb (ε * Z) + HX ε Z))
    (hYpp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsPP (Y ε) (Polynomial.C (ρY * αY ε) * Polynomial.X ^ (q + 2)) (Polynomial.C 0))
    (hYz : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ Z, 1 ≤ Z →
      Y ε Z⁻¹ = ρY * Z ^ (q + 2) * (αY ε + sY * ε ^ (q + 1) * Sb (ε * Z) + HY ε Z))
    (hHX : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ Z, 1 ≤ Z → |HX ε Z| ≤ C * Real.exp (-(c * Z)))
    (hHY : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ Z, 1 ≤ Z → |HY ε Z| ≤ C * Real.exp (-(c * Z)))
    (hHYc : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ContinuousOn (HY ε) (Ici 1))
    (hHYlim : ∀ Z, 1 ≤ Z → Tendsto (fun ε => HY ε Z) (𝓝[>] 0) (𝓝 0))
    (hbd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |αX ε| ≤ C
      ∧ |czero (Y ε) (Polynomial.C (ρY * αY ε) * Polynomial.X ^ (q + 2)) (Polynomial.C 0)| ≤ C
      ∧ |ρY * αY ε / ((q : ℝ) + 1)| ≤ C ∧ |μ ε| ≤ C)
    (hμH : ∀ Z, 1 ≤ Z → Tendsto (fun ε => μ ε * HX ε Z) (𝓝[>] 0) (𝓝 0))
    (hμα : Tendsto (fun ε => μ ε * αX ε) (𝓝[>] 0) (𝓝 0))
    (hμε : Tendsto (fun ε => μ ε * ε ^ (a - 2)) (𝓝[>] 0) (𝓝 0))
    (htop : Tendsto (fun ε => μ ε * ∫ y in Ioi (1 : ℝ), X ε y * rp (Y ε) y * y ^ ((1 - (r : ℤ)) - 1))
      (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε => μ ε * (Mstar (fun y => X ε y * rp (Y ε) y) (1 - (r : ℤ))
      - Lpair ρX sX (-(ρY * sY)) (αX ε)
          (czero (Y ε) (Polynomial.C (ρY * αY ε) * Polynomial.X ^ (q + 2)) (Polynomial.C 0))
          (ρY * αY ε / ((q : ℝ) + 1)) ε a p q
      - polZero (Apair ρX (αX ε)
          (czero (Y ε) (Polynomial.C (ρY * αY ε) * Polynomial.X ^ (q + 2)) (Polynomial.C 0))
          (ρY * αY ε / ((q : ℝ) + 1)) a q) (1 - (r : ℤ)))) (𝓝[>] 0) (𝓝 0) := by
  have hpi := Real.pi_pos
  have hc2 : 0 < c / 2 := by positivity
  obtain ⟨KT, hKT⟩ : ∃ K : ℝ, K = |ρY| * (C * ((2 / c) ^ q * q.factorial * (2 / c))) := ⟨_, rfl⟩
  have hKT0 : 0 ≤ KT := by rw [hKT]; positivity
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  have hHi : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IntegrableOn (fun u => u ^ q * HY ε u) (Ioi 1) := by
    filter_upwards [hHYc, hHY] with ε hcε hbε
    exact integrableOn_tail_of_bound q hc hcε hbε
  have he : ∀ Z : ℝ, 1 ≤ Z → Real.exp (-(c * Z)) ≤ Real.exp (-(c / 2 * Z)) := fun Z hZ =>
    Real.exp_le_exp.mpr (by nlinarith)
  refine pair_soft_tendsto (R := fun ε => rp (Y ε)) (HX := HX)
    (KR := fun ε Z => -ρY * ∫ u in Ioi Z, u ^ q * HY ε u) (τ := -(ρY * sY)) (C := C + KT) (c := c / 2)
    ha hq hp hpr hc2 (by linarith) ?_ hXz ?_ ?_ ?_ ?_ hμH ?_ hμα hμε htop
  · -- the product is IsPP with expansion `Apair` and `B = 0`
    filter_upwards [hXpp, hYpp] with ε hx hy
    beta_reduce
    obtain ⟨c0, c1⟩ := coeff_CX_pow_zero_one (ρY * αY ε) (k := q + 2) (by omega)
    have hr := isPP_rp_C hy c0 c1
    have h := hx.mul hr
    have hA : Polynomial.C (ρX * αX ε) * Polynomial.X ^ a * (intA (Polynomial.C (ρY * αY ε) * Polynomial.X ^ (q + 2))
        + Polynomial.C (czero (Y ε) (Polynomial.C (ρY * αY ε) * Polynomial.X ^ (q + 2)) (Polynomial.C 0)))
        = Apair ρX (αX ε) (czero (Y ε) (Polynomial.C (ρY * αY ε) * Polynomial.X ^ (q + 2)) (Polynomial.C 0))
          (ρY * αY ε / ((q : ℝ) + 1)) a q := by
      rw [intA_CXpow_succ]
      unfold Apair
      simp only [map_mul]
      rw [show a + q + 1 = a + (q + 1) by ring, pow_add Polynomial.X a (q + 1)]
      ring
    have hB : BX ε * (Polynomial.C (-0) * Polynomial.X ^ 1) = 0 := by simp
    rw [hA, hB] at h
    exact h
  · -- the Z-form of `rp Y`
    filter_upwards [hYpp, hYz, hHi, hev] with ε hy hz hi hε Z hZ
    beta_reduce
    have hz' : ∀ u, 1 ≤ u → Y ε u⁻¹ = ρY * αY ε * u ^ (q + 2)
        + ρY * u ^ (q + 2) * (sY * ε ^ (q + 1) * Sb (ε * u) + HY ε u) := by
      intro u hu
      rw [hz u hu]
      ring
    have hB0 : IsPP (Y ε) (Polynomial.C (ρY * αY ε) * Polynomial.X ^ (q + 2)) 0 := by
      have h0 : (Polynomial.C (0 : ℝ)) = 0 := map_zero _
      rw [h0] at hy
      exact hy
    have h := rp_soft_inv hε.1 hB0 hz' hi hZ
    have hcz : czero (Y ε) (Polynomial.C (ρY * αY ε) * Polynomial.X ^ (q + 2)) 0
        = czero (Y ε) (Polynomial.C (ρY * αY ε) * Polynomial.X ^ (q + 2)) (Polynomial.C 0) := by
      rw [map_zero]
    rw [h, hcz]
    show _ = _ + ρY * αY ε / ((q : ℝ) + 1) * Z ^ (q + 1) + -(ρY * sY) * Fbt q (ε * Z)
      + -ρY * ∫ u in Ioi Z, u ^ q * HY ε u
    ring
  · -- bound of `H_X`
    filter_upwards [hHX] with ε hh Z hZ
    have hKe : 0 ≤ KT * Real.exp (-(c / 2 * Z)) := by positivity
    calc |HX ε Z| ≤ C * Real.exp (-(c * Z)) := hh Z hZ
      _ ≤ C * Real.exp (-(c / 2 * Z)) := mul_le_mul_of_nonneg_left (he Z hZ) hC
      _ ≤ (C + KT) * Real.exp (-(c / 2 * Z)) := by nlinarith [Real.exp_pos (-(c / 2 * Z))]
  · -- bound of the tail
    filter_upwards [hHY] with ε hh Z hZ
    beta_reduce
    have h := abs_tail_le q hc hC (hh) hZ
    have hCe : 0 ≤ C * Real.exp (-(c / 2 * Z)) := by positivity
    calc |-ρY * ∫ u in Ioi Z, u ^ q * HY ε u| = |ρY| * |∫ u in Ioi Z, u ^ q * HY ε u| := by
          rw [abs_mul, abs_neg]
      _ ≤ |ρY| * (C * ((2 / c) ^ q * q.factorial * (2 / c)) * Real.exp (-(c / 2 * Z))) :=
          mul_le_mul_of_nonneg_left h (abs_nonneg _)
      _ = KT * Real.exp (-(c / 2 * Z)) := by rw [hKT]; ring
      _ ≤ (C + KT) * Real.exp (-(c / 2 * Z)) := by nlinarith [Real.exp_pos (-(c / 2 * Z))]
  · -- the coefficients are bounded
    filter_upwards [hbd] with ε hb
    obtain ⟨h1, h2, h3, h4⟩ := hb
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · -- the tail times `μ` tends to `0`
    intro Z hZ
    beta_reduce
    have ht := tendsto_tail q hc hC hHY hHi hHYlim hZ
    have hg : Tendsto (fun ε => C * (|ρY| * |∫ u in Ioi Z, u ^ q * HY ε u|)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (ht.abs.const_mul |ρY|).const_mul C
    refine squeeze_zero_norm' ?_ hg
    filter_upwards [hbd] with ε hb
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_right hb.2.2.2 (by positivity)

end Tower.C6
