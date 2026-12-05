import Mathlib
import Tower.C6.SoftData

/-!
# Wave C6-L141: hard letter first, composite soft factor (design v5)

For a soft family `F_s` (`IsPP` with `B = 0`, crude bounds `|F_s(y)| ≤ K y⁻ᴺ` on `(0,1]` and `≤ K e^{-cy}` on `[1,∞)`,
`F_s → 0` pointwise), the primitive `rp F_s` is again a soft family (**`abs_rp_top_le`**, **`abs_rp_bot_le`**, **`tendsto_rp_zero`**),
and for a uniform hard letter `f_s` with expansion `a_s X^k` at `0`
**`comp_soft_tendsto`**: `M*(rp F_s · f_s, 1) - a_s M*(F_s, 2-k)/(1-k) → 0`.
With `F = X · rp Y` this is the word `RI₃(f, X, Y) = M*(f · rp(X rp Y), 1)`.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

theorem abs_integral_Ioi_le_exp {F : ℝ → ℝ} {K c : ℝ} (hc : 0 < c)
    (h1 : ∀ y, 1 ≤ y → |F y| ≤ K * Real.exp (-(c * y))) {y : ℝ} (hy : 1 ≤ y) :
    |∫ u in Ioi y, F u| ≤ K / c * Real.exp (-(c * y)) := by
  have hnc : -c < 0 := by linarith
  have hg : IntegrableOn (fun u => K * Real.exp (-c * u)) (Ioi y) := (integrableOn_exp_mul_Ioi hnc y).const_mul K
  have hle : ∀ u ∈ Ioi y, ‖F u‖ ≤ K * Real.exp (-c * u) := by
    intro u hu
    rw [Real.norm_eq_abs, neg_mul]
    exact h1 u (le_trans hy (le_of_lt hu))
  have h := norm_integral_le_of_norm_le hg (ae_restrict_of_forall_mem measurableSet_Ioi hle)
  rw [integral_const_mul, integral_exp_mul_Ioi hnc y] at h
  rw [← Real.norm_eq_abs]
  calc ‖∫ u in Ioi y, F u‖ ≤ K * (-Real.exp (-c * y) / -c) := h
    _ = K / c * Real.exp (-(c * y)) := by rw [neg_div_neg_eq, neg_mul]; ring

theorem abs_rp_top_le {F : ℝ → ℝ} {A : Polynomial ℝ} {K c : ℝ} (hF : IsPP F A 0) (hc : 0 < c)
    (h1 : ∀ y, 1 ≤ y → |F y| ≤ K * Real.exp (-(c * y))) {y : ℝ} (hy : 1 ≤ y) :
    |rp F y| ≤ K / c * Real.exp (-(c * y)) := by
  rw [hF.rp_eq_integral_Ioi (by linarith)]
  exact abs_integral_Ioi_le_exp hc h1 hy

theorem abs_rp_bot_le {F : ℝ → ℝ} {A : Polynomial ℝ} {K c : ℝ} {N : ℕ} (hF : IsPP F A 0) (hc : 0 < c) (hK : 0 ≤ K)
    (h0 : ∀ y, 0 < y → y ≤ 1 → |F y| ≤ K * y⁻¹ ^ N) (h1 : ∀ y, 1 ≤ y → |F y| ≤ K * Real.exp (-(c * y)))
    {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    |rp F y| ≤ (K + K / c) * y⁻¹ ^ N := by
  rw [hF.rp_eq_integral_Ioi hy0]
  have hIy : IntegrableOn F (Ioc y 1) := (hF.integrableOn_Ioi_zero hy0).mono_set Ioc_subset_Ioi_self
  have hI1 : IntegrableOn F (Ioi 1) := hF.integrableOn_Ioi_zero one_pos
  have hsplit : ∫ t in Ioi y, F t = (∫ t in Ioc y 1, F t) + ∫ t in Ioi 1, F t := by
    rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hIy hI1, Ioc_union_Ioi_eq_Ioi hy1]
  have hyN : 1 ≤ y⁻¹ ^ N := one_le_pow₀ ((one_le_inv₀ hy0).mpr hy1)
  have hA : |∫ t in Ioc y 1, F t| ≤ K * y⁻¹ ^ N := by
    have hle : ∀ t ∈ Ioc y 1, ‖F t‖ ≤ K * y⁻¹ ^ N := by
      intro t ht
      have ht0 : 0 < t := lt_trans hy0 ht.1
      rw [Real.norm_eq_abs]
      calc |F t| ≤ K * t⁻¹ ^ N := h0 t ht0 ht.2
        _ ≤ K * y⁻¹ ^ N :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr ht0.le) (inv_anti₀ hy0 ht.1.le) N) hK
    have hg : IntegrableOn (fun _ : ℝ => K * y⁻¹ ^ N) (Ioc y 1) :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne) (hC := eNorm_ne_top)
    have h := norm_integral_le_of_norm_le hg (ae_restrict_of_forall_mem measurableSet_Ioc hle)
    rw [setIntegral_const, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul] at h
    rw [← Real.norm_eq_abs]
    calc ‖∫ t in Ioc y 1, F t‖ ≤ (1 - y) * (K * y⁻¹ ^ N) := h
      _ ≤ 1 * (K * y⁻¹ ^ N) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = K * y⁻¹ ^ N := one_mul _
  have hB : |∫ t in Ioi 1, F t| ≤ K / c := by
    have h := abs_integral_Ioi_le_exp hc h1 (le_refl 1)
    have he : Real.exp (-(c * 1)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hKc : 0 ≤ K / c := div_nonneg hK hc.le
    calc |∫ t in Ioi 1, F t| ≤ K / c * Real.exp (-(c * 1)) := h
      _ ≤ K / c * 1 := mul_le_mul_of_nonneg_left he hKc
      _ = K / c := mul_one _
  have hKc : 0 ≤ K / c := div_nonneg hK hc.le
  rw [hsplit]
  calc |(∫ t in Ioc y 1, F t) + ∫ t in Ioi 1, F t| ≤ |∫ t in Ioc y 1, F t| + |∫ t in Ioi 1, F t| := abs_add_le _ _
    _ ≤ K * y⁻¹ ^ N + K / c := add_le_add hA hB
    _ ≤ K * y⁻¹ ^ N + K / c * y⁻¹ ^ N := add_le_add_left (le_mul_of_one_le_right hKc hyN) _
    _ = (K + K / c) * y⁻¹ ^ N := by ring

/-- `rp F_s → 0` pointwise when `F_s → 0` pointwise under crude bounds. -/
theorem tendsto_rp_zero {F : ℝ → ℝ → ℝ} {A : ℝ → Polynomial ℝ} {l : Filter ℝ} [l.IsCountablyGenerated]
    {K c : ℝ} {N : ℕ} (hc : 0 < c) (hK : 0 ≤ K) (hF : ∀ᶠ s in l, IsPP (F s) (A s) 0)
    (h0 : ∀ᶠ s in l, ∀ y, 0 < y → y ≤ 1 → |F s y| ≤ K * y⁻¹ ^ N)
    (h1 : ∀ᶠ s in l, ∀ y, 1 ≤ y → |F s y| ≤ K * Real.exp (-(c * y)))
    (hlim : ∀ y, 0 < y → Tendsto (fun s => F s y) l (𝓝 0)) {y : ℝ} (hy : 0 < y) :
    Tendsto (fun s => rp (F s) y) l (𝓝 0) := by
  have hnc : -c < 0 := by linarith
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = K * (max y⁻¹ 1) ^ N * Real.exp c := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hmeas : ∀ᶠ s in l, AEStronglyMeasurable (F s) (volume.restrict (Ioi y)) := by
    filter_upwards [hF] with s hs
    exact (hs.integrableOn_Ioi_zero hy).aestronglyMeasurable
  have hbd : ∀ᶠ s in l, ∀ᵐ u ∂(volume.restrict (Ioi y)), ‖F s u‖ ≤ B * Real.exp (-c * u) := by
    filter_upwards [h0, h1] with s hs0 hs1
    refine ae_restrict_of_forall_mem measurableSet_Ioi (fun u hu => ?_)
    have hu0 : 0 < u := lt_trans hy hu
    rw [Real.norm_eq_abs]
    have hM : 1 ≤ (max y⁻¹ 1) ^ N := one_le_pow₀ (le_max_right _ _)
    rcases le_or_gt u 1 with hu1 | hu1
    · -- `u ≤ 1`: `e^{c(1-u)} ≥ 1`
      have hui : u⁻¹ ≤ max y⁻¹ 1 := le_trans (inv_anti₀ hy (le_of_lt hu)) (le_max_left _ _)
      have hpow : u⁻¹ ^ N ≤ (max y⁻¹ 1) ^ N := pow_le_pow_left₀ (inv_nonneg.mpr hu0.le) hui N
      have hexp : 1 ≤ Real.exp c * Real.exp (-c * u) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith)
      calc |F s u| ≤ K * u⁻¹ ^ N := hs0 u hu0 hu1
        _ ≤ K * (max y⁻¹ 1) ^ N := mul_le_mul_of_nonneg_left hpow hK
        _ ≤ K * (max y⁻¹ 1) ^ N * (Real.exp c * Real.exp (-c * u)) := le_mul_of_one_le_right (by positivity) hexp
        _ = B * Real.exp (-c * u) := by rw [hB]; ring
    · have hec : 1 ≤ Real.exp c := Real.one_le_exp hc.le
      calc |F s u| ≤ K * Real.exp (-(c * u)) := hs1 u hu1.le
        _ = K * 1 * 1 * Real.exp (-c * u) := by rw [neg_mul]; ring
        _ ≤ K * (max y⁻¹ 1) ^ N * Real.exp c * Real.exp (-c * u) := by
            have h2 : K * 1 ≤ K * (max y⁻¹ 1) ^ N := mul_le_mul_of_nonneg_left hM hK
            have h3 : K * 1 * 1 ≤ K * (max y⁻¹ 1) ^ N * Real.exp c :=
              mul_le_mul h2 hec zero_le_one (by positivity)
            exact mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
        _ = B * Real.exp (-c * u) := by rw [hB]
  have hint : Integrable (fun u => B * Real.exp (-c * u)) (volume.restrict (Ioi y)) :=
    (integrableOn_exp_mul_Ioi hnc y).const_mul B
  have hl : ∀ᵐ u ∂(volume.restrict (Ioi y)), Tendsto (fun s => F s u) l (𝓝 0) :=
    ae_restrict_of_forall_mem measurableSet_Ioi (fun u hu => hlim u (lt_trans hy hu))
  have h := tendsto_integral_filter_of_dominated_convergence _ hmeas hbd hint hl
  simp only [integral_zero] at h
  refine h.congr' ?_
  filter_upwards [hF] with s hs
  exact (hs.rp_eq_integral_Ioi hy).symm

/-- **Hard letter first, composite soft factor.** -/
theorem comp_soft_tendsto {F P : ℝ → ℝ → ℝ} {AF : ℝ → Polynomial ℝ} {a b : ℝ → ℝ} {k N : ℕ}
    {K c Kp κ Ca : ℝ} (hk : 2 ≤ k) (hc : 0 < c) (hK : 0 ≤ K) (hKp : 0 ≤ Kp) (hκ : 0 < κ) (hCa : 0 ≤ Ca)
    (hF : ∀ᶠ s in 𝓝[>] (0 : ℝ), IsPP (F s) (AF s) (Polynomial.C 0))
    (hA01 : ∀ᶠ s in 𝓝[>] (0 : ℝ), (AF s).coeff 0 = 0 ∧ (AF s).coeff 1 = 0)
    (h0 : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ y, 0 < y → y ≤ 1 → |F s y| ≤ K * y⁻¹ ^ N)
    (h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ y, 1 ≤ y → |F s y| ≤ K * Real.exp (-(c * y)))
    (hlim : ∀ y, 0 < y → Tendsto (fun s => F s y) (𝓝[>] 0) (𝓝 0))
    (hP : ∀ᶠ s in 𝓝[>] (0 : ℝ), IsPPc (P s) (Polynomial.C (a s) * Polynomial.X ^ k) (Polynomial.C (b s)) Kp κ)
    (hab : ∀ᶠ s in 𝓝[>] (0 : ℝ), |a s| ≤ Ca ∧ |b s| ≤ Ca) :
    Tendsto (fun s => Mstar (fun y => rp (F s) y * P s y) 1
      - a s * (Mstar (F s) (2 - (k : ℤ)) / (1 - (k : ℝ)))) (𝓝[>] 0) (𝓝 0) := by
  have hF0 : ∀ᶠ s in 𝓝[>] (0 : ℝ), IsPP (F s) (AF s) 0 := by
    filter_upwards [hF] with s hs
    have h0' : (Polynomial.C (0 : ℝ)) = 0 := map_zero _
    rw [h0'] at hs
    exact hs
  -- the primitive is a soft family
  have hR : ∀ᶠ s in 𝓝[>] (0 : ℝ), IsPP (rp (F s)) (intA (AF s) + Polynomial.C (czero (F s) (AF s) (Polynomial.C 0))) 0 := by
    filter_upwards [hF, hA01] with s hs ha
    have h := isPP_rp_C hs ha.1 ha.2
    have hB : (Polynomial.C (-(0 : ℝ)) * Polynomial.X ^ 1) = 0 := by simp
    rw [hB] at h
    exact h
  have hS := single_soft_tendsto (X := fun s => rp (F s))
    (AX := fun s => intA (AF s) + Polynomial.C (czero (F s) (AF s) (Polynomial.C 0)))
    (P := P) (AP := fun s => Polynomial.C (a s) * Polynomial.X ^ k) (BP := fun s => Polynomial.C (b s))
    (N := k) (k := N) (CX := K + K / c) (c := c) (K := Kp) (κ := κ) (CA := Ca) (CB := Ca)
    hc hκ hKp (by positivity) hCa hCa hR
    (by
      filter_upwards [hF0, h0, h1] with s hs hs0 hs1 y hy0 hy1
      exact abs_rp_bot_le hs hc hK hs0 hs1 hy0 hy1)
    (by
      filter_upwards [hF0, h1] with s hs hs1 y hy
      have h := abs_rp_top_le hs hc hs1 hy
      have hle : K / c ≤ K + K / c := le_add_of_nonneg_left hK
      exact le_trans h (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le))
    (fun y hy => tendsto_rp_zero hc hK hF0 h0 h1 hlim hy)
    hP
    (Eventually.of_forall (fun s => Polynomial.natDegree_C_mul_X_pow_le (a s) k))
    (Eventually.of_forall (fun s => by rw [Polynomial.natDegree_C]; exact Nat.zero_le _))
    (by
      filter_upwards [hab] with s hs
      exact le_trans (sum_abs_coeff_one_le (a s) k k) hs.1)
    (by
      filter_upwards [hab] with s hs
      have e : (Polynomial.C (b s)) = Polynomial.C (b s) * Polynomial.X ^ 0 := by rw [pow_zero, mul_one]
      rw [e]
      exact le_trans (sum_abs_coeff_one_le (b s) 0 k) hs.2) 1
  refine hS.congr' ?_
  filter_upwards [hF, hA01] with s hs ha
  rw [sum_coeff_one (a s) (le_refl k)]
  have hrp := Mstar_rp_eq hs ha.1 ha.2 hk
  rw [hrp]
  have hk2 : (if k = 2 then (0 : ℝ) else 0) = 0 := by split_ifs <;> rfl
  rw [hk2, add_zero]

end Tower.C6
