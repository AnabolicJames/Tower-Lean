import Mathlib
import Tower.C6.GroupD35

/-!
# Wave C6-L137: the S2 group of `f_L`

The four words of `f_L` with exactly one soft letter `S₂ = lE₂(3t)` (shape (S2,H,H)) are `55296 RI₃(S₂, E, E)` with
`E = lE₄(t) - lE₄(2t)` (**`GS2_eq`**, multilinearity), and `RI₃(S₂, E, E) = M*(S₂ · P, 1)`, `P = rp(E · rp E)`.  `S₂` does not tend to
`0` pointwise, so the single-soft theorem is generalised (**`single_soft_tendsto'`**: only `X_s (P_s - A_{P_s}(1/y)) → 0` is used) and
applied to `X = S₂ - B₂/2`, while `M*(P, 1) → 0`.  `RI₁(E) = 0` (L130) and `RI₂(E, E) = 0` kill all but the leading term:
(**`tendsto_GS2`**) `GS2(1/3 - s) - E(s) → 0`, `E = ES2 = 55296 a₁ Lead`, `a₁ = Δa (Δa/3)/6`, `Lead = C (3s)⁻⁶` from
`M*(lE₂(1-ε), -5)` (L127).
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

/-! ### The generalised single-soft theorem -/

theorem single_soft_tendsto' {X P : ℝ → ℝ → ℝ} {AX AP BP : ℝ → Polynomial ℝ} {l : Filter ℝ}
    [l.IsCountablyGenerated] {N k : ℕ} {CX c K κ CA CB : ℝ} (hc : 0 < c) (hκ : 0 < κ) (hK : 0 ≤ K)
    (hCX : 0 ≤ CX) (hCA : 0 ≤ CA) (hCB : 0 ≤ CB)
    (hX : ∀ᶠ s in l, IsPP (X s) (AX s) 0)
    (hX0 : ∀ᶠ s in l, ∀ y, 0 < y → y ≤ 1 → |X s y| ≤ CX * y⁻¹ ^ k)
    (hX1 : ∀ᶠ s in l, ∀ y, 1 ≤ y → |X s y| ≤ CX * Real.exp (-(c * y)))
    (hXPlim : ∀ y, 0 < y → Tendsto (fun s => X s y * (P s y - (AP s).eval y⁻¹)) l (𝓝 0))
    (hP : ∀ᶠ s in l, IsPPc (P s) (AP s) (BP s) K κ)
    (hNA : ∀ᶠ s in l, (AP s).natDegree ≤ N) (hNB : ∀ᶠ s in l, (BP s).natDegree ≤ N)
    (hSA : ∀ᶠ s in l, ∑ j ∈ Finset.range (N + 1), |(AP s).coeff j| ≤ CA)
    (hSB : ∀ᶠ s in l, ∑ j ∈ Finset.range (N + 1), |(BP s).coeff j| ≤ CB) (w : ℤ) :
    Tendsto (fun s => Mstar (fun y => X s y * P s y) w
      - ∑ j ∈ Finset.range (N + 1), (AP s).coeff j * Mstar (X s) (w - j)) l (𝓝 0) := by
  obtain ⟨M, hM⟩ : ∃ M : ℕ, w - 1 ≤ (M : ℤ) := ⟨(w - 1).toNat, by first | exact Int.self_le_toNat _ | omega⟩
  obtain ⟨M', hM'⟩ : ∃ M : ℕ, M = k + (1 - w).toNat := ⟨_, rfl⟩
  -- the top half
  have htop : Tendsto (fun s => ∫ y in Ioi 1, X s y * (P s y - (AP s).eval y⁻¹) * y ^ (w - 1)) l (𝓝 0) := by
    have hmeas : ∀ᶠ s in l, AEStronglyMeasurable (fun y => X s y * (P s y - (AP s).eval y⁻¹) * y ^ (w - 1)) (volume.restrict (Ioi (1 : ℝ))) := by
      filter_upwards [hX, hP] with s hs hps
      exact (((hs.1.mono (Ioi_subset_Ioi zero_le_one)).mul
        ((hps.1.mono (Ioi_subset_Ioi zero_le_one)).sub
          ((continuousOn_eval_inv (AP s)).mono (Ioi_subset_Ioi zero_le_one)))).mul
        ((continuousOn_zpow₀ (w - 1)).mono (fun y hy => (lt_trans zero_lt_one hy).ne'))).aestronglyMeasurable
        measurableSet_Ioi
    have hbd : ∀ᶠ s in l, ∀ᵐ y ∂(volume.restrict (Ioi (1 : ℝ))), ‖X s y * (P s y - (AP s).eval y⁻¹) * y ^ (w - 1)‖ ≤ CX * (CB + K + CA) * ((2 / c) ^ (N + M) * (N + M).factorial) * Real.exp (-(c / 2) * y) := by
      filter_upwards [hX1, hP, hNA, hNB, hSA, hSB] with s hs1 hps hna hnb hsa hsb
      refine ae_restrict_of_forall_mem measurableSet_Ioi (fun y hy => ?_)
      have hy1 : 1 ≤ y := le_of_lt hy
      have hy0 : 0 < y := by linarith
      have hX := hs1 y hy1
      have hPB := hps.2.2.2.2 y hy1
      have hBy := abs_eval_le hnb hsb hy1
      have hAy := abs_eval_le_one hna (inv_nonneg.mpr hy0.le) (inv_le_one_of_one_le₀ hy1)
      have hE : Real.exp (-(κ * y)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hyN : 1 ≤ y ^ N := one_le_pow₀ hy1
      have hPP : |P s y - (AP s).eval y⁻¹| ≤ (CB + K + CA) * y ^ N := by
        have a1 := abs_sub (P s y) ((AP s).eval y⁻¹)
        have a2 : |P s y| ≤ CB * y ^ N + K := by
          have := abs_sub_abs_le_abs_sub (P s y) ((BP s).eval y)
          have hKe : K * Real.exp (-(κ * y)) ≤ K := mul_le_of_le_one_right hK hE
          linarith
        nlinarith
      have hz : y ^ (w - 1) ≤ y ^ M := by
        rw [← zpow_natCast]
        exact zpow_le_zpow_right₀ hy1 hM
      have hzpos : 0 ≤ y ^ (w - 1) := zpow_nonneg hy0.le _
      have hpe := pow_mul_exp_neg_le (N + M) hc hy0.le
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hzpos]
      calc |X s y| * |P s y - (AP s).eval y⁻¹| * y ^ (w - 1)
          ≤ CX * Real.exp (-(c * y)) * ((CB + K + CA) * y ^ N) * y ^ M :=
            mul_le_mul (mul_le_mul hX hPP (abs_nonneg _) (by positivity)) hz hzpos (by positivity)
        _ = CX * (CB + K + CA) * (y ^ (N + M) * Real.exp (-(c * y))) := by rw [pow_add]; ring
        _ ≤ CX * (CB + K + CA) * ((2 / c) ^ (N + M) * (N + M).factorial * Real.exp (-(c / 2 * y))) :=
            mul_le_mul_of_nonneg_left hpe (by positivity)
        _ = CX * (CB + K + CA) * ((2 / c) ^ (N + M) * (N + M).factorial) * Real.exp (-(c / 2) * y) := by
            rw [neg_mul]; ring
    have hint : Integrable (fun y : ℝ => CX * (CB + K + CA) * ((2 / c) ^ (N + M) * (N + M).factorial) * Real.exp (-(c / 2) * y)) (volume.restrict (Ioi (1 : ℝ))) := by
      exact Integrable.const_mul (exp_neg_integrableOn_Ioi 1 (by positivity : (0 : ℝ) < c / 2)) _
    have hlim : ∀ᵐ y ∂(volume.restrict (Ioi (1 : ℝ))), Tendsto (fun s => X s y * (P s y - (AP s).eval y⁻¹) * y ^ (w - 1)) l (𝓝 0) := by
      refine ae_restrict_of_forall_mem measurableSet_Ioi (fun y hy => ?_)
      have hy0 : (0 : ℝ) < y := lt_trans one_pos hy
      have h := (hXPlim y hy0).mul_const (y ^ (w - 1))
      rw [zero_mul] at h
      exact h
    have h := tendsto_integral_filter_of_dominated_convergence _ hmeas hbd hint hlim
    simpa using h
  -- the bottom half
  have hbot : Tendsto (fun s => ∫ y in Ioc 0 1, X s y * (P s y - (AP s).eval y⁻¹) * y ^ (w - 1)) l (𝓝 0) := by
    have hmeas : ∀ᶠ s in l, AEStronglyMeasurable (fun y => X s y * (P s y - (AP s).eval y⁻¹) * y ^ (w - 1)) (volume.restrict (Ioc (0 : ℝ) 1)) := by
      filter_upwards [hX, hP] with s hs hps
      exact (((hs.1.mono Ioc_subset_Ioi_self).mul
        ((hps.1.mono Ioc_subset_Ioi_self).sub ((continuousOn_eval_inv (AP s)).mono Ioc_subset_Ioi_self))).mul
        ((continuousOn_zpow₀ (w - 1)).mono (fun y hy => hy.1.ne'))).aestronglyMeasurable measurableSet_Ioc
    have hbd : ∀ᶠ s in l, ∀ᵐ y ∂(volume.restrict (Ioc (0 : ℝ) 1)), ‖X s y * (P s y - (AP s).eval y⁻¹) * y ^ (w - 1)‖ ≤ CX * K * ((2 / κ) ^ M' * M'.factorial) := by
      filter_upwards [hX0, hP] with s hs0 hps
      refine ae_restrict_of_forall_mem measurableSet_Ioc (fun y hy => ?_)
      have hy0 : 0 < y := hy.1
      have hy1 : y ≤ 1 := hy.2
      have hu : 1 ≤ y⁻¹ := (one_le_inv₀ hy0).mpr hy1
      have hu0 : 0 ≤ y⁻¹ := (inv_pos.mpr hy0).le
      have hX := hs0 y hy0 hy1
      have hPA := hps.2.2.2.1 y hy0 hy1
      have hzpos : 0 ≤ y ^ (w - 1) := zpow_nonneg hy0.le _
      have hz : y ^ (w - 1) ≤ y⁻¹ ^ (1 - w).toNat := by
        have e : y ^ (w - 1) = y⁻¹ ^ (1 - w) := by rw [inv_zpow', neg_sub]
        rw [e, ← zpow_natCast]
        exact zpow_le_zpow_right₀ hu (by first | exact Int.self_le_toNat _ | omega)
      have hcomb : y⁻¹ ^ k * y⁻¹ ^ (1 - w).toNat ≤ y⁻¹ ^ M' := by
        rw [← pow_add, hM']
      have hkey : Real.exp (-(κ / y)) = Real.exp (-(κ * y⁻¹)) := by rw [div_eq_mul_inv]
      have hpe := pow_mul_exp_neg_le M' hκ hu0
      have hexp : Real.exp (-(κ / 2 * y⁻¹)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      have hc0 : 0 ≤ (2 / κ) ^ M' * (M'.factorial : ℝ) := by positivity
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hzpos]
      calc |X s y| * |P s y - (AP s).eval y⁻¹| * y ^ (w - 1)
          ≤ CX * y⁻¹ ^ k * (K * Real.exp (-(κ / y))) * y⁻¹ ^ (1 - w).toNat :=
            mul_le_mul (mul_le_mul hX hPA (abs_nonneg _) (by positivity)) hz hzpos (by positivity)
        _ = CX * K * ((y⁻¹ ^ k * y⁻¹ ^ (1 - w).toNat) * Real.exp (-(κ * y⁻¹))) := by rw [hkey]; ring
        _ ≤ CX * K * (y⁻¹ ^ M' * Real.exp (-(κ * y⁻¹))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcomb (Real.exp_pos _).le) (by positivity)
        _ ≤ CX * K * ((2 / κ) ^ M' * M'.factorial * Real.exp (-(κ / 2 * y⁻¹))) :=
            mul_le_mul_of_nonneg_left hpe (by positivity)
        _ ≤ CX * K * ((2 / κ) ^ M' * M'.factorial * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp hc0) (by positivity)
        _ = CX * K * ((2 / κ) ^ M' * M'.factorial) := by ring
    have hint : Integrable (fun _ : ℝ => CX * K * ((2 / κ) ^ M' * M'.factorial)) (volume.restrict (Ioc (0 : ℝ) 1)) := by
      exact integrableOn_const (hs := measure_Ioc_lt_top.ne) (hC := eNorm_ne_top)
    have hlim : ∀ᵐ y ∂(volume.restrict (Ioc (0 : ℝ) 1)), Tendsto (fun s => X s y * (P s y - (AP s).eval y⁻¹) * y ^ (w - 1)) l (𝓝 0) := by
      refine ae_restrict_of_forall_mem measurableSet_Ioc (fun y hy => ?_)
      have h := (hXPlim y hy.1).mul_const (y ^ (w - 1))
      rw [zero_mul] at h
      exact h
    have h := tendsto_integral_filter_of_dominated_convergence _ hmeas hbd hint hlim
    simpa using h
  have hsum := htop.add hbot
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [hX, hP, hNA] with s hs hps hna
  have hXP : IsPP (fun y => X s y * P s y) (AX s * AP s) 0 := by
    have h := hs.mul hps.isPP
    rw [zero_mul] at h
    exact h
  rw [hXP.Mstar_eq]
  simp only [hs.Mstar_eq]
  rw [single_soft_eq hs hps.isPP hna w]


/-! ### Closure of uniform expansions -/

theorem IsPPc.add {f g : ℝ → ℝ} {A B A' B' : Polynomial ℝ} {K K' κ : ℝ} (hf : IsPPc f A B K κ)
    (hg : IsPPc g A' B' K' κ) : IsPPc (fun y => f y + g y) (A + A') (B + B') (K + K') κ := by
  obtain ⟨hcf, hK, hκ, h0, h1⟩ := hf
  obtain ⟨hcg, hK', -, h0', h1'⟩ := hg
  refine ⟨hcf.add hcg, add_nonneg hK hK', hκ, fun y hy0 hy1 => ?_, fun y hy => ?_⟩
  · rw [Polynomial.eval_add, show f y + g y - (A.eval y⁻¹ + A'.eval y⁻¹)
        = (f y - A.eval y⁻¹) + (g y - A'.eval y⁻¹) by ring]
    calc |(f y - A.eval y⁻¹) + (g y - A'.eval y⁻¹)| ≤ |f y - A.eval y⁻¹| + |g y - A'.eval y⁻¹| := abs_add_le _ _
      _ ≤ K * Real.exp (-(κ / y)) + K' * Real.exp (-(κ / y)) := add_le_add (h0 y hy0 hy1) (h0' y hy0 hy1)
      _ = (K + K') * Real.exp (-(κ / y)) := by ring
  · rw [Polynomial.eval_add, show f y + g y - (B.eval y + B'.eval y) = (f y - B.eval y) + (g y - B'.eval y) by ring]
    calc |(f y - B.eval y) + (g y - B'.eval y)| ≤ |f y - B.eval y| + |g y - B'.eval y| := abs_add_le _ _
      _ ≤ K * Real.exp (-(κ * y)) + K' * Real.exp (-(κ * y)) := add_le_add (h1 y hy) (h1' y hy)
      _ = (K + K') * Real.exp (-(κ * y)) := by ring

theorem IsPPc.const_mul {f : ℝ → ℝ} {A B : Polynomial ℝ} {K κ : ℝ} (hf : IsPPc f A B K κ) (a : ℝ) :
    IsPPc (fun y => a * f y) (Polynomial.C a * A) (Polynomial.C a * B) (|a| * K) κ := by
  obtain ⟨hc, hK, hκ, h0, h1⟩ := hf
  refine ⟨continuousOn_const.mul hc, mul_nonneg (abs_nonneg a) hK, hκ, fun y hy0 hy1 => ?_, fun y hy => ?_⟩
  · rw [Polynomial.eval_mul, Polynomial.eval_C, ← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h0 y hy0 hy1) (abs_nonneg a)
  · rw [Polynomial.eval_mul, Polynomial.eval_C, ← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h1 y hy) (abs_nonneg a)

/-! ### The hard difference `E = lE₄(t) - lE₄(2t)` -/

/-- `E = lE₄(t) - lE₄(2t)`. -/
noncomputable def E4d (t : ℝ) : ℝ → ℝ := fun y => lE 4 t y + (-1) * lE 4 (2 * t) y

theorem isLetter_E4d {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2) : IsLetter (E4d t) :=
  (isLetter_lE (k := 4) (by norm_num) (⟨2, rfl⟩ : Even 4) ht0 (by linarith)).add
    ((isLetter_lE (k := 4) (by norm_num) (⟨2, rfl⟩ : Even 4) (x := 2 * t) (by linarith) (by linarith)).const_mul (-1))

theorem isPPc_E4d {t : ℝ} (ht : t ∈ Icc (1 / 6 : ℝ) (5 / 6)) (h2t : 2 * t ∈ Icc (1 / 6 : ℝ) (5 / 6)) :
    IsPPc (E4d t) (Polynomial.C (aE4 t - aE4 (2 * t)) * Polynomial.X ^ 4) (Polynomial.C 0)
      (KLet 4 (1 / 6) + |(-1 : ℝ)| * KLet 4 (1 / 6)) (π * (1 / 6) / 2) := by
  have h1 := isPPc_lE (k := 4) (by norm_num) (⟨2, rfl⟩ : Even 4) (δ := 1 / 6) (by norm_num) ht.1
    (by linarith [ht.2])
  have h2 := isPPc_lE (k := 4) (by norm_num) (⟨2, rfl⟩ : Even 4) (δ := 1 / 6) (by norm_num) h2t.1
    (by linarith [h2t.2])
  have h := h1.add (h2.const_mul (-1))
  have eA : Polynomial.C ((-1) ^ (4 / 2) * (bernoulliFun 4 t / ((4 : ℕ) : ℝ))) * Polynomial.X ^ 4
      + Polynomial.C (-1) * (Polynomial.C ((-1) ^ (4 / 2) * (bernoulliFun 4 (2 * t) / ((4 : ℕ) : ℝ)))
        * Polynomial.X ^ 4)
      = Polynomial.C (aE4 t - aE4 (2 * t)) * Polynomial.X ^ 4 := by
    unfold aE4
    rw [Polynomial.C_sub, show (Polynomial.C (-1 : ℝ)) = -1 by simp]
    ring
  have eB : Polynomial.C ((bernoulli 4 : ℝ) / ((4 : ℕ) : ℝ))
      + Polynomial.C (-1) * Polynomial.C ((bernoulli 4 : ℝ) / ((4 : ℕ) : ℝ)) = Polynomial.C (0 : ℝ) := by
    rw [show (Polynomial.C (-1 : ℝ)) = -1 by simp, Polynomial.C_0]
    ring
  rw [eA, eB] at h
  exact h

theorem RI1_E4d {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2) : RI1 (E4d t) = 0 := by
  have hf := isPP_lE (k := 4) (by norm_num) (⟨2, rfl⟩ : Even 4) ht0 (by linarith)
  have hg := isPP_lE (k := 4) (by norm_num) (⟨2, rfl⟩ : Even 4) (x := 2 * t) (by linarith) (by linarith)
  have hF := hf.add (hg.const_mul (-1))
  obtain ⟨a0, a1⟩ := coeff_CX_pow_zero_one (aE4 t) (k := 4) (by norm_num)
  obtain ⟨b0, b1⟩ := coeff_CX_pow_zero_one (aE4 (2 * t)) (k := 4) (by norm_num)
  have c0 : (Polynomial.C (aE4 t) * Polynomial.X ^ 4
      + Polynomial.C (-1) * (Polynomial.C (aE4 (2 * t)) * Polynomial.X ^ 4)).coeff 0 = 0 := by
    simp [Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul]
  have c1 : (Polynomial.C (aE4 t) * Polynomial.X ^ 4
      + Polynomial.C (-1) * (Polynomial.C (aE4 (2 * t)) * Polynomial.X ^ 4)).coeff 1 = 0 := by
    simp [Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul]
  have e1 : RI1 (lE 4 t) = Mstar (lE 4 t) 1 := RI1_eq_Mstar hf a0 a1
  have e2 : RI1 (lE 4 (2 * t)) = Mstar (lE 4 (2 * t)) 1 := RI1_eq_Mstar hg b0 b1
  have e3 : RI1 (E4d t) = Mstar (E4d t) 1 := RI1_eq_Mstar hF c0 c1
  have e4 : Mstar (E4d t) 1 = Mstar (lE 4 t) 1 + -1 * Mstar (lE 4 (2 * t)) 1 := by
    unfold E4d
    rw [Mstar_add ⟨_, _, hf⟩ ⟨_, _, hg.const_mul (-1)⟩, Mstar_const_mul ⟨_, _, hg⟩]
  have e5 := RI1_lE_const (k := 4) (by norm_num) (⟨2, rfl⟩ : Even 4) (x0 := t) (x := 2 * t) ht0 (by linarith)
    (by linarith) (by linarith)
  rw [e3, e4, ← e1, ← e2, e5]
  ring

theorem RI2_E4d {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2) : RI2 (E4d t) (E4d t) = 0 := by
  rw [RI2_self (isLetter_E4d ht0 ht1), RI1_E4d ht0 ht1]
  ring

theorem czH_E4d {t : ℝ} (ht : t ∈ Icc (1 / 6 : ℝ) (5 / 6)) (h2t : 2 * t ∈ Icc (1 / 6 : ℝ) (5 / 6)) :
    czH (E4d t) (aE4 t - aE4 (2 * t)) 0 4 = 0 := by
  have hf := (isPPc_E4d ht h2t).isPP
  obtain ⟨c0, c1⟩ := coeff_CX_pow_zero_one (aE4 t - aE4 (2 * t)) (k := 4) (by norm_num)
  have h := RI1_eq hf c0 c1
  rw [RI1_E4d (by linarith [ht.1]) (by linarith [h2t.2])] at h
  exact h.symm

theorem lE_one_sub (k : ℕ) (x y : ℝ) : lE k (1 - x) y = lE k x y := by
  unfold lE
  rw [lc_one_sub]

theorem E4d_third (y : ℝ) : E4d (1 / 3) y = 0 := by
  unfold E4d
  rw [show (2 : ℝ) * (1 / 3) = 1 - 1 / 3 by norm_num, lE_one_sub]
  ring

theorem rp_zero_fun {y : ℝ} (hy : 0 < y) : rp (fun _ => (0 : ℝ)) y = 0 := by
  have h := isPP_const (0 : ℝ)
  have hC : (Polynomial.C (0 : ℝ)) = 0 := map_zero _
  rw [hC] at h
  rw [h.rp_eq_integral_Ioi hy]
  exact integral_zero _ _

theorem isPPc_zero_fun {K κ : ℝ} (hK : 0 ≤ K) (hκ : 0 < κ) :
    IsPPc (fun _ => (0 : ℝ)) 0 0 K κ := by
  refine ⟨continuousOn_const, hK, hκ, fun y _ _ => ?_, fun y _ => ?_⟩ <;>
    (simp only [Polynomial.eval_zero, sub_zero, abs_zero]; exact mul_nonneg hK (Real.exp_pos _).le)

theorem MsAB_zero (w : ℤ) : MsAB (fun _ => (0 : ℝ)) 0 0 w = 0 := by
  simp [MsAB, polInf, polZero]

theorem sum_coeff_one (a : ℝ) {m N : ℕ} (hmN : m ≤ N) (F : ℕ → ℝ) :
    ∑ j ∈ Finset.range (N + 1), (Polynomial.C a * Polynomial.X ^ m).coeff j * F j = a * F m := by
  rw [Finset.sum_eq_single m]
  · rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl]
  · intro j _ hj
    rw [Polynomial.coeff_C_mul_X_pow, if_neg hj, zero_mul]
  · intro hm
    exact absurd (Finset.mem_range.mpr (by omega)) hm

/-! ### The group -/

/-- The words of `f_L` with exactly one soft letter `lE₂(3t)`. -/
noncomputable def GS2 (t : ℝ) : ℝ :=
  55296 * RI3 (lE 2 (3 * t)) (lE 4 t) (lE 4 t) - 55296 * RI3 (lE 2 (3 * t)) (lE 4 t) (lE 4 (2 * t))
  - 55296 * RI3 (lE 2 (3 * t)) (lE 4 (2 * t)) (lE 4 t) + 55296 * RI3 (lE 2 (3 * t)) (lE 4 (2 * t)) (lE 4 (2 * t))

/-- The coefficient `Δa (Δa/3)/6` of `y⁻⁶` in `rp(E · rp E)`. -/
noncomputable def a1S2 (s : ℝ) : ℝ :=
  (aE4 (1 / 3 - s) - aE4 (2 * (1 / 3 - s))) * ((aE4 (1 / 3 - s) - aE4 (2 * (1 / 3 - s))) / (((4 : ℕ) : ℝ) - 1))
    / (((4 + (4 - 1) : ℕ) : ℝ) - 1)

/-- The leading term of `M*(lE₂(1 - 3s), -5)`. -/
noncomputable def LeadS2 (s : ℝ) : ℝ :=
  -((-1) ^ (2 / 2) * (((5 + 2 - 1).factorial : ℝ) / (2 * π) ^ (5 + 2 - 1 + 1) * zr (5 + 2 - 1 + 1))
    * (3 * s) ^ (-((5 + 1 : ℕ) : ℤ)))

/-- The explicit singular function. -/
noncomputable def ES2 (s : ℝ) : ℝ := 55296 * a1S2 s * LeadS2 s

theorem GS2_eq {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    GS2 t = 55296 * RI3 (lE 2 (3 * t)) (E4d t) (E4d t) := by
  have hS := isLetter_lE (k := 2) (by norm_num) (⟨1, rfl⟩ : Even 2) (x := 3 * t) (by linarith) (by linarith)
  have hg := isLetter_lE (k := 4) (by norm_num) (⟨2, rfl⟩ : Even 4) (x := t) ht0 (by linarith)
  have hh := isLetter_lE (k := 4) (by norm_num) (⟨2, rfl⟩ : Even 4) (x := 2 * t) (by linarith) (by linarith)
  have hE := isLetter_E4d ht0 (by linarith)
  unfold GS2
  unfold E4d at hE ⊢
  rw [RI3_add_mid hS hg (hh.const_mul (-1)) hE, RI3_const_mul_mid hS hh hE (-1),
    RI3_add_right hS hg hg (hh.const_mul (-1)), RI3_const_mul_right hS hg hh (-1),
    RI3_add_right hS hh hg (hh.const_mul (-1)), RI3_const_mul_right hS hh hh (-1)]
  ring

/-- The uniform pair `P = rp(E · rp E)` with its expansions. -/
theorem isPPc_PE {t : ℝ} (ht : t ∈ Icc (1 / 6 : ℝ) (5 / 6)) (h2t : 2 * t ∈ Icc (1 / 6 : ℝ) (5 / 6))
    (hΔ : |aE4 t - aE4 (2 * t)| ≤ 1) :
    IsPPc (rp (fun z => E4d t z * rp (E4d t) z))
      (Polynomial.C ((aE4 t - aE4 (2 * t)) * ((aE4 t - aE4 (2 * t)) / (((4 : ℕ) : ℝ) - 1))
        / (((4 + (4 - 1) : ℕ) : ℝ) - 1)) * Polynomial.X ^ 6) 0
      (KFp (KLet 4 (1 / 6) + |(-1 : ℝ)| * KLet 4 (1 / 6)) (π * (1 / 6) / 2) 1 (4 + 4)
        + KFp (KLet 4 (1 / 6) + |(-1 : ℝ)| * KLet 4 (1 / 6)) (π * (1 / 6) / 2) 1 (4 + 4)
          / (min (π * (1 / 6) / 2) (π * (1 / 6) / 2) / 2))
      (min (π * (1 / 6) / 2) (π * (1 / 6) / 2) / 2) := by
  have hg := isPPc_E4d ht h2t
  have ht0 : 0 < t := by linarith [ht.1]
  have ht1 : t < 1 / 2 := by linarith [h2t.2]
  have e1 : czero (E4d t) (Polynomial.C (aE4 t - aE4 (2 * t)) * Polynomial.X ^ 4) (Polynomial.C 0) = 0 :=
    czH_E4d ht h2t
  have hG := isPPc_G (by norm_num : 2 ≤ 4) (by norm_num : 2 ≤ 4) hg hg zero_le_one hΔ hΔ
    (by simp) (by simp) (by rw [e1]; simp)
  have e2 := RI2_eq_czero_gh (by norm_num : 2 ≤ 4) (by norm_num : 2 ≤ 4) hg.isPP hg.isPP
  rw [RI2_E4d ht0 ht1] at e2
  unfold Agh Bgh czH at e2
  rw [← e2, e1] at hG
  have eA : intA (Polynomial.C (aE4 t - aE4 (2 * t)) * Polynomial.X ^ 4
      * (Polynomial.C ((aE4 t - aE4 (2 * t)) / (((4 : ℕ) : ℝ) - 1)) * Polynomial.X ^ (4 - 1)
        + Polynomial.C 0)) + Polynomial.C 0
      = Polynomial.C ((aE4 t - aE4 (2 * t)) * ((aE4 t - aE4 (2 * t)) / (((4 : ℕ) : ℝ) - 1))
        / (((4 + (4 - 1) : ℕ) : ℝ) - 1)) * Polynomial.X ^ 6 := by
    have h := AG_eq (aE4 t - aE4 (2 * t)) (aE4 t - aE4 (2 * t)) 0 (kg := 4) (kh := 4) (by norm_num) (by norm_num)
    unfold Agh at h
    rw [h]
    simp only [mul_zero, zero_div, map_zero, zero_mul, add_zero]
    try rfl
  have eB : -intB (Polynomial.C 0 * (Polynomial.C (-0) * Polynomial.X ^ 1)) = (0 : Polynomial ℝ) := by
    simp [intB_zero]
  rw [eA, eB] at hG
  exact hG

/-- **The S2 group at the cusp**: `GS2(1/3 - s) - ES2(s) → 0`. -/
theorem tendsto_GS2 : Tendsto (fun s => GS2 (1 / 3 - s) - ES2 s) (𝓝[>] 0) (𝓝 0) := by
  have hpi := Real.pi_pos
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo (0 : ℝ) (1 / 18) := Ioo_mem_nhdsGT (by norm_num)
  have ht : Tendsto (fun s : ℝ => 1 / 3 - s) (𝓝[>] 0) (𝓝 (1 / 3)) := by
    have h := ((by fun_prop : Continuous fun s : ℝ => 1 / 3 - s).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [sub_zero] at h
  have h2t : Tendsto (fun s : ℝ => 2 * (1 / 3 - s)) (𝓝[>] 0) (𝓝 (2 * (1 / 3))) := by
    have h := ((by fun_prop : Continuous fun s : ℝ => 2 * (1 / 3 - s)).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [sub_zero] at h
  have ht1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), (1 / 3 - s) ∈ Icc (1 / 6 : ℝ) (5 / 6) := by
    filter_upwards [hev] with s hs
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have h2t1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), (2 * (1 / 3 - s)) ∈ Icc (1 / 6 : ℝ) (5 / 6) := by
    filter_upwards [hev] with s hs
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have ht0 : (1 / 3 : ℝ) ∈ Icc (1 / 6 : ℝ) (5 / 6) := ⟨by norm_num, by norm_num⟩
  have h2t0 : (2 * (1 / 3) : ℝ) ∈ Icc (1 / 6 : ℝ) (5 / 6) := ⟨by norm_num, by norm_num⟩
  -- the coefficient difference tends to 0
  obtain ⟨-, -, E4l, E4c⟩ := fam_lE (k := 4) (by norm_num) (⟨2, rfl⟩ : Even 4) ht ht1 ht0
  obtain ⟨-, -, E42l, E42c⟩ := fam_lE (k := 4) (by norm_num) (⟨2, rfl⟩ : Even 4) h2t h2t1 h2t0
  have hΔ : Tendsto (fun s => aE4 (1 / 3 - s) - aE4 (2 * (1 / 3 - s))) (𝓝[>] 0) (𝓝 0) := by
    have h := E4c.sub E42c
    rw [bernoulliFun_four_two_thirds, sub_self] at h
    exact h
  have ha1 : Tendsto a1S2 (𝓝[>] 0) (𝓝 0) := by
    have h := (hΔ.mul (hΔ.div_const (((4 : ℕ) : ℝ) - 1))).div_const ((((4 + (4 - 1) : ℕ) : ℝ) - 1))
    rw [zero_div, mul_zero, zero_div] at h
    exact h
  have hΔ1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), |aE4 (1 / 3 - s) - aE4 (2 * (1 / 3 - s))| ≤ 1 := by
    filter_upwards [ev_abs_le_of_tendsto hΔ] with s hs
    simpa using hs
  -- the uniform pair P and its limit 0
  have hPc : ∀ᶠ s in 𝓝[>] (0 : ℝ), IsPPc (fun y => rp (fun z => E4d (1 / 3 - s) z * rp (E4d (1 / 3 - s)) z) y)
      (Polynomial.C (a1S2 s) * Polynomial.X ^ 6) 0
      (KFp (KLet 4 (1 / 6) + |(-1 : ℝ)| * KLet 4 (1 / 6)) (π * (1 / 6) / 2) 1 (4 + 4)
        + KFp (KLet 4 (1 / 6) + |(-1 : ℝ)| * KLet 4 (1 / 6)) (π * (1 / 6) / 2) 1 (4 + 4)
          / (min (π * (1 / 6) / 2) (π * (1 / 6) / 2) / 2))
      (min (π * (1 / 6) / 2) (π * (1 / 6) / 2) / 2) := by
    filter_upwards [ht1, h2t1, hΔ1] with s hs h2s hd
    exact isPPc_PE hs h2s hd
  have hK4 : 0 ≤ KLet 4 (1 / 6) + |(-1 : ℝ)| * KLet 4 (1 / 6) := (isPPc_E4d ht0 h2t0).2.1
  have hκ : 0 < π * (1 / 6) / 2 := by positivity
  have hm : 0 < min (π * (1 / 6) / 2) (π * (1 / 6) / 2) / 2 := by rw [min_self]; linarith
  have hKF := KFp_nonneg hK4 hκ zero_le_one (4 + 4)
  have hKP : 0 ≤ KFp (KLet 4 (1 / 6) + |(-1 : ℝ)| * KLet 4 (1 / 6)) (π * (1 / 6) / 2) 1 (4 + 4)
        + KFp (KLet 4 (1 / 6) + |(-1 : ℝ)| * KLet 4 (1 / 6)) (π * (1 / 6) / 2) 1 (4 + 4)
          / (min (π * (1 / 6) / 2) (π * (1 / 6) / 2) / 2) := add_nonneg hKF (div_nonneg hKF hm.le)
  -- pointwise: E → 0, rp E converges, so E · rp E → 0 and P = rp(E · rp E) → 0
  have hE0 := isPPc_E4d ht0 h2t0
  have hEf : ∀ᶠ s in 𝓝[>] (0 : ℝ), IsPPc (E4d (1 / 3 - s))
      (Polynomial.C (aE4 (1 / 3 - s) - aE4 (2 * (1 / 3 - s))) * Polynomial.X ^ 4) (Polynomial.C 0)
      (KLet 4 (1 / 6) + |(-1 : ℝ)| * KLet 4 (1 / 6)) (π * (1 / 6) / 2) := by
    filter_upwards [ht1, h2t1] with s hs h2s
    exact isPPc_E4d hs h2s
  have hElim : ∀ y, 0 < y → Tendsto (fun s => E4d (1 / 3 - s) y) (𝓝[>] 0) (𝓝 (E4d (1 / 3) y)) := by
    intro y hy
    unfold E4d
    exact (E4l y hy).add ((E42l y hy).const_mul (-1))
  have hEc : Tendsto (fun s => aE4 (1 / 3 - s) - aE4 (2 * (1 / 3 - s))) (𝓝[>] 0)
      (𝓝 (aE4 (1 / 3) - aE4 (2 * (1 / 3)))) := E4c.sub E42c
  have hrpE : ∀ y, 0 < y → Tendsto (fun s => rp (E4d (1 / 3 - s)) y) (𝓝[>] 0) (𝓝 (rp (E4d (1 / 3)) y)) :=
    fun y hy => tendsto_rp (N := 4) hK4 hκ hEf hE0 hElim (tendsto_coeff_one hEc 4)
      (fun j => tendsto_const_nhds)
      (Eventually.of_forall (fun s => Polynomial.natDegree_C_mul_X_pow_le _ _))
      (Eventually.of_forall (fun s => by rw [Polynomial.natDegree_C]; exact Nat.zero_le _))
      (Polynomial.natDegree_C_mul_X_pow_le _ _) (by rw [Polynomial.natDegree_C]; exact Nat.zero_le _)
      (Eventually.of_forall (fun s => ⟨coeff_CX_pow_lt _ (by norm_num), coeff_CX_pow_lt _ (by norm_num)⟩))
      ⟨coeff_CX_pow_lt _ (by norm_num), coeff_CX_pow_lt _ (by norm_num)⟩ hy
  have hFlim : ∀ y, 0 < y → Tendsto (fun s => E4d (1 / 3 - s) y * rp (E4d (1 / 3 - s)) y) (𝓝[>] 0)
      (𝓝 ((fun _ => (0 : ℝ)) y)) := by
    intro y hy
    have h := (hElim y hy).mul (hrpE y hy)
    rw [E4d_third, zero_mul] at h
    exact h
  have hFc : ∀ᶠ s in 𝓝[>] (0 : ℝ), IsPPc (fun y => E4d (1 / 3 - s) y * rp (E4d (1 / 3 - s)) y)
      (Agh (aE4 (1 / 3 - s) - aE4 (2 * (1 / 3 - s))) (aE4 (1 / 3 - s) - aE4 (2 * (1 / 3 - s))) 0 4 4) (Bgh 0 0)
      (KFp (KLet 4 (1 / 6) + |(-1 : ℝ)| * KLet 4 (1 / 6)) (π * (1 / 6) / 2) 1 (4 + 4))
      (min (π * (1 / 6) / 2) (π * (1 / 6) / 2) / 2) := by
    filter_upwards [ht1, h2t1, hΔ1] with s hs h2s hd
    have h := isPPc_gh (by norm_num : 2 ≤ 4) (by norm_num : 2 ≤ 4) (isPPc_E4d hs h2s) (isPPc_E4d hs h2s)
      zero_le_one hd hd (by simp) (by simp) (by rw [czH_E4d hs h2s]; simp)
    rw [czH_E4d hs h2s] at h
    exact h
  have hA0 : Agh 0 0 0 4 4 = 0 := by simp [Agh]
  have hB0 : Bgh 0 0 = 0 := by simp [Bgh]
  have hF0 : IsPPc (fun _ => (0 : ℝ)) (Agh 0 0 0 4 4) (Bgh 0 0)
      (KFp (KLet 4 (1 / 6) + |(-1 : ℝ)| * KLet 4 (1 / 6)) (π * (1 / 6) / 2) 1 (4 + 4))
      (min (π * (1 / 6) / 2) (π * (1 / 6) / 2) / 2) := by
    rw [hA0, hB0]
    exact isPPc_zero_fun hKF hm
  have hFA : ∀ j, Tendsto (fun s => (Agh (aE4 (1 / 3 - s) - aE4 (2 * (1 / 3 - s)))
      (aE4 (1 / 3 - s) - aE4 (2 * (1 / 3 - s))) 0 4 4).coeff j) (𝓝[>] 0) (𝓝 ((Agh 0 0 0 4 4).coeff j)) := by
    intro j
    rw [hA0, Polynomial.coeff_zero]
    have h := tendsto_coeff_two (hΔ.mul (hΔ.div_const (((4 : ℕ) : ℝ) - 1)))
      (hΔ.mul (tendsto_const_nhds (x := (0 : ℝ)))) (4 + (4 - 1)) 4 j
    have e : (Polynomial.C (0 * (0 / (((4 : ℕ) : ℝ) - 1))) * Polynomial.X ^ (4 + (4 - 1))
        + Polynomial.C (0 * 0) * Polynomial.X ^ 4).coeff j = 0 := by simp
    rw [e] at h
    refine h.congr (fun s => ?_)
    rw [Agh_eq]
  have hPlim : ∀ y, 0 < y → Tendsto (fun s => rp (fun z => E4d (1 / 3 - s) z * rp (E4d (1 / 3 - s)) z) y)
      (𝓝[>] 0) (𝓝 0) := by
    intro y hy
    have h := tendsto_rp (N := 4 + 4) hKF hm hFc hF0 hFlim hFA (fun j => tendsto_const_nhds)
      (Eventually.of_forall (fun s => by rw [Agh_eq]; exact natDegree_two_le _ _ (by norm_num) (by norm_num)))
      (Eventually.of_forall (fun s => by rw [hB0]; simp))
      (by rw [hA0]; simp) (by rw [hB0]; simp)
      (Eventually.of_forall (fun s => Agh_coeff_zero_one _ _ _ (by norm_num) 4)) (by rw [hA0]; simp) hy
    rw [rp_zero_fun hy] at h
    exact h
  -- M*(P, 1) → 0
  have hMP : Tendsto (fun s => Mstar (fun y => rp (fun z => E4d (1 / 3 - s) z * rp (E4d (1 / 3 - s)) z) y) 1)
      (𝓝[>] 0) (𝓝 0) := by
    have h := tendsto_MsAB (N := 6) hKP hm hPc (F0 := fun _ => (0 : ℝ)) (A0 := Polynomial.C 0 * Polynomial.X ^ 6)
      (B0 := 0) hPlim (tendsto_coeff_one ha1 6) (fun j => tendsto_const_nhds)
      (Eventually.of_forall (fun s => Polynomial.natDegree_C_mul_X_pow_le _ _))
      (Eventually.of_forall (fun s => by simp)) (Polynomial.natDegree_C_mul_X_pow_le _ _) (by simp) 1
    rw [show (Polynomial.C (0 : ℝ) * Polynomial.X ^ 6) = 0 by simp, MsAB_zero] at h
    refine h.congr' ?_
    filter_upwards [hPc] with s hs
    exact (hs.isPP.Mstar_eq 1).symm
  -- the soft letter minus its constant
  have hb2 : (Polynomial.C ((bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ))
      + Polynomial.C (-((bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ)))) = (0 : Polynomial ℝ) := by
    rw [← Polynomial.C_add, add_neg_cancel, Polynomial.C_0]
  have hXpp : ∀ᶠ s in 𝓝[>] (0 : ℝ), IsPP (fun y => lE 2 (1 - 3 * s) y + -((bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ)))
      (Polynomial.C (aE2 (1 - 3 * s)) * Polynomial.X ^ 2 + Polynomial.C (-((bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ)))) 0 := by
    filter_upwards [hev] with s hs
    have h := (isPP_lE (k := 2) (by norm_num) (⟨1, rfl⟩ : Even 2) (x := 1 - 3 * s) (by linarith [hs.2])
      (by linarith [hs.1])).add (isPP_const (-((bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ))))
    rw [hb2] at h
    exact h
  have hXeq : ∀ x y : ℝ, lE 2 x y + -((bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ)) = -2 * lc 2 x y := by
    intro x y
    unfold lE
    ring
  set P2 : ℝ := ((2 + 1).factorial : ℝ) / (2 * π) ^ (2 + 1) * W2 (2 + 1) with hP2
  have hP20 : 0 ≤ P2 := by rw [hP2]; have := W2_nonneg (2 + 1); positivity
  have hL2 : 0 ≤ lcA 2 := lcA_nonneg 2
  have hXPlim : ∀ y, 0 < y → Tendsto (fun s => (lE 2 (1 - 3 * s) y + -((bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ)))
      * (rp (fun z => E4d (1 / 3 - s) z * rp (E4d (1 / 3 - s)) z) y
        - (Polynomial.C (a1S2 s) * Polynomial.X ^ 6).eval y⁻¹)) (𝓝[>] 0) (𝓝 0) := by
    intro y hy
    have hlin : Tendsto (fun s : ℝ => 1 - 3 * s) (𝓝 0) (𝓝 1) := by
      have h := (by fun_prop : Continuous fun s : ℝ => 1 - 3 * s).tendsto 0
      rwa [show (1 : ℝ) - 3 * 0 = 1 by norm_num] at h
    have hXc := ((((continuous_lE_x 2 (by norm_num) hy).tendsto 1).comp hlin).add_const
      (-((bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ)))).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have hev' : Tendsto (fun s => (Polynomial.C (a1S2 s) * Polynomial.X ^ 6).eval y⁻¹) (𝓝[>] 0) (𝓝 0) := by
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      have h := ha1.mul_const (y⁻¹ ^ 6)
      rwa [zero_mul] at h
    have h := hXc.mul ((hPlim y hy).sub hev')
    rw [sub_zero, mul_zero] at h
    exact h
  have hS := single_soft_tendsto' (X := fun s y => lE 2 (1 - 3 * s) y + -((bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ)))
    (P := fun s y => rp (fun z => E4d (1 / 3 - s) z * rp (E4d (1 / 3 - s)) z) y)
    (AX := fun s => Polynomial.C (aE2 (1 - 3 * s)) * Polynomial.X ^ 2
      + Polynomial.C (-((bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ))))
    (AP := fun s => Polynomial.C (a1S2 s) * Polynomial.X ^ 6) (BP := fun _ => 0) (N := 6) (k := 2 + 1)
    (CX := 2 * (P2 + lcA 2)) (c := π) (CA := 1) (CB := 0) hpi hm hKP
    (mul_nonneg zero_le_two (add_nonneg hP20 hL2)) zero_le_one le_rfl hXpp
    (Eventually.of_forall (fun s y hy0 _ => by
      have h1 := abs_lc_le_hT 2 (1 - 3 * s) hy0
      have h2 := hT_one_le_poly 2 (by norm_num) hy0
      rw [← hP2] at h2
      have hU : 0 ≤ y⁻¹ ^ (2 + 1) := pow_nonneg (inv_pos.mpr hy0).le _
      show |lE 2 (1 - 3 * s) y + -((bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ))| ≤ 2 * (P2 + lcA 2) * y⁻¹ ^ (2 + 1)
      rw [hXeq, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
      nlinarith))
    (Eventually.of_forall (fun s y hy => by
      have h1 := abs_lc_le 2 (1 - 3 * s) hy
      have hE := (Real.exp_pos (-(π * y))).le
      show |lE 2 (1 - 3 * s) y + -((bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ))| ≤ 2 * (P2 + lcA 2) * Real.exp (-(π * y))
      rw [hXeq, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
      nlinarith))
    hXPlim hPc
    (Eventually.of_forall (fun s => Polynomial.natDegree_C_mul_X_pow_le _ _))
    (Eventually.of_forall (fun s => by simp))
    (by
      filter_upwards [ev_abs_le_of_tendsto ha1] with s hs
      refine (sum_abs_coeff_one_le _ _ _).trans ?_
      simpa using hs)
    (Eventually.of_forall (fun s => by simp))
    1
  -- the leading Mellin term of the soft letter
  have h3 : Tendsto (fun s : ℝ => 3 * s) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h : Tendsto (fun s : ℝ => 3 * s) (𝓝 0) (𝓝 (3 * 0)) := (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul 3
      rw [mul_zero] at h
      exact h.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact Set.mem_Ioi.mpr (mul_pos (by norm_num) (show (0 : ℝ) < s from hs))
  have hM : Tendsto (fun s : ℝ => Mstar (lE 2 (1 - 3 * s)) (-((5 : ℕ) : ℤ))
      + (-1) ^ (2 / 2) * (((5 + 2 - 1).factorial : ℝ) / (2 * π) ^ (5 + 2 - 1 + 1) * zr (5 + 2 - 1 + 1))
        * (3 * s) ^ (-((5 + 1 : ℕ) : ℤ))) (𝓝[>] 0)
      (𝓝 (-((-1) ^ (2 / 2)) * (((5 + 2 - 1).factorial : ℝ) / (2 * π) ^ (5 + 2 - 1 + 1) * zr (5 + 2 - 1 + 1))
        * (2 * zr (5 + 1)))) :=
    (tendsto_Mstar_lE_soft (l := 2) (by norm_num) (⟨1, rfl⟩ : Even 2) (r := 5) (by norm_num)).comp h3
  have hT2 := ha1.mul hM
  rw [zero_mul] at hT2
  have hT3 := hMP.const_mul ((bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ))
  rw [mul_zero] at hT3
  have hsum := ((hS.add hT2).add hT3).const_mul 55296
  rw [show (55296 : ℝ) * (0 + 0 + 0) = 0 by norm_num] at hsum
  refine hsum.congr' ?_
  filter_upwards [hev, hPc, hXpp] with s hs hPcs hXs
  have hs0 : 0 < 1 / 3 - s := by linarith [hs.2]
  have hs1 : 1 / 3 - s < 1 / 3 := by linarith [hs.1]
  have hx0 : 0 < 1 - 3 * s := by linarith [hs.2]
  have hx1 : 1 - 3 * s < 1 := by linarith [hs.1]
  have hS2 := isPP_lE (k := 2) (by norm_num) (⟨1, rfl⟩ : Even 2) (x := 1 - 3 * s) hx0 hx1
  obtain ⟨c0, c1⟩ := coeff_CX_pow_zero_one ((-1) ^ (2 / 2) * (bernoulliFun 2 (1 - 3 * s) / ((2 : ℕ) : ℝ)))
    (k := 2) (by norm_num)
  have hPs := hPcs.isPP
  have eR : RI3 (lE 2 (1 - 3 * s)) (E4d (1 / 3 - s)) (E4d (1 / 3 - s))
      = Mstar (fun y => lE 2 (1 - 3 * s) y * rp (fun z => E4d (1 / 3 - s) z * rp (E4d (1 / 3 - s)) z) y) 1 := by
    rw [RI3_eq_RI1]
    exact RI1_eq_Mstar (hS2.mul hPs) (coeff_mul_zero_one c0 c1).1 (coeff_mul_zero_one c0 c1).2
  have eSplit : Mstar (fun y => lE 2 (1 - 3 * s) y
        * rp (fun z => E4d (1 / 3 - s) z * rp (E4d (1 / 3 - s)) z) y) 1
      = Mstar (fun y => (lE 2 (1 - 3 * s) y + -((bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ)))
          * rp (fun z => E4d (1 / 3 - s) z * rp (E4d (1 / 3 - s)) z) y) 1
        + (bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ)
          * Mstar (fun y => rp (fun z => E4d (1 / 3 - s) z * rp (E4d (1 / 3 - s)) z) y) 1 := by
    have hXP := hXs.mul hPs
    have e : (fun y => lE 2 (1 - 3 * s) y * rp (fun z => E4d (1 / 3 - s) z * rp (E4d (1 / 3 - s)) z) y)
        = (fun y => (lE 2 (1 - 3 * s) y + -((bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ)))
            * rp (fun z => E4d (1 / 3 - s) z * rp (E4d (1 / 3 - s)) z) y
          + (bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ) * rp (fun z => E4d (1 / 3 - s) z * rp (E4d (1 / 3 - s)) z) y) :=
      funext (fun y => by ring)
    rw [e, Mstar_add ⟨_, _, hXP⟩ ⟨_, _, hPs.const_mul ((bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ))⟩,
      Mstar_const_mul ⟨_, _, hPs⟩]
  have eSum : ∑ j ∈ Finset.range (6 + 1), (Polynomial.C (a1S2 s) * Polynomial.X ^ 6).coeff j
        * Mstar (fun y => lE 2 (1 - 3 * s) y + -((bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ))) (1 - (j : ℤ))
      = a1S2 s * Mstar (fun y => lE 2 (1 - 3 * s) y + -((bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ)))
          (1 - ((6 : ℕ) : ℤ)) :=
    sum_coeff_one _ (by norm_num) (fun j => Mstar (fun y => lE 2 (1 - 3 * s) y
      + -((bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ))) (1 - (j : ℤ)))
  have eMX : Mstar (fun y => lE 2 (1 - 3 * s) y + -((bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ))) (1 - ((6 : ℕ) : ℤ))
      = Mstar (lE 2 (1 - 3 * s)) (-((5 : ℕ) : ℤ)) := by
    rw [Mstar_add ⟨_, _, hS2⟩ ⟨_, _, isPP_const (-((bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ)))⟩, Mstar_const, add_zero]
    norm_num
  rw [GS2_eq hs0 hs1, show (3 : ℝ) * (1 / 3 - s) = 1 - 3 * s by ring, eR, eSplit]
  beta_reduce
  rw [eSum, eMX]
  unfold ES2 LeadS2
  ring

end Tower.C6
