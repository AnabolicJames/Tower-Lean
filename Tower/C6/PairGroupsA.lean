import Mathlib
import Tower.C6.RIoneZero

/-!
# Wave C6-L145: the pair groups `(D4, D4) + lE₂` and `(S2, D4) + E4d`

Tools: `tendsto_comp_three` (the soft parameter `ε = 3s`), `comp_data` (pure-power data, crude bounds and pointwise limit of a
composite soft family `X · rp Y` with `Y → 0`), and crude bounds of `D₄ = D4f(1 - 3s)` and `S₂ = lE₂(1 - 3s)`.

* `(D4, D4) + lE₂`: the single word `6144 RI₃(lE₂(t), D₄, D₄)` is hard-first, so `comp_soft_tendsto` (with `F = D₄ · rp D₄`) and
  `pm_D4D4` give **`tendsto_GDD`**: `GDD(1/3 - s) - EDD(s) → 0`, `EDD = 6144 a₂(t)/(1-2) · PMlead(D4, D4, 0)`.
* `(S2, D4) + E4d`: with `RI₁(lE₄(x)) = 0` (L144) one shuffle per letter gives (**`GSD_eq`**)
  `GSD = -18432 RI₃(E4d(t), S₂, D₄)`; `comp_soft_tendsto` (with `F = S₂ · rp D₄`, hard letter `E4d`, `k = 4`) and `pm_S2D4`
  (`μ = ε`) give **`tendsto_GSD`**: `GSD(1/3 - s) - ESD(s) → 0`; the leading coefficient of `E4d` is `s · qSD(s)` (`aE4_diff_eq`).
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

/-! ### The soft parameter -/

theorem tendsto_three_mul_nhdsGT : Tendsto (fun s : ℝ => 3 * s) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h : Tendsto (fun s : ℝ => 3 * s) (𝓝 0) (𝓝 (3 * 0)) := (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have h0 : (0 : ℝ) < s := hs
    exact Set.mem_Ioi.mpr (by linarith)

theorem tendsto_comp_three {f : ℝ → ℝ} {L : ℝ} (h : Tendsto f (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun s => f (3 * s)) (𝓝[>] 0) (𝓝 L) :=
  h.comp tendsto_three_mul_nhdsGT

/-! ### Composite soft families -/

set_option maxHeartbeats 1000000 in
/-- **Data of a composite soft family `X · rp Y`.** -/
theorem comp_data {X Y : ℝ → ℝ → ℝ} {AX BX AY : ℝ → Polynomial ℝ} {KX KY c : ℝ} {nX nY : ℕ}
    (hc : 0 < c) (hKX : 0 ≤ KX) (hKY : 0 ≤ KY)
    (hX : ∀ᶠ s in 𝓝[>] (0 : ℝ), IsPP (X s) (AX s) (BX s))
    (hAX : ∀ᶠ s in 𝓝[>] (0 : ℝ), (AX s).coeff 0 = 0 ∧ (AX s).coeff 1 = 0)
    (hY : ∀ᶠ s in 𝓝[>] (0 : ℝ), IsPP (Y s) (AY s) 0)
    (hAY : ∀ᶠ s in 𝓝[>] (0 : ℝ), (AY s).coeff 0 = 0 ∧ (AY s).coeff 1 = 0)
    (hX0 : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ y, 0 < y → y ≤ 1 → |X s y| ≤ KX * y⁻¹ ^ nX)
    (hX1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ y, 1 ≤ y → |X s y| ≤ KX)
    (hY0 : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ y, 0 < y → y ≤ 1 → |Y s y| ≤ KY * y⁻¹ ^ nY)
    (hY1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ y, 1 ≤ y → |Y s y| ≤ KY * Real.exp (-(c * y)))
    (hYlim : ∀ y, 0 < y → Tendsto (fun s => Y s y) (𝓝[>] 0) (𝓝 0)) :
    (∀ᶠ s in 𝓝[>] (0 : ℝ), IsPP (fun y => X s y * rp (Y s) y)
        (AX s * (intA (AY s) + Polynomial.C (czero (Y s) (AY s) 0))) (Polynomial.C 0))
    ∧ (∀ᶠ s in 𝓝[>] (0 : ℝ), (AX s * (intA (AY s) + Polynomial.C (czero (Y s) (AY s) 0))).coeff 0 = 0
        ∧ (AX s * (intA (AY s) + Polynomial.C (czero (Y s) (AY s) 0))).coeff 1 = 0)
    ∧ (∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ y, 0 < y → y ≤ 1 →
        |X s y * rp (Y s) y| ≤ KX * (KY + KY / c) * y⁻¹ ^ (nX + nY))
    ∧ (∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ y, 1 ≤ y →
        |X s y * rp (Y s) y| ≤ KX * (KY + KY / c) * Real.exp (-(c * y)))
    ∧ (∀ y, 0 < y → Tendsto (fun s => X s y * rp (Y s) y) (𝓝[>] 0) (𝓝 0)) := by
  have hKc : 0 ≤ KY / c := div_nonneg hKY hc.le
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hX, hY, hAY] with s hx hy ha
    have h := hx.mul (hy.isPP_rp ha.1 ha.2)
    have hB : BX s * -intB (0 : Polynomial ℝ) = Polynomial.C 0 := by simp [intB]
    rwa [hB] at h
  · filter_upwards [hAX] with s ha
    have hdvd : Polynomial.X ^ 2 ∣ AX s := by
      rw [Polynomial.X_pow_dvd_iff]
      intro d hd
      interval_cases d
      · exact ha.1
      · exact ha.2
    have hdvd' : Polynomial.X ^ 2 ∣ AX s * (intA (AY s) + Polynomial.C (czero (Y s) (AY s) 0)) :=
      dvd_mul_of_dvd_left hdvd _
    rw [Polynomial.X_pow_dvd_iff] at hdvd'
    exact ⟨hdvd' 0 (by norm_num), hdvd' 1 (by norm_num)⟩
  · filter_upwards [hY, hX0, hY0, hY1] with s hy hx0 hy0 hy1 y hya hyb
    have h1 := hx0 y hya hyb
    have h2 := abs_rp_bot_le hy hc hKY hy0 hy1 hya hyb
    have hU : 0 ≤ y⁻¹ ^ nX := pow_nonneg (inv_pos.mpr hya).le _
    rw [abs_mul, pow_add]
    calc |X s y| * |rp (Y s) y| ≤ (KX * y⁻¹ ^ nX) * ((KY + KY / c) * y⁻¹ ^ nY) :=
          mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hKX hU)
      _ = KX * (KY + KY / c) * (y⁻¹ ^ nX * y⁻¹ ^ nY) := by ring
  · filter_upwards [hY, hX1, hY1] with s hy hx1 hy1 y hy'
    have h1 := hx1 y hy'
    have h2 := abs_rp_top_le hy hc hy1 hy'
    have hE := (Real.exp_pos (-(c * y))).le
    rw [abs_mul]
    calc |X s y| * |rp (Y s) y| ≤ KX * (KY / c * Real.exp (-(c * y))) := mul_le_mul h1 h2 (abs_nonneg _) hKX
      _ ≤ KX * ((KY + KY / c) * Real.exp (-(c * y))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hE) hKX
          linarith
      _ = KX * (KY + KY / c) * Real.exp (-(c * y)) := by ring
  · intro y hy
    have hr := tendsto_rp_zero (l := 𝓝[>] (0 : ℝ)) hc hKY hY hY0 hY1 hYlim hy
    have hb : ∀ᶠ s in 𝓝[>] (0 : ℝ), |X s y| ≤ KX * max (y⁻¹ ^ nX) 1 := by
      filter_upwards [hX0, hX1] with s h0 h1
      rcases le_or_gt y 1 with hy1 | hy1
      · exact (h0 y hy hy1).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hKX)
      · exact (h1 y hy1.le).trans (le_mul_of_one_le_right hKX (le_max_right _ _))
    exact ev_bdd_mul_tendsto_zero hb hr

/-! ### Crude bounds of the soft letters -/

/-- The constant of the polynomial bound of `hT₄`. -/
noncomputable def P4c : ℝ := ((4 + 1).factorial : ℝ) / (2 * π) ^ (4 + 1) * W2 (4 + 1)

/-- The constant of the polynomial bound of `hT₂`. -/
noncomputable def P2c : ℝ := ((2 + 1).factorial : ℝ) / (2 * π) ^ (2 + 1) * W2 (2 + 1)

theorem P4c_nonneg : 0 ≤ P4c := by
  unfold P4c
  have := W2_nonneg (4 + 1)
  positivity

theorem P2c_nonneg : 0 ≤ P2c := by
  unfold P2c
  have := W2_nonneg (2 + 1)
  positivity

theorem D4f_bot (x : ℝ) {y : ℝ} (hy0 : 0 < y) : |D4f x y| ≤ 4 * (P4c + lcA 4) * y⁻¹ ^ (4 + 1) := by
  have h1 := abs_lc_le_hT 4 x hy0
  have h2 := abs_lc_le_hT 4 0 hy0
  have h3 := hT_one_le_poly 4 (by norm_num) hy0
  have hU : 0 ≤ y⁻¹ ^ (4 + 1) := pow_nonneg (inv_pos.mpr hy0).le _
  have hL := mul_nonneg (lcA_nonneg 4) hU
  have h3' : hT 4 1 y ≤ P4c * y⁻¹ ^ (4 + 1) := by unfold P4c; exact h3
  rw [D4f_eq]
  have h4 := abs_add_le (-2 * lc 4 x y) (2 * lc 4 0 y)
  rw [abs_mul, abs_mul, show |(-2 : ℝ)| = 2 by norm_num, abs_two] at h4
  nlinarith

theorem D4f_top (x : ℝ) {y : ℝ} (hy : 1 ≤ y) : |D4f x y| ≤ 4 * (P4c + lcA 4) * Real.exp (-(π * y)) := by
  have h := abs_D4f_top_exp x hy
  have hE := (Real.exp_pos (-(π * y))).le
  have h2 : 4 * lcA 4 * Real.exp (-(π * y)) ≤ 4 * (P4c + lcA 4) * Real.exp (-(π * y)) :=
    mul_le_mul_of_nonneg_right (by linarith [P4c_nonneg]) hE
  linarith

theorem D4f_top' (x : ℝ) {y : ℝ} (hy : 1 ≤ y) : |D4f x y| ≤ 4 * (P4c + lcA 4) := by
  have h := D4f_top x hy
  have he : Real.exp (-(π * y)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
  have h0 : 0 ≤ 4 * (P4c + lcA 4) := by have := P4c_nonneg; have := lcA_nonneg 4; positivity
  have h2 : 4 * (P4c + lcA 4) * Real.exp (-(π * y)) ≤ 4 * (P4c + lcA 4) := mul_le_of_le_one_right h0 he
  linarith

/-- The constant of the crude bounds of `lE₂`. -/
noncomputable def KS2 : ℝ := |(bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ)| + 2 * P2c + 2 * lcA 2

theorem KS2_nonneg : 0 ≤ KS2 := by
  unfold KS2
  have := P2c_nonneg
  have := lcA_nonneg 2
  positivity

theorem lE2_bot (x : ℝ) {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) : |lE 2 x y| ≤ KS2 * y⁻¹ ^ (2 + 1) := by
  have h1 := abs_lc_le_hT 2 x hy0
  have h3 := hT_one_le_poly 2 (by norm_num) hy0
  have h3' : hT 2 1 y ≤ P2c * y⁻¹ ^ (2 + 1) := by unfold P2c; exact h3
  have hU : 1 ≤ y⁻¹ ^ (2 + 1) := one_le_pow₀ ((one_le_inv₀ hy0).mpr hy1)
  have hB := abs_nonneg ((bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ))
  have hBU : |(bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ)| ≤ |(bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ)| * y⁻¹ ^ (2 + 1) :=
    le_mul_of_one_le_right hB hU
  have hL : 0 ≤ lcA 2 * y⁻¹ ^ (2 + 1) := mul_nonneg (lcA_nonneg 2) (by linarith)
  unfold lE KS2
  rw [sub_eq_add_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_mul, abs_two]
  nlinarith

theorem lE2_top (x : ℝ) {y : ℝ} (hy : 1 ≤ y) : |lE 2 x y| ≤ KS2 := by
  have h := abs_lE2_top x hy
  have := P2c_nonneg
  unfold KS2
  linarith

/-! ### The group `(D4, D4) + lE₂` -/

/-- The word `(lE₂, D₄, D₄)`. -/
noncomputable def GDD (t : ℝ) : ℝ := 6144 * RI3 (lE 2 t) (D4f (3 * t)) (D4f (3 * t))

/-- The explicit leading function. -/
noncomputable def EDD (s : ℝ) : ℝ :=
  6144 * (aE2 (1 / 3 - s) / (1 - ((2 : ℕ) : ℝ)) * PMlead 1 (-1) 1 (-1) (aE4 (1 - 3 * s) - (-1 / 120))
    (aE4 (1 - 3 * s) - (-1 / 120)) (-Fbt 2 0) (3 * s) 4 3 2 1)

/-- A hard-first word with a composite soft tail as a regularised Mellin transform. -/
theorem RI3_hard_first {f g h : ℝ → ℝ} (hf : IsLetter f) (hg : IsLetter g) (hh : IsLetter h) :
    RI3 f g h = Mstar (fun y => rp (fun z => g z * rp h z) y * f y) 1 := by
  have hG := hg.mul hh.hasPP_rp
  obtain ⟨A, B, hPP, c0, c1⟩ := hf.mul hG.hasPP_rp
  rw [RI3_eq_RI1, RI1_eq_Mstar hPP c0 c1]
  congr 1
  funext y
  ring

theorem D4s_data :
    (∀ᶠ s in 𝓝[>] (0 : ℝ), IsPP (D4f (1 - 3 * s))
        (Polynomial.C (1 * (aE4 (1 - 3 * s) - (-1 / 120))) * Polynomial.X ^ 4) 0)
    ∧ (∀ᶠ s in 𝓝[>] (0 : ℝ),
        (Polynomial.C (1 * (aE4 (1 - 3 * s) - (-1 / 120))) * Polynomial.X ^ 4).coeff 0 = 0
        ∧ (Polynomial.C (1 * (aE4 (1 - 3 * s) - (-1 / 120))) * Polynomial.X ^ 4).coeff 1 = 0)
    ∧ (∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ y, 0 < y → y ≤ 1 → |D4f (1 - 3 * s) y| ≤ 4 * (P4c + lcA 4) * y⁻¹ ^ (4 + 1))
    ∧ (∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ y, 1 ≤ y → |D4f (1 - 3 * s) y| ≤ 4 * (P4c + lcA 4))
    ∧ (∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ y, 1 ≤ y →
        |D4f (1 - 3 * s) y| ≤ 4 * (P4c + lcA 4) * Real.exp (-(π * y)))
    ∧ (∀ y, 0 < y → Tendsto (fun s => D4f (1 - 3 * s) y) (𝓝[>] 0) (𝓝 0)) := by
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo (0 : ℝ) (1 / 6) := Ioo_mem_nhdsGT (by norm_num)
  refine ⟨?_, Eventually.of_forall (fun s => ⟨?_, ?_⟩), Eventually.of_forall (fun s y hy0 _ => D4f_bot _ hy0),
    Eventually.of_forall (fun s y hy => D4f_top' _ hy), Eventually.of_forall (fun s y hy => D4f_top _ hy),
    fun y hy => tendsto_comp_three (tendsto_D4f_pt hy)⟩
  · filter_upwards [hev] with s hs
    have h := D4_pp (ε := 3 * s) (by linarith [hs.1]) (by linarith [hs.2])
    rwa [Polynomial.C_0] at h
  · rw [Polynomial.coeff_C_mul_X_pow]
    norm_num
  · rw [Polynomial.coeff_C_mul_X_pow]
    norm_num

set_option maxHeartbeats 1000000 in
/-- **The `(D4, D4) + lE₂` group at the cusp.** -/
theorem tendsto_GDD : Tendsto (fun s => GDD (1 / 3 - s) - EDD s) (𝓝[>] 0) (𝓝 0) := by
  have hpi := Real.pi_pos
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo (0 : ℝ) (1 / 18) := Ioo_mem_nhdsGT (by norm_num)
  have ht : Tendsto (fun s : ℝ => 1 / 3 - s) (𝓝[>] 0) (𝓝 (1 / 3)) := by
    have h := ((by fun_prop : Continuous fun s : ℝ => 1 / 3 - s).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [sub_zero] at h
  have ht1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), (1 / 3 - s) ∈ Icc (1 / 6 : ℝ) (5 / 6) := by
    filter_upwards [hev] with s hs
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have ht0 : (1 / 3 : ℝ) ∈ Icc (1 / 6 : ℝ) (5 / 6) := ⟨by norm_num, by norm_num⟩
  obtain ⟨Fe, Fe0, -, Fec⟩ := fam_lE (k := 2) (by norm_num) (⟨1, rfl⟩ : Even 2) ht ht1 ht0
  have hK2 : 0 ≤ KLet 2 (1 / 6) := Fe0.2.1
  have hκ : 0 < π * (1 / 6) / 2 := by positivity
  obtain ⟨hD, hDc, hD0, hD1', hD1, hDlim⟩ := D4s_data
  have hKD : 0 ≤ 4 * (P4c + lcA 4) := by have := P4c_nonneg; have := lcA_nonneg 4; positivity
  obtain ⟨hF, hA01, h0, h1, hlim⟩ := comp_data (X := fun s => D4f (1 - 3 * s)) (Y := fun s => D4f (1 - 3 * s))
    (AX := fun s => Polynomial.C (1 * (aE4 (1 - 3 * s) - (-1 / 120))) * Polynomial.X ^ 4) (BX := fun _ => 0)
    (AY := fun s => Polynomial.C (1 * (aE4 (1 - 3 * s) - (-1 / 120))) * Polynomial.X ^ 4)
    hpi hKD hKD hD hDc hD hDc hD0 hD1' hD0 hD1 hDlim
  have hKF : 0 ≤ 4 * (P4c + lcA 4) * (4 * (P4c + lcA 4) + 4 * (P4c + lcA 4) / π) :=
    mul_nonneg hKD (add_nonneg hKD (div_nonneg hKD hpi.le))
  have hP : ∀ᶠ s in 𝓝[>] (0 : ℝ), IsPPc (lE 2 (1 / 3 - s)) (Polynomial.C (aE2 (1 / 3 - s)) * Polynomial.X ^ 2)
      (Polynomial.C ((bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ))) (KLet 2 (1 / 6)) (π * (1 / 6) / 2) := Fe
  obtain ⟨Ca, hCa⟩ : ∃ C : ℝ, C = |aE2 (1 / 3)| + 1 + |(bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ)| := ⟨_, rfl⟩
  have hCa0 : 0 ≤ Ca := by rw [hCa]; positivity
  have hab : ∀ᶠ s in 𝓝[>] (0 : ℝ), |aE2 (1 / 3 - s)| ≤ Ca ∧ |(bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ)| ≤ Ca := by
    filter_upwards [ev_abs_le_of_tendsto Fec] with s h
    have h' : |aE2 (1 / 3 - s)| ≤ |aE2 (1 / 3)| + 1 := h
    have := abs_nonneg (aE2 (1 / 3))
    have := abs_nonneg ((bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ))
    constructor
    · rw [hCa]; linarith
    · rw [hCa]; linarith
  have hcomp := comp_soft_tendsto (F := fun s y => D4f (1 - 3 * s) y * rp (D4f (1 - 3 * s)) y)
    (P := fun s => lE 2 (1 / 3 - s)) (a := fun s => aE2 (1 / 3 - s))
    (b := fun _ => (bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ)) (k := 2)
    (by norm_num) hpi hKF hK2 hκ hCa0 hF hA01 h0 h1 hlim hP hab
  have hpm := tendsto_comp_three pm_D4D4
  have hb : ∀ᶠ s in 𝓝[>] (0 : ℝ), |aE2 (1 / 3 - s) / (1 - ((2 : ℕ) : ℝ))| ≤ Ca := by
    filter_upwards [hab] with s h
    rw [abs_div, show |(1 : ℝ) - ((2 : ℕ) : ℝ)| = 1 by norm_num, div_one]
    exact h.1
  have h2 := ev_bdd_mul_tendsto_zero hb hpm
  have h3 := (hcomp.const_mul 6144).add (h2.const_mul 6144)
  rw [mul_zero, add_zero] at h3
  refine h3.congr' ?_
  filter_upwards [hev] with s hs
  have hs0 : 0 < 1 / 3 - s := by linarith [hs.2]
  have hs1 : 1 / 3 - s < 1 := by linarith [hs.1]
  have hx0 : 0 < 1 - 3 * s := by linarith [hs.2]
  have hx1 : 1 - 3 * s < 1 := by linarith [hs.1]
  have hRI := RI3_hard_first (isLetter_lE (k := 2) (by norm_num) (⟨1, rfl⟩ : Even 2) hs0 hs1)
    (isLetter_D4f hx0 hx1) (isLetter_D4f hx0 hx1)
  have hexp : Mstar (fun y => D4f (1 - 3 * s) y * rp (D4f (1 - 3 * s)) y) (2 - ((2 : ℕ) : ℤ))
      = Mstar (fun y => D4f (1 - 3 * s) y * rp (D4f (1 - 3 * s)) y) (1 - ((1 : ℕ) : ℤ)) :=
    congrArg _ (by norm_num)
  show _ = GDD (1 / 3 - s) - EDD s
  unfold GDD EDD
  rw [show 3 * (1 / 3 - s) = 1 - 3 * s by ring, hRI]
  linear_combination (-(6144 * aE2 (1 / 3 - s) / (1 - ((2 : ℕ) : ℝ)))) * hexp

/-! ### The group `(S2, D4) + E4d` -/

/-- The four words `(S2, D4, lE₄@a)`, `(S2, lE₄@a, D4)`, `a ∈ {t, 2t}`. -/
noncomputable def GSD (t : ℝ) : ℝ :=
  18432 * RI3 (lE 2 (3 * t)) (D4f (3 * t)) (lE 4 t) - 18432 * RI3 (lE 2 (3 * t)) (D4f (3 * t)) (lE 4 (2 * t))
  + 18432 * RI3 (lE 2 (3 * t)) (lE 4 t) (D4f (3 * t)) - 18432 * RI3 (lE 2 (3 * t)) (lE 4 (2 * t)) (D4f (3 * t))

/-- The quotient `(aE₄(t) - aE₄(2t))/s` at `t = 1/3 - s`. -/
noncomputable def qSD (s : ℝ) : ℝ := -15 / 4 * s ^ 3 + 3 / 2 * s ^ 2 + 1 / 4 * s - 1 / 9

/-- The explicit leading function. -/
noncomputable def ESD (s : ℝ) : ℝ :=
  -18432 * ((aE4 (1 / 3 - s) - aE4 (2 * (1 / 3 - s))) / (1 - ((4 : ℕ) : ℝ))
    * PMlead (-1) (-1) 1 (-1) (bernoulliFun 2 (1 - 3 * s) / 2) (aE4 (1 - 3 * s) - (-1 / 120)) (-Fbt 2 0) (3 * s) 2 3 2 3)

theorem GSD_eq {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    GSD t = -18432 * RI3 (E4d t) (lE 2 (3 * t)) (D4f (3 * t)) := by
  have hS := isLetter_lE (k := 2) (by norm_num) (⟨1, rfl⟩ : Even 2) (x := 3 * t) (by linarith) (by linarith)
  have hD := isLetter_D4f (x := 3 * t) (by linarith) (by linarith)
  have h1 := isLetter_lE (k := 4) (by norm_num) (⟨2, rfl⟩ : Even 4) (x := t) ht0 (by linarith)
  have h2 := isLetter_lE (k := 4) (by norm_num) (⟨2, rfl⟩ : Even 4) (x := 2 * t) (by linarith) (by linarith)
  have z1 := RI1_lE4_zero (x := t) ht0 (by linarith)
  have z2 := RI1_lE4_zero (x := 2 * t) (by linarith) (by linarith)
  have s1 := RI3_shuffle h1 hS hD
  have s2 := RI3_shuffle h2 hS hD
  rw [z1] at s1
  rw [z2] at s2
  have hE : RI3 (E4d t) (lE 2 (3 * t)) (D4f (3 * t))
      = RI3 (lE 4 t) (lE 2 (3 * t)) (D4f (3 * t)) - RI3 (lE 4 (2 * t)) (lE 2 (3 * t)) (D4f (3 * t)) := by
    have h2' := h2.const_mul (-1)
    unfold E4d
    rw [RI3_add_left h1 h2' hS hD, RI3_const_mul_left h2 hS hD (-1)]
    ring
  rw [hE]
  unfold GSD
  linear_combination (-18432) * s1 + 18432 * s2

theorem aE4_diff_eq (s : ℝ) : aE4 (1 / 3 - s) - aE4 (2 * (1 / 3 - s)) = s * qSD s := by
  unfold aE4 qSD
  rw [bernoulliFun_four_poly, bernoulliFun_four_poly, show ((-1 : ℝ)) ^ (4 / 2) = 1 by norm_num]
  ring

theorem S2s_data :
    (∀ᶠ s in 𝓝[>] (0 : ℝ), IsPP (lE 2 (1 - 3 * s))
        (Polynomial.C ((-1) * (bernoulliFun 2 (1 - 3 * s) / 2)) * Polynomial.X ^ 2)
        (Polynomial.C ((bernoulli 2 : ℝ) / 2)))
    ∧ (∀ᶠ s in 𝓝[>] (0 : ℝ),
        (Polynomial.C ((-1) * (bernoulliFun 2 (1 - 3 * s) / 2)) * Polynomial.X ^ 2).coeff 0 = 0
        ∧ (Polynomial.C ((-1) * (bernoulliFun 2 (1 - 3 * s) / 2)) * Polynomial.X ^ 2).coeff 1 = 0)
    ∧ (∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ y, 0 < y → y ≤ 1 → |lE 2 (1 - 3 * s) y| ≤ KS2 * y⁻¹ ^ (2 + 1))
    ∧ (∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ y, 1 ≤ y → |lE 2 (1 - 3 * s) y| ≤ KS2) := by
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo (0 : ℝ) (1 / 6) := Ioo_mem_nhdsGT (by norm_num)
  refine ⟨?_, Eventually.of_forall (fun s => ⟨?_, ?_⟩), Eventually.of_forall (fun s y hy0 hy1 => lE2_bot _ hy0 hy1),
    Eventually.of_forall (fun s y hy => lE2_top _ hy)⟩
  · filter_upwards [hev] with s hs
    exact S2_pp (ε := 3 * s) (by linarith [hs.1]) (by linarith [hs.2])
  · rw [Polynomial.coeff_C_mul_X_pow]
    norm_num
  · rw [Polynomial.coeff_C_mul_X_pow]
    norm_num

set_option maxHeartbeats 1000000 in
/-- **The `(S2, D4) + E4d` group at the cusp.** -/
theorem tendsto_GSD : Tendsto (fun s => GSD (1 / 3 - s) - ESD s) (𝓝[>] 0) (𝓝 0) := by
  have hpi := Real.pi_pos
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo (0 : ℝ) (1 / 18) := Ioo_mem_nhdsGT (by norm_num)
  have hκ : 0 < π * (1 / 6) / 2 := by positivity
  obtain ⟨hD, hDc, hD0, -, hD1, hDlim⟩ := D4s_data
  obtain ⟨hS, hSc, hS0, hS1⟩ := S2s_data
  have hKD : 0 ≤ 4 * (P4c + lcA 4) := by have := P4c_nonneg; have := lcA_nonneg 4; positivity
  have hKS := KS2_nonneg
  obtain ⟨hF, hA01, h0, h1, hlim⟩ := comp_data (X := fun s => lE 2 (1 - 3 * s)) (Y := fun s => D4f (1 - 3 * s))
    (AX := fun s => Polynomial.C ((-1) * (bernoulliFun 2 (1 - 3 * s) / 2)) * Polynomial.X ^ 2)
    (BX := fun _ => Polynomial.C ((bernoulli 2 : ℝ) / 2))
    (AY := fun s => Polynomial.C (1 * (aE4 (1 - 3 * s) - (-1 / 120))) * Polynomial.X ^ 4)
    hpi hKS hKD hS hSc hD hDc hS0 hS1 hD0 hD1 hDlim
  have hKF : 0 ≤ KS2 * (4 * (P4c + lcA 4) + 4 * (P4c + lcA 4) / π) :=
    mul_nonneg hKS (add_nonneg hKD (div_nonneg hKD hpi.le))
  have hK4 : 0 ≤ KLet 4 (1 / 6) + |(-1 : ℝ)| * KLet 4 (1 / 6) := by
    have h := (isPPc_lE (k := 4) (by norm_num) (⟨2, rfl⟩ : Even 4) (δ := 1 / 6) (x := 1 / 2) (by norm_num)
      (by norm_num) (by norm_num)).2.1
    positivity
  have hP : ∀ᶠ s in 𝓝[>] (0 : ℝ), IsPPc (E4d (1 / 3 - s))
      (Polynomial.C (aE4 (1 / 3 - s) - aE4 (2 * (1 / 3 - s))) * Polynomial.X ^ 4) (Polynomial.C 0)
      (KLet 4 (1 / 6) + |(-1 : ℝ)| * KLet 4 (1 / 6)) (π * (1 / 6) / 2) := by
    filter_upwards [hev] with s hs
    exact isPPc_E4d ⟨by linarith [hs.2], by linarith [hs.1]⟩ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hqe : qSD = fun s : ℝ => -15 / 4 * s ^ 3 + 3 / 2 * s ^ 2 + 1 / 4 * s - 1 / 9 := rfl
  have hqcont : Continuous qSD := by
    rw [hqe]
    fun_prop
  have hqc : Tendsto qSD (𝓝[>] 0) (𝓝 (qSD 0)) := (hqcont.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨Ca, hCa⟩ : ∃ C : ℝ, C = |qSD 0| + 1 := ⟨_, rfl⟩
  have hCa0 : 0 ≤ Ca := by rw [hCa]; positivity
  have hab : ∀ᶠ s in 𝓝[>] (0 : ℝ), |aE4 (1 / 3 - s) - aE4 (2 * (1 / 3 - s))| ≤ Ca ∧ |(0 : ℝ)| ≤ Ca := by
    filter_upwards [ev_abs_le_of_tendsto hqc, hev] with s h hs
    refine ⟨?_, by rw [abs_zero]; exact hCa0⟩
    rw [aE4_diff_eq, abs_mul, abs_of_pos hs.1, hCa]
    have h1 : s ≤ 1 := by linarith [hs.2]
    have h2 := abs_nonneg (qSD s)
    have h3 : s * |qSD s| ≤ |qSD s| := mul_le_of_le_one_left h2 h1
    linarith
  have hcomp := comp_soft_tendsto (F := fun s y => lE 2 (1 - 3 * s) y * rp (D4f (1 - 3 * s)) y)
    (P := fun s => E4d (1 / 3 - s)) (a := fun s => aE4 (1 / 3 - s) - aE4 (2 * (1 / 3 - s)))
    (b := fun _ => 0) (k := 4)
    (by norm_num) hpi hKF hK4 hκ hCa0 hF hA01 h0 h1 hlim hP hab
  have hpm := tendsto_comp_three pm_S2D4
  have hb : ∀ᶠ s in 𝓝[>] (0 : ℝ), |qSD s / (3 * (1 - ((4 : ℕ) : ℝ)))| ≤ Ca := by
    filter_upwards [ev_abs_le_of_tendsto hqc] with s h
    rw [abs_div, show |(3 : ℝ) * (1 - ((4 : ℕ) : ℝ))| = 9 by norm_num, hCa]
    have h2 := abs_nonneg (qSD s)
    have h3 := abs_nonneg (qSD 0)
    linarith
  have h2 := ev_bdd_mul_tendsto_zero hb hpm
  have h3 := (hcomp.const_mul (-18432)).add (h2.const_mul (-18432))
  rw [mul_zero, add_zero] at h3
  refine h3.congr' ?_
  filter_upwards [hev] with s hs
  have hs0 : 0 < 1 / 3 - s := by linarith [hs.2]
  have hs1 : 1 / 3 - s < 1 / 3 := by linarith [hs.1]
  have hx0 : 0 < 1 - 3 * s := by linarith [hs.2]
  have hx1 : 1 - 3 * s < 1 := by linarith [hs.1]
  have hRI := RI3_hard_first (isLetter_E4d hs0 (by linarith)) (isLetter_lE (k := 2) (by norm_num)
    (⟨1, rfl⟩ : Even 2) hx0 hx1) (isLetter_D4f hx0 hx1)
  have hexp : Mstar (fun y => lE 2 (1 - 3 * s) y * rp (D4f (1 - 3 * s)) y) (2 - ((4 : ℕ) : ℤ))
      = Mstar (fun y => lE 2 (1 - 3 * s) y * rp (D4f (1 - 3 * s)) y) (1 - ((3 : ℕ) : ℤ)) :=
    congrArg _ (by norm_num)
  have hq := aE4_diff_eq s
  show _ = GSD (1 / 3 - s) - ESD s
  rw [GSD_eq hs0 hs1]
  unfold ESD
  rw [show 3 * (1 / 3 - s) = 1 - 3 * s by ring, hRI]
  linear_combination (18432 * (aE4 (1 / 3 - s) - aE4 (2 * (1 / 3 - s))) / (1 - ((4 : ℕ) : ℝ))) * hexp
    + (18432 * (Mstar (fun y => lE 2 (1 - 3 * s) y * rp (D4f (1 - 3 * s)) y) (1 - ((3 : ℕ) : ℤ))
      - PMlead (-1) (-1) 1 (-1) (bernoulliFun 2 (1 - 3 * s) / 2) (aE4 (1 - 3 * s) - (-1 / 120)) (-Fbt 2 0)
        (3 * s) 2 3 2 3) / (1 - ((4 : ℕ) : ℝ))) * hq

end Tower.C6
