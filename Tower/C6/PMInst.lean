import Mathlib
import Tower.C6.TripleSoft

/-!
# Wave C6-L143: the six pair Mellins

The soft letters `D₃ = lO₃(1-ε)`, `D₄ = lE₄(1-ε) - lE₄(0)` and `S₂ = lE₂(1-ε)` (SoftData) satisfy the hypotheses of
`pm_tendsto` (SoftZ).  This file supplies the missing data — the constants `czero(D₃) = (ε - 1/2)/12` (`czD3`) and
`czero(D₄) = -F̃₂(0)` (`czD4`, from `RI1_D4f`), the limits of the leading coefficients, the top halves
(`top_soft_tendsto`, dominated convergence on `[1, ∞)`) — and proves the six pair-Mellin expansions
`μ(M*(X rp Y, 1 - r) - PMlead) → 0` used by the pair groups:
`pm_D3D3` (w = -2), `pm_D4D4` (w = 0), `pm_D3D4` (w = -1), `pm_D4D3` (w = -1) with `μ = 1`, and
`pm_S2D3` (w = -3), `pm_S2D4` (w = -2) with `μ = ε`.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

/-! ### The constant of `D₄` -/

theorem RI1_D4f {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : RI1 (D4f x) = -Fbt 2 0 := by
  have hf := isLetter_lE (k := 4) (by norm_num) (⟨2, rfl⟩ : Even 4) hx0 hx1
  have hg := isLetter_lE_four_zero
  have hg' := hg.const_mul (-1)
  have e1 : CTzero (rp (fun y => lE 4 x y + (-1) * lE 4 0 y))
      = CTzero (fun y => rp (lE 4 x) y + (-1) * rp (lE 4 0) y) :=
    CTzero_congr (fun y hy => by rw [hf.hasPP.rp_add hg'.hasPP hy, hg.hasPP.rp_const_mul (-1) hy])
  obtain ⟨c, hc⟩ := hg.hasPP_rp.hasCTzero
  have h := RI1_lE4_jump hx0 hx1
  unfold RI1 at h
  unfold D4f RI1
  rw [e1, CTzero_add' hf.hasPP_rp.hasCTzero ⟨-1 * c, hc.const_mul (-1)⟩, CTzero_const_mul' ⟨c, hc⟩ (-1)]
  linarith

/-! ### Generic tools -/

theorem ev_bdd_mul_tendsto_zero {k x : ℝ → ℝ} {K : ℝ} {l : Filter ℝ} (hk : ∀ᶠ ε in l, |k ε| ≤ K)
    (hx : Tendsto x l (𝓝 0)) : Tendsto (fun ε => k ε * x ε) l (𝓝 0) := by
  have hg := hx.abs.const_mul K
  rw [abs_zero, mul_zero] at hg
  refine squeeze_zero_norm' ?_ hg
  filter_upwards [hk] with ε hkε
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right hkε (abs_nonneg _)

theorem tendsto_one_sub_nhdsGT : Tendsto (fun ε : ℝ => 1 - ε) (𝓝[>] 0) (𝓝 1) := by
  have h : Tendsto (fun ε : ℝ => 1 - ε) (𝓝 0) (𝓝 (1 - 0)) := (continuous_const.sub continuous_id).tendsto 0
  rw [sub_zero] at h
  exact h.mono_left nhdsWithin_le_nhds

theorem tendsto_id_nhdsGT : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

theorem abs_mul_top_le {u v KX KY c : ℝ} (hKX : 0 ≤ KX) (hu : |u| ≤ KX) (hv : |v| ≤ KY * Real.exp (-c)) :
    |u * v| ≤ (KX * KY + 1) * Real.exp (-c) := by
  have he := Real.exp_pos (-c)
  have hv0 := abs_nonneg v
  rw [abs_mul]
  have h1 : |u| * |v| ≤ KX * (KY * Real.exp (-c)) := mul_le_mul hu hv (abs_nonneg _) hKX
  have h2 : KX * (KY * Real.exp (-c)) ≤ (KX * KY + 1) * Real.exp (-c) := by nlinarith
  linarith

/-- **Top halves of soft families.** -/
theorem top_soft_tendsto {F : ℝ → ℝ → ℝ} {μ : ℝ → ℝ} (r : ℕ) {K c : ℝ} (hc : 0 < c) (hK : 0 ≤ K)
    (hF : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ContinuousOn (F ε) (Ioi 0))
    (hb : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y, 1 ≤ y → |F ε y| ≤ K * Real.exp (-(c * y)))
    (hμ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |μ ε| ≤ K)
    (hlim : ∀ y, 1 ≤ y → Tendsto (fun ε => μ ε * F ε y) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε => μ ε * ∫ y in Ioi (1 : ℝ), F ε y * y ^ ((1 - (r : ℤ)) - 1)) (𝓝[>] 0) (𝓝 0) := by
  have hz1 : ∀ y : ℝ, 1 ≤ y → |y ^ ((1 - (r : ℤ)) - 1)| ≤ 1 := by
    intro y hy
    rw [show (1 - (r : ℤ)) - 1 = -(r : ℤ) by ring, zpow_neg, zpow_natCast,
      abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (by linarith) r))]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hy)
  have hnc : -c < 0 := by linarith
  have hint : IntegrableOn (fun y : ℝ => K * (K * Real.exp (-c * y))) (Ioi 1) :=
    ((integrableOn_exp_mul_Ioi hnc 1).const_mul K).const_mul K
  have hmeas : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (fun y => μ ε * (F ε y * y ^ ((1 - (r : ℤ)) - 1)))
      (volume.restrict (Ioi (1 : ℝ))) := by
    filter_upwards [hF] with ε hFε
    have hz : ContinuousOn (fun y : ℝ => y ^ ((1 - (r : ℤ)) - 1)) (Ioi 1) :=
      (continuousOn_zpow₀ ((1 - (r : ℤ)) - 1)).mono (fun y hy => (lt_trans one_pos hy).ne')
    have hc1 : ContinuousOn (fun y => μ ε * (F ε y * y ^ ((1 - (r : ℤ)) - 1))) (Ioi 1) :=
      continuousOn_const.mul ((hFε.mono (Ioi_subset_Ioi zero_le_one)).mul hz)
    exact hc1.aestronglyMeasurable measurableSet_Ioi
  have hbound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ y ∂(volume.restrict (Ioi (1 : ℝ))),
      ‖μ ε * (F ε y * y ^ ((1 - (r : ℤ)) - 1))‖ ≤ K * (K * Real.exp (-c * y)) := by
    filter_upwards [hb, hμ] with ε hbε hμε
    refine ae_restrict_of_forall_mem measurableSet_Ioi (fun y hy => ?_)
    have hy1 : 1 ≤ y := le_of_lt hy
    have h1 := hbε y hy1
    have h2 := hz1 y hy1
    rw [Real.norm_eq_abs, abs_mul, abs_mul, neg_mul]
    have he := Real.exp_pos (-(c * y))
    calc |μ ε| * (|F ε y| * |y ^ ((1 - (r : ℤ)) - 1)|) ≤ K * (K * Real.exp (-(c * y)) * 1) :=
          mul_le_mul hμε (mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hK he.le))
            (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hK
      _ = K * (K * Real.exp (-(c * y))) := by ring
  have hlim' : ∀ᵐ y ∂(volume.restrict (Ioi (1 : ℝ))),
      Tendsto (fun ε => μ ε * (F ε y * y ^ ((1 - (r : ℤ)) - 1))) (𝓝[>] 0) (𝓝 0) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi (fun y hy => ?_)
    have h := (hlim y (le_of_lt hy)).mul_const (y ^ ((1 - (r : ℤ)) - 1))
    rw [zero_mul] at h
    refine h.congr' (Eventually.of_forall (fun ε => ?_))
    beta_reduce
    ring
  have h := tendsto_integral_filter_of_dominated_convergence (fun y : ℝ => K * (K * Real.exp (-c * y)))
    hmeas hbound hint hlim'
  rw [integral_zero] at h
  refine h.congr' (Eventually.of_forall (fun ε => ?_))
  beta_reduce
  exact integral_const_mul _ _

/-- The leading part of a pair Mellin. -/
noncomputable def PMlead (ρX sX ρY sY αX αY cz ε : ℝ) (a p q r : ℕ) : ℝ :=
  Lpair ρX sX (-(ρY * sY)) αX cz (ρY * αY / ((q : ℝ) + 1)) ε a p q
    + polZero (Apair ρX αX cz (ρY * αY / ((q : ℝ) + 1)) a q) (1 - (r : ℤ))

set_option maxHeartbeats 1000000 in
/-- **`pm_tendsto` with convergent data.** -/
theorem pm_tendsto_lim {X Y HX HY : ℝ → ℝ → ℝ} {αX αY μ cz : ℝ → ℝ} {BX : ℝ → Polynomial ℝ} {a q r p : ℕ}
    {ρX sX ρY sY CX CY c α0 cz0 β0 μ0 : ℝ}
    (ha : 2 ≤ a) (hq : 1 ≤ q) (hp : 1 ≤ p) (hpr : a + r = p + 2) (hc : 0 < c) (hCX : 0 ≤ CX) (hCY : 0 ≤ CY)
    (hXpp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsPP (X ε) (Polynomial.C (ρX * αX ε) * Polynomial.X ^ a) (BX ε))
    (hXz : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ Z, 1 ≤ Z →
      X ε Z⁻¹ = ρX * Z ^ a * (αX ε + sX * ε ^ (a - 1) * Sb (ε * Z) + HX ε Z))
    (hYpp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsPP (Y ε) (Polynomial.C (ρY * αY ε) * Polynomial.X ^ (q + 2)) (Polynomial.C 0))
    (hYz : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ Z, 1 ≤ Z →
      Y ε Z⁻¹ = ρY * Z ^ (q + 2) * (αY ε + sY * ε ^ (q + 1) * Sb (ε * Z) + HY ε Z))
    (hHX : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ Z, 1 ≤ Z → |HX ε Z| ≤ CX * Real.exp (-(c * Z)))
    (hHY : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ Z, 1 ≤ Z → |HY ε Z| ≤ CY * Real.exp (-(c * Z)))
    (hHYc : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ContinuousOn (HY ε) (Ici 1))
    (hHYlim : ∀ Z, 1 ≤ Z → Tendsto (fun ε => HY ε Z) (𝓝[>] 0) (𝓝 0))
    (hczv : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      czero (Y ε) (Polynomial.C (ρY * αY ε) * Polynomial.X ^ (q + 2)) (Polynomial.C 0) = cz ε)
    (hα : Tendsto αX (𝓝[>] 0) (𝓝 α0)) (hcz : Tendsto cz (𝓝[>] 0) (𝓝 cz0))
    (hβ : Tendsto (fun ε => ρY * αY ε / ((q : ℝ) + 1)) (𝓝[>] 0) (𝓝 β0)) (hμ : Tendsto μ (𝓝[>] 0) (𝓝 μ0))
    (hμH : ∀ Z, 1 ≤ Z → Tendsto (fun ε => μ ε * HX ε Z) (𝓝[>] 0) (𝓝 0))
    (hμα : Tendsto (fun ε => μ ε * αX ε) (𝓝[>] 0) (𝓝 0))
    (hμε : Tendsto (fun ε => μ ε * ε ^ (a - 2)) (𝓝[>] 0) (𝓝 0))
    (htop : Tendsto (fun ε => μ ε * ∫ y in Ioi (1 : ℝ), X ε y * rp (Y ε) y * y ^ ((1 - (r : ℤ)) - 1))
      (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε => μ ε * (Mstar (fun y => X ε y * rp (Y ε) y) (1 - (r : ℤ))
      - PMlead ρX sX ρY sY (αX ε) (αY ε) (cz ε) ε a p q r)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = CX + CY + (|α0| + 1) + (|cz0| + 1) + (|β0| + 1) + (|μ0| + 1) := ⟨_, rfl⟩
  have a1 := abs_nonneg α0
  have a2 := abs_nonneg cz0
  have a3 := abs_nonneg β0
  have a4 := abs_nonneg μ0
  have hC0 : 0 ≤ C := by rw [hC]; linarith
  have hHX' : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ Z, 1 ≤ Z → |HX ε Z| ≤ C * Real.exp (-(c * Z)) := by
    filter_upwards [hHX] with ε h Z hZ
    have h1 := h Z hZ
    have h2 : CX * Real.exp (-(c * Z)) ≤ C * Real.exp (-(c * Z)) :=
      mul_le_mul_of_nonneg_right (by rw [hC]; linarith) (Real.exp_pos _).le
    linarith
  have hHY' : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ Z, 1 ≤ Z → |HY ε Z| ≤ C * Real.exp (-(c * Z)) := by
    filter_upwards [hHY] with ε h Z hZ
    have h1 := h Z hZ
    have h2 : CY * Real.exp (-(c * Z)) ≤ C * Real.exp (-(c * Z)) :=
      mul_le_mul_of_nonneg_right (by rw [hC]; linarith) (Real.exp_pos _).le
    linarith
  have hbd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |αX ε| ≤ C
      ∧ |czero (Y ε) (Polynomial.C (ρY * αY ε) * Polynomial.X ^ (q + 2)) (Polynomial.C 0)| ≤ C
      ∧ |ρY * αY ε / ((q : ℝ) + 1)| ≤ C ∧ |μ ε| ≤ C := by
    filter_upwards [ev_abs_le_of_tendsto hα, ev_abs_le_of_tendsto hcz, ev_abs_le_of_tendsto hβ,
      ev_abs_le_of_tendsto hμ, hczv] with ε h1 h2 h3 h4 h5
    rw [h5]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hC]; linarith
    · rw [hC]; linarith
    · rw [hC]; linarith
    · rw [hC]; linarith
  have h := pm_tendsto ha hq hp hpr hc hC0 hXpp hXz hYpp hYz hHX' hHY' hHYc hHYlim hbd hμH hμα hμε htop
  refine h.congr' ?_
  filter_upwards [hczv] with ε h5
  rw [h5]
  unfold PMlead
  ring

/-! ### Data of the soft letters -/

theorem tendsto_aO3 : Tendsto (fun ε : ℝ => aO3 (1 - ε)) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous (fun x : ℝ => aO3 x) := continuous_const.mul ((continuous_bernoulliFun' 3).div_const _)
  have h : Tendsto (fun ε : ℝ => aO3 (1 - ε)) (𝓝[>] 0) (𝓝 (aO3 1)) := (hc.tendsto 1).comp tendsto_one_sub_nhdsGT
  have e : aO3 1 = 0 := by
    unfold aO3
    rw [bernoulliFun_three_poly]
    norm_num
  rwa [e] at h

theorem tendsto_aE4 : Tendsto (fun ε : ℝ => aE4 (1 - ε) - (-1 / 120)) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous (fun x : ℝ => aE4 x) := continuous_const.mul ((continuous_bernoulliFun' 4).div_const _)
  have h : Tendsto (fun ε : ℝ => aE4 (1 - ε) - (-1 / 120)) (𝓝[>] 0) (𝓝 (aE4 1 - (-1 / 120))) :=
    ((hc.tendsto 1).comp tendsto_one_sub_nhdsGT).sub_const _
  have e : aE4 1 - (-1 / 120) = 0 := by
    unfold aE4
    rw [bernoulliFun_four_poly]
    norm_num
  rwa [e] at h

theorem tendsto_bS2 :
    Tendsto (fun ε : ℝ => bernoulliFun 2 (1 - ε) / 2) (𝓝[>] 0) (𝓝 (bernoulliFun 2 1 / 2)) :=
  (((continuous_bernoulliFun' 2).tendsto 1).comp tendsto_one_sub_nhdsGT).div_const _

theorem tendsto_lO3_pt {y : ℝ} (hy : 0 < y) : Tendsto (fun ε : ℝ => lO 3 (1 - ε) y) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun ε : ℝ => lO 3 (1 - ε) y) (𝓝[>] 0) (𝓝 (lO 3 1 y)) :=
    ((continuous_lO_x (k := 3) (by norm_num) hy).tendsto 1).comp tendsto_one_sub_nhdsGT
  have e : lO 3 1 y = 0 := by
    unfold lO
    rw [ls_one]
    ring
  rwa [e] at h

theorem tendsto_D4f_pt {y : ℝ} (hy : 0 < y) : Tendsto (fun ε : ℝ => D4f (1 - ε) y) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun ε : ℝ => D4f (1 - ε) y) (𝓝[>] 0) (𝓝 (lE 4 1 y + (-1) * lE 4 0 y)) :=
    (((continuous_lE_x 4 (by norm_num) hy).tendsto 1).comp tendsto_one_sub_nhdsGT).add_const _
  have e : lE 4 1 y + (-1) * lE 4 0 y = 0 := by
    unfold lE
    rw [lc_one_eq_zero]
    ring
  rwa [e] at h

theorem abs_lO3_top (x : ℝ) {y : ℝ} (hy : 1 ≤ y) : |lO 3 x y| ≤ 2 * lcA 3 := by
  have h := abs_ls_le 3 x hy
  have he : Real.exp (-(π * y)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
  have h0 := lcA_nonneg 3
  have h2 : lcA 3 * Real.exp (-(π * y)) ≤ lcA 3 := mul_le_of_le_one_right h0 he
  unfold lO
  rw [abs_mul, abs_neg, abs_two]
  linarith

theorem abs_lO3_top_exp (x : ℝ) {y : ℝ} (hy : 1 ≤ y) : |lO 3 x y| ≤ 2 * lcA 3 * Real.exp (-(π * y)) := by
  have h := abs_ls_le 3 x hy
  unfold lO
  rw [abs_mul, abs_neg, abs_two]
  linarith

theorem abs_D4f_top_exp (x : ℝ) {y : ℝ} (hy : 1 ≤ y) : |D4f x y| ≤ 4 * lcA 4 * Real.exp (-(π * y)) := by
  have h1 := abs_lc_le 4 x hy
  have h2 := abs_lc_le 4 0 hy
  rw [D4f_eq]
  have h3 := abs_add_le (-2 * lc 4 x y) (2 * lc 4 0 y)
  have e1 : |-2 * lc 4 x y| = 2 * |lc 4 x y| := by rw [abs_mul, abs_neg, abs_two]
  have e2 : |2 * lc 4 0 y| = 2 * |lc 4 0 y| := by rw [abs_mul, abs_two]
  rw [e1, e2] at h3
  linarith

theorem abs_D4f_top (x : ℝ) {y : ℝ} (hy : 1 ≤ y) : |D4f x y| ≤ 4 * lcA 4 := by
  have h := abs_D4f_top_exp x hy
  have he : Real.exp (-(π * y)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
  have h0 := lcA_nonneg 4
  have h2 : 4 * lcA 4 * Real.exp (-(π * y)) ≤ 4 * lcA 4 := mul_le_of_le_one_right (mul_nonneg (by norm_num) h0) he
  linarith

theorem abs_lE2_top (x : ℝ) {y : ℝ} (hy : 1 ≤ y) :
    |lE 2 x y| ≤ |(bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ)| + 2 * lcA 2 := by
  have h1 := abs_lc_le 2 x hy
  have he : Real.exp (-(π * y)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
  have h0 := lcA_nonneg 2
  have h2 : lcA 2 * Real.exp (-(π * y)) ≤ lcA 2 := mul_le_of_le_one_right h0 he
  unfold lE
  rw [sub_eq_add_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_mul, abs_two]
  linarith

theorem abs_rp_D3_top {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {y : ℝ} (hy : 1 ≤ y) :
    |rp (lO 3 (1 - ε)) y| ≤ 2 * lcA 3 / π * Real.exp (-(π * y)) := by
  have hpp : IsPP (lO 3 (1 - ε)) (Polynomial.C (1 * aO3 (1 - ε)) * Polynomial.X ^ 3) 0 := by
    have h := D3_pp hε0 hε1
    rwa [Polynomial.C_0] at h
  exact abs_rp_top_le hpp Real.pi_pos (fun u hu => abs_lO3_top_exp (1 - ε) hu) hy

theorem abs_rp_D4_top {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {y : ℝ} (hy : 1 ≤ y) :
    |rp (D4f (1 - ε)) y| ≤ 4 * lcA 4 / π * Real.exp (-(π * y)) := by
  have hpp : IsPP (D4f (1 - ε)) (Polynomial.C (1 * (aE4 (1 - ε) - (-1 / 120))) * Polynomial.X ^ 4) 0 := by
    have h := D4_pp hε0 hε1
    rwa [Polynomial.C_0] at h
  exact abs_rp_top_le hpp Real.pi_pos (fun u hu => abs_D4f_top_exp (1 - ε) hu) hy

theorem czD3 {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    czero (lO 3 (1 - ε)) (Polynomial.C (1 * aO3 (1 - ε)) * Polynomial.X ^ 3) (Polynomial.C 0) = (ε - 1 / 2) / 12 := by
  have hpp := D3_pp hε0 hε1
  have c0 : (Polynomial.C (1 * aO3 (1 - ε)) * Polynomial.X ^ 3).coeff 0 = 0 := by
    rw [Polynomial.coeff_C_mul_X_pow]
    norm_num
  have c1 : (Polynomial.C (1 * aO3 (1 - ε)) * Polynomial.X ^ 3).coeff 1 = 0 := by
    rw [Polynomial.coeff_C_mul_X_pow]
    norm_num
  rw [← RI1_eq hpp c0 c1, RI1_lO (k := 3) (by norm_num) (by decide) (by linarith) (by linarith)]
  norm_num [bernoulli_two_q] <;> ring

theorem czD4 {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    czero (D4f (1 - ε)) (Polynomial.C (1 * (aE4 (1 - ε) - (-1 / 120))) * Polynomial.X ^ 4) (Polynomial.C 0)
      = -Fbt 2 0 := by
  have hpp := D4_pp hε0 hε1
  have c0 : (Polynomial.C (1 * (aE4 (1 - ε) - (-1 / 120))) * Polynomial.X ^ 4).coeff 0 = 0 := by
    rw [Polynomial.coeff_C_mul_X_pow]
    norm_num
  have c1 : (Polynomial.C (1 * (aE4 (1 - ε) - (-1 / 120))) * Polynomial.X ^ 4).coeff 1 = 0 := by
    rw [Polynomial.coeff_C_mul_X_pow]
    norm_num
  rw [← RI1_eq hpp c0 c1, RI1_D4f (by linarith) (by linarith)]

/-! ### The six pair Mellins -/
set_option maxHeartbeats 1000000 in
/-- **PM(D3, D3, -2)**. -/
theorem pm_D3D3 : Tendsto (fun ε => 1 * (Mstar (fun y => lO 3 (1 - ε) y * rp (lO 3 (1 - ε)) y) (1 - ((3 : ℕ) : ℤ))
    - PMlead 1 (-1) 1 (-1) (aO3 (1 - ε)) (aO3 (1 - ε)) ((ε - 1 / 2) / 12) ε 3 4 1 3)) (𝓝[>] 0) (𝓝 0) := by
  have hpi := Real.pi_pos
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo (0 : ℝ) (1 / 2) := Ioo_mem_nhdsGT (by norm_num)
  have hXpp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsPP (lO 3 (1 - ε)) (Polynomial.C (1 * (aO3 (1 - ε))) * Polynomial.X ^ 3) (Polynomial.C 0) := by
    filter_upwards [hev] with ε hε
    exact D3_pp hε.1 (by linarith [hε.2])
  have hXz : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ Z : ℝ, 1 ≤ Z →
      lO 3 (1 - ε) Z⁻¹ = 1 * Z ^ 3 * ((aO3 (1 - ε)) + (-1) * ε ^ (3 - 1) * Sb (ε * Z) + HD3 ε Z) := by
    filter_upwards [hev] with ε hε Z hZ
    exact D3_z hε.1 (by linarith [hε.2]) (by linarith)
  have hYpp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsPP (lO 3 (1 - ε)) (Polynomial.C (1 * (aO3 (1 - ε))) * Polynomial.X ^ (1 + 2)) (Polynomial.C 0) := by
    filter_upwards [hev] with ε hε
    exact D3_pp hε.1 (by linarith [hε.2])
  have hYz : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ Z : ℝ, 1 ≤ Z →
      lO 3 (1 - ε) Z⁻¹ = 1 * Z ^ (1 + 2) * ((aO3 (1 - ε)) + (-1) * ε ^ (1 + 1) * Sb (ε * Z) + HD3 ε Z) := by
    filter_upwards [hev] with ε hε Z hZ
    exact D3_z hε.1 (by linarith [hε.2]) (by linarith)
  have hHX : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ Z : ℝ, 1 ≤ Z → |HD3 ε Z| ≤ 2 ^ (3 - 1) * (hT 3 1 (1 / 2) + hT 3 (1 / 2) (1 / 2)) * Real.exp (-(π / 2 * Z)) := by
    filter_upwards [hev] with ε hε Z hZ
    exact abs_HD3_le hε.1 hε.2.le hZ
  have hHY : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ Z : ℝ, 1 ≤ Z → |HD3 ε Z| ≤ 2 ^ (3 - 1) * (hT 3 1 (1 / 2) + hT 3 (1 / 2) (1 / 2)) * Real.exp (-(π / 2 * Z)) := by
    filter_upwards [hev] with ε hε Z hZ
    exact abs_HD3_le hε.1 hε.2.le hZ
  have hHYc : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ContinuousOn (HD3 ε) (Ici 1) := by
    filter_upwards [hev] with ε hε
    exact continuousOn_HD3 hε.1 hε.2.le
  have hHYlim : ∀ Z : ℝ, 1 ≤ Z → Tendsto (fun ε => HD3 ε Z) (𝓝[>] 0) (𝓝 0) :=
    fun Z hZ => tendsto_HD3 (by linarith)
  have hczv : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      czero (lO 3 (1 - ε)) (Polynomial.C (1 * (aO3 (1 - ε))) * Polynomial.X ^ (1 + 2)) (Polynomial.C 0) = (ε - 1 / 2) / 12 := by
    filter_upwards [hev] with ε hε
    exact czD3 hε.1 (by linarith [hε.2])
  have hcz : Tendsto (fun ε : ℝ => (ε - 1 / 2) / 12) (𝓝[>] 0) (𝓝 (((0 : ℝ) - 1 / 2) / 12)) := ((continuous_id.sub continuous_const).div_const 12).tendsto 0 |>.mono_left nhdsWithin_le_nhds
  have hβ : Tendsto (fun ε : ℝ => 1 * (aO3 (1 - ε)) / ((1 : ℕ) + 1 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have h := (tendsto_aO3.const_mul 1).div_const ((1 : ℕ) + 1 : ℝ)
    rw [mul_zero, zero_div] at h
    exact h
  have hμH : ∀ Z : ℝ, 1 ≤ Z → Tendsto (fun ε => (1 : ℝ) * HD3 ε Z) (𝓝[>] 0) (𝓝 0) := by
    intro Z hZ
    have h := (tendsto_HD3 (Z := Z) (by linarith)).const_mul 1
    rw [mul_zero] at h
    exact h
  have hμα : Tendsto (fun ε : ℝ => (1 : ℝ) * (aO3 (1 - ε))) (𝓝[>] 0) (𝓝 0) := by
    have h := tendsto_aO3.const_mul 1
    rw [mul_zero] at h
    exact h
  have hμε : Tendsto (fun ε : ℝ => (1 : ℝ) * ε ^ (3 - 2)) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun ε : ℝ => (1 : ℝ) * ε ^ (3 - 2)) (𝓝 0) (𝓝 (1 * 0 ^ (3 - 2))) :=
      (continuous_const.mul (continuous_pow (3 - 2))).tendsto 0
    rw [show (1 : ℝ) * 0 ^ (3 - 2) = 0 by norm_num] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hμ : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[>] 0) (𝓝 1) := tendsto_const_nhds
  obtain ⟨KT, hKT⟩ : ∃ K : ℝ, K = 2 * lcA 3 * (2 * lcA 3 / π) + 1 := ⟨_, rfl⟩
  have hKX : (0 : ℝ) ≤ 2 * lcA 3 := mul_nonneg (by norm_num) (lcA_nonneg 3)
  have hKY : (0 : ℝ) ≤ 2 * lcA 3 / π := div_nonneg (mul_nonneg (by norm_num) (lcA_nonneg 3)) hpi.le
  have hKT0 : 0 ≤ KT := by rw [hKT]; have := mul_nonneg hKX hKY; linarith
  have hTc : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ContinuousOn (fun y => lO 3 (1 - ε) y * rp (lO 3 (1 - ε)) y) (Ioi 0) := by
    filter_upwards [hXpp, hYpp] with ε hx hy
    have c0 : (Polynomial.C (1 * (aO3 (1 - ε))) * Polynomial.X ^ (1 + 2)).coeff 0 = 0 := by
      rw [Polynomial.coeff_C_mul_X_pow]
      norm_num
    have c1 : (Polynomial.C (1 * (aO3 (1 - ε))) * Polynomial.X ^ (1 + 2)).coeff 1 = 0 := by
      rw [Polynomial.coeff_C_mul_X_pow]
      norm_num
    exact hx.continuousOn.mul (hy.isPP_rp c0 c1).continuousOn
  have hTb : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ, 1 ≤ y →
      |lO 3 (1 - ε) y * rp (lO 3 (1 - ε)) y| ≤ KT * Real.exp (-(π * y)) := by
    filter_upwards [hev] with ε hε y hy
    rw [hKT]
    exact abs_mul_top_le hKX (abs_lO3_top _ hy) (abs_rp_D3_top hε.1 (by linarith [hε.2]) hy)
  have hRb : ∀ y : ℝ, 1 ≤ y → ∀ᶠ ε in 𝓝[>] (0 : ℝ), |rp (lO 3 (1 - ε)) y| ≤ 2 * lcA 3 / π := by
    intro y hy
    filter_upwards [hev] with ε hε
    have h := abs_rp_D3_top hε.1 (by linarith [hε.2]) hy
    have he : Real.exp (-(π * y)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h2 : 2 * lcA 3 / π * Real.exp (-(π * y)) ≤ 2 * lcA 3 / π := mul_le_of_le_one_right hKY he
    linarith
  have hTμ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |(fun _ => 1) ε| ≤ KT := by
    filter_upwards [hev] with ε hε
    have h1 : (1 : ℝ) ≤ KT := by rw [hKT]; have := mul_nonneg hKX hKY; linarith
    show |(1 : ℝ)| ≤ KT
    rw [abs_one]
    exact h1
  have hTlim : ∀ y : ℝ, 1 ≤ y → Tendsto (fun ε => (fun _ => 1) ε * (lO 3 (1 - ε) y * rp (lO 3 (1 - ε)) y)) (𝓝[>] 0) (𝓝 0) := by
    intro y hy
    have h := ev_bdd_mul_tendsto_zero (hRb y hy) (tendsto_lO3_pt (y := y) (by linarith))
    refine h.congr' (Eventually.of_forall (fun ε => ?_))
    beta_reduce
    ring
  have htop := top_soft_tendsto (F := fun ε y => lO 3 (1 - ε) y * rp (lO 3 (1 - ε)) y) (μ := (fun _ => 1)) 3 hpi hKT0 hTc hTb hTμ hTlim
  have hCX : (0 : ℝ) ≤ 2 ^ (3 - 1) * (hT 3 1 (1 / 2) + hT 3 (1 / 2) (1 / 2)) := mul_nonneg (by norm_num) (add_nonneg (hT_nonneg 3 one_pos _) (hT_nonneg 3 (by norm_num) _))
  have hCY : (0 : ℝ) ≤ 2 ^ (3 - 1) * (hT 3 1 (1 / 2) + hT 3 (1 / 2) (1 / 2)) := mul_nonneg (by norm_num) (add_nonneg (hT_nonneg 3 one_pos _) (hT_nonneg 3 (by norm_num) _))
  have h := pm_tendsto_lim (X := fun ε => lO 3 (1 - ε)) (Y := fun ε => lO 3 (1 - ε)) (HX := HD3) (HY := HD3)
    (αX := fun ε => aO3 (1 - ε)) (αY := fun ε => aO3 (1 - ε)) (μ := (fun _ => 1)) (cz := fun ε => (ε - 1 / 2) / 12)
    (BX := fun _ => Polynomial.C 0) (a := 3) (q := 1) (r := 3) (p := 4) (ρX := 1) (sX := (-1)) (ρY := 1) (sY := (-1))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by positivity) hCX hCY hXpp hXz hYpp hYz hHX hHY hHYc
    hHYlim hczv tendsto_aO3 hcz hβ hμ hμH hμα hμε htop
  refine h.congr' (Eventually.of_forall (fun ε => ?_))
  beta_reduce
  ring

set_option maxHeartbeats 1000000 in
/-- **PM(D4, D4, 0)**. -/
theorem pm_D4D4 : Tendsto (fun ε => 1 * (Mstar (fun y => D4f (1 - ε) y * rp (D4f (1 - ε)) y) (1 - ((1 : ℕ) : ℤ))
    - PMlead 1 (-1) 1 (-1) (aE4 (1 - ε) - (-1 / 120)) (aE4 (1 - ε) - (-1 / 120)) (-Fbt 2 0) ε 4 3 2 1)) (𝓝[>] 0) (𝓝 0) := by
  have hpi := Real.pi_pos
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo (0 : ℝ) (1 / 2) := Ioo_mem_nhdsGT (by norm_num)
  have hXpp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsPP (D4f (1 - ε)) (Polynomial.C (1 * (aE4 (1 - ε) - (-1 / 120))) * Polynomial.X ^ 4) (Polynomial.C 0) := by
    filter_upwards [hev] with ε hε
    exact D4_pp hε.1 (by linarith [hε.2])
  have hXz : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ Z : ℝ, 1 ≤ Z →
      D4f (1 - ε) Z⁻¹ = 1 * Z ^ 4 * ((aE4 (1 - ε) - (-1 / 120)) + (-1) * ε ^ (4 - 1) * Sb (ε * Z) + HD4 ε Z) := by
    filter_upwards [hev] with ε hε Z hZ
    exact D4_z hε.1 (by linarith [hε.2]) (by linarith)
  have hYpp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsPP (D4f (1 - ε)) (Polynomial.C (1 * (aE4 (1 - ε) - (-1 / 120))) * Polynomial.X ^ (2 + 2)) (Polynomial.C 0) := by
    filter_upwards [hev] with ε hε
    exact D4_pp hε.1 (by linarith [hε.2])
  have hYz : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ Z : ℝ, 1 ≤ Z →
      D4f (1 - ε) Z⁻¹ = 1 * Z ^ (2 + 2) * ((aE4 (1 - ε) - (-1 / 120)) + (-1) * ε ^ (2 + 1) * Sb (ε * Z) + HD4 ε Z) := by
    filter_upwards [hev] with ε hε Z hZ
    exact D4_z hε.1 (by linarith [hε.2]) (by linarith)
  have hHX : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ Z : ℝ, 1 ≤ Z → |HD4 ε Z| ≤ (10 * hT 4 1 (1 / 2) + 8 * hT 4 (1 / 2) (1 / 2)) * Real.exp (-(π / 2 * Z)) := by
    filter_upwards [hev] with ε hε Z hZ
    exact abs_HD4_le hε.1 hε.2.le hZ
  have hHY : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ Z : ℝ, 1 ≤ Z → |HD4 ε Z| ≤ (10 * hT 4 1 (1 / 2) + 8 * hT 4 (1 / 2) (1 / 2)) * Real.exp (-(π / 2 * Z)) := by
    filter_upwards [hev] with ε hε Z hZ
    exact abs_HD4_le hε.1 hε.2.le hZ
  have hHYc : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ContinuousOn (HD4 ε) (Ici 1) := by
    filter_upwards [hev] with ε hε
    exact continuousOn_HD4 hε.1 hε.2.le
  have hHYlim : ∀ Z : ℝ, 1 ≤ Z → Tendsto (fun ε => HD4 ε Z) (𝓝[>] 0) (𝓝 0) :=
    fun Z hZ => tendsto_HD4 (by linarith)
  have hczv : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      czero (D4f (1 - ε)) (Polynomial.C (1 * (aE4 (1 - ε) - (-1 / 120))) * Polynomial.X ^ (2 + 2)) (Polynomial.C 0) = -Fbt 2 0 := by
    filter_upwards [hev] with ε hε
    exact czD4 hε.1 (by linarith [hε.2])
  have hcz : Tendsto (fun ε : ℝ => -Fbt 2 0) (𝓝[>] 0) (𝓝 (-Fbt 2 0)) := tendsto_const_nhds
  have hβ : Tendsto (fun ε : ℝ => 1 * (aE4 (1 - ε) - (-1 / 120)) / ((2 : ℕ) + 1 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have h := (tendsto_aE4.const_mul 1).div_const ((2 : ℕ) + 1 : ℝ)
    rw [mul_zero, zero_div] at h
    exact h
  have hμH : ∀ Z : ℝ, 1 ≤ Z → Tendsto (fun ε => (1 : ℝ) * HD4 ε Z) (𝓝[>] 0) (𝓝 0) := by
    intro Z hZ
    have h := (tendsto_HD4 (Z := Z) (by linarith)).const_mul 1
    rw [mul_zero] at h
    exact h
  have hμα : Tendsto (fun ε : ℝ => (1 : ℝ) * (aE4 (1 - ε) - (-1 / 120))) (𝓝[>] 0) (𝓝 0) := by
    have h := tendsto_aE4.const_mul 1
    rw [mul_zero] at h
    exact h
  have hμε : Tendsto (fun ε : ℝ => (1 : ℝ) * ε ^ (4 - 2)) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun ε : ℝ => (1 : ℝ) * ε ^ (4 - 2)) (𝓝 0) (𝓝 (1 * 0 ^ (4 - 2))) :=
      (continuous_const.mul (continuous_pow (4 - 2))).tendsto 0
    rw [show (1 : ℝ) * 0 ^ (4 - 2) = 0 by norm_num] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hμ : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[>] 0) (𝓝 1) := tendsto_const_nhds
  obtain ⟨KT, hKT⟩ : ∃ K : ℝ, K = 4 * lcA 4 * (4 * lcA 4 / π) + 1 := ⟨_, rfl⟩
  have hKX : (0 : ℝ) ≤ 4 * lcA 4 := mul_nonneg (by norm_num) (lcA_nonneg 4)
  have hKY : (0 : ℝ) ≤ 4 * lcA 4 / π := div_nonneg (mul_nonneg (by norm_num) (lcA_nonneg 4)) hpi.le
  have hKT0 : 0 ≤ KT := by rw [hKT]; have := mul_nonneg hKX hKY; linarith
  have hTc : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ContinuousOn (fun y => D4f (1 - ε) y * rp (D4f (1 - ε)) y) (Ioi 0) := by
    filter_upwards [hXpp, hYpp] with ε hx hy
    have c0 : (Polynomial.C (1 * (aE4 (1 - ε) - (-1 / 120))) * Polynomial.X ^ (2 + 2)).coeff 0 = 0 := by
      rw [Polynomial.coeff_C_mul_X_pow]
      norm_num
    have c1 : (Polynomial.C (1 * (aE4 (1 - ε) - (-1 / 120))) * Polynomial.X ^ (2 + 2)).coeff 1 = 0 := by
      rw [Polynomial.coeff_C_mul_X_pow]
      norm_num
    exact hx.continuousOn.mul (hy.isPP_rp c0 c1).continuousOn
  have hTb : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ, 1 ≤ y →
      |D4f (1 - ε) y * rp (D4f (1 - ε)) y| ≤ KT * Real.exp (-(π * y)) := by
    filter_upwards [hev] with ε hε y hy
    rw [hKT]
    exact abs_mul_top_le hKX (abs_D4f_top _ hy) (abs_rp_D4_top hε.1 (by linarith [hε.2]) hy)
  have hRb : ∀ y : ℝ, 1 ≤ y → ∀ᶠ ε in 𝓝[>] (0 : ℝ), |rp (D4f (1 - ε)) y| ≤ 4 * lcA 4 / π := by
    intro y hy
    filter_upwards [hev] with ε hε
    have h := abs_rp_D4_top hε.1 (by linarith [hε.2]) hy
    have he : Real.exp (-(π * y)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h2 : 4 * lcA 4 / π * Real.exp (-(π * y)) ≤ 4 * lcA 4 / π := mul_le_of_le_one_right hKY he
    linarith
  have hTμ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |(fun _ => 1) ε| ≤ KT := by
    filter_upwards [hev] with ε hε
    have h1 : (1 : ℝ) ≤ KT := by rw [hKT]; have := mul_nonneg hKX hKY; linarith
    show |(1 : ℝ)| ≤ KT
    rw [abs_one]
    exact h1
  have hTlim : ∀ y : ℝ, 1 ≤ y → Tendsto (fun ε => (fun _ => 1) ε * (D4f (1 - ε) y * rp (D4f (1 - ε)) y)) (𝓝[>] 0) (𝓝 0) := by
    intro y hy
    have h := ev_bdd_mul_tendsto_zero (hRb y hy) (tendsto_D4f_pt (y := y) (by linarith))
    refine h.congr' (Eventually.of_forall (fun ε => ?_))
    beta_reduce
    ring
  have htop := top_soft_tendsto (F := fun ε y => D4f (1 - ε) y * rp (D4f (1 - ε)) y) (μ := (fun _ => 1)) 1 hpi hKT0 hTc hTb hTμ hTlim
  have hCX : (0 : ℝ) ≤ (10 * hT 4 1 (1 / 2) + 8 * hT 4 (1 / 2) (1 / 2)) := add_nonneg (mul_nonneg (by norm_num) (hT_nonneg 4 one_pos _)) (mul_nonneg (by norm_num) (hT_nonneg 4 (by norm_num) _))
  have hCY : (0 : ℝ) ≤ (10 * hT 4 1 (1 / 2) + 8 * hT 4 (1 / 2) (1 / 2)) := add_nonneg (mul_nonneg (by norm_num) (hT_nonneg 4 one_pos _)) (mul_nonneg (by norm_num) (hT_nonneg 4 (by norm_num) _))
  have h := pm_tendsto_lim (X := fun ε => D4f (1 - ε)) (Y := fun ε => D4f (1 - ε)) (HX := HD4) (HY := HD4)
    (αX := fun ε => aE4 (1 - ε) - (-1 / 120)) (αY := fun ε => aE4 (1 - ε) - (-1 / 120)) (μ := (fun _ => 1)) (cz := fun ε => -Fbt 2 0)
    (BX := fun _ => Polynomial.C 0) (a := 4) (q := 2) (r := 1) (p := 3) (ρX := 1) (sX := (-1)) (ρY := 1) (sY := (-1))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by positivity) hCX hCY hXpp hXz hYpp hYz hHX hHY hHYc
    hHYlim hczv tendsto_aE4 hcz hβ hμ hμH hμα hμε htop
  refine h.congr' (Eventually.of_forall (fun ε => ?_))
  beta_reduce
  ring

set_option maxHeartbeats 1000000 in
/-- **PM(D3, D4, -1)**. -/
theorem pm_D3D4 : Tendsto (fun ε => 1 * (Mstar (fun y => lO 3 (1 - ε) y * rp (D4f (1 - ε)) y) (1 - ((2 : ℕ) : ℤ))
    - PMlead 1 (-1) 1 (-1) (aO3 (1 - ε)) (aE4 (1 - ε) - (-1 / 120)) (-Fbt 2 0) ε 3 3 2 2)) (𝓝[>] 0) (𝓝 0) := by
  have hpi := Real.pi_pos
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo (0 : ℝ) (1 / 2) := Ioo_mem_nhdsGT (by norm_num)
  have hXpp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsPP (lO 3 (1 - ε)) (Polynomial.C (1 * (aO3 (1 - ε))) * Polynomial.X ^ 3) (Polynomial.C 0) := by
    filter_upwards [hev] with ε hε
    exact D3_pp hε.1 (by linarith [hε.2])
  have hXz : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ Z : ℝ, 1 ≤ Z →
      lO 3 (1 - ε) Z⁻¹ = 1 * Z ^ 3 * ((aO3 (1 - ε)) + (-1) * ε ^ (3 - 1) * Sb (ε * Z) + HD3 ε Z) := by
    filter_upwards [hev] with ε hε Z hZ
    exact D3_z hε.1 (by linarith [hε.2]) (by linarith)
  have hYpp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsPP (D4f (1 - ε)) (Polynomial.C (1 * (aE4 (1 - ε) - (-1 / 120))) * Polynomial.X ^ (2 + 2)) (Polynomial.C 0) := by
    filter_upwards [hev] with ε hε
    exact D4_pp hε.1 (by linarith [hε.2])
  have hYz : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ Z : ℝ, 1 ≤ Z →
      D4f (1 - ε) Z⁻¹ = 1 * Z ^ (2 + 2) * ((aE4 (1 - ε) - (-1 / 120)) + (-1) * ε ^ (2 + 1) * Sb (ε * Z) + HD4 ε Z) := by
    filter_upwards [hev] with ε hε Z hZ
    exact D4_z hε.1 (by linarith [hε.2]) (by linarith)
  have hHX : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ Z : ℝ, 1 ≤ Z → |HD3 ε Z| ≤ 2 ^ (3 - 1) * (hT 3 1 (1 / 2) + hT 3 (1 / 2) (1 / 2)) * Real.exp (-(π / 2 * Z)) := by
    filter_upwards [hev] with ε hε Z hZ
    exact abs_HD3_le hε.1 hε.2.le hZ
  have hHY : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ Z : ℝ, 1 ≤ Z → |HD4 ε Z| ≤ (10 * hT 4 1 (1 / 2) + 8 * hT 4 (1 / 2) (1 / 2)) * Real.exp (-(π / 2 * Z)) := by
    filter_upwards [hev] with ε hε Z hZ
    exact abs_HD4_le hε.1 hε.2.le hZ
  have hHYc : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ContinuousOn (HD4 ε) (Ici 1) := by
    filter_upwards [hev] with ε hε
    exact continuousOn_HD4 hε.1 hε.2.le
  have hHYlim : ∀ Z : ℝ, 1 ≤ Z → Tendsto (fun ε => HD4 ε Z) (𝓝[>] 0) (𝓝 0) :=
    fun Z hZ => tendsto_HD4 (by linarith)
  have hczv : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      czero (D4f (1 - ε)) (Polynomial.C (1 * (aE4 (1 - ε) - (-1 / 120))) * Polynomial.X ^ (2 + 2)) (Polynomial.C 0) = -Fbt 2 0 := by
    filter_upwards [hev] with ε hε
    exact czD4 hε.1 (by linarith [hε.2])
  have hcz : Tendsto (fun ε : ℝ => -Fbt 2 0) (𝓝[>] 0) (𝓝 (-Fbt 2 0)) := tendsto_const_nhds
  have hβ : Tendsto (fun ε : ℝ => 1 * (aE4 (1 - ε) - (-1 / 120)) / ((2 : ℕ) + 1 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have h := (tendsto_aE4.const_mul 1).div_const ((2 : ℕ) + 1 : ℝ)
    rw [mul_zero, zero_div] at h
    exact h
  have hμH : ∀ Z : ℝ, 1 ≤ Z → Tendsto (fun ε => (1 : ℝ) * HD3 ε Z) (𝓝[>] 0) (𝓝 0) := by
    intro Z hZ
    have h := (tendsto_HD3 (Z := Z) (by linarith)).const_mul 1
    rw [mul_zero] at h
    exact h
  have hμα : Tendsto (fun ε : ℝ => (1 : ℝ) * (aO3 (1 - ε))) (𝓝[>] 0) (𝓝 0) := by
    have h := tendsto_aO3.const_mul 1
    rw [mul_zero] at h
    exact h
  have hμε : Tendsto (fun ε : ℝ => (1 : ℝ) * ε ^ (3 - 2)) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun ε : ℝ => (1 : ℝ) * ε ^ (3 - 2)) (𝓝 0) (𝓝 (1 * 0 ^ (3 - 2))) :=
      (continuous_const.mul (continuous_pow (3 - 2))).tendsto 0
    rw [show (1 : ℝ) * 0 ^ (3 - 2) = 0 by norm_num] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hμ : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[>] 0) (𝓝 1) := tendsto_const_nhds
  obtain ⟨KT, hKT⟩ : ∃ K : ℝ, K = 2 * lcA 3 * (4 * lcA 4 / π) + 1 := ⟨_, rfl⟩
  have hKX : (0 : ℝ) ≤ 2 * lcA 3 := mul_nonneg (by norm_num) (lcA_nonneg 3)
  have hKY : (0 : ℝ) ≤ 4 * lcA 4 / π := div_nonneg (mul_nonneg (by norm_num) (lcA_nonneg 4)) hpi.le
  have hKT0 : 0 ≤ KT := by rw [hKT]; have := mul_nonneg hKX hKY; linarith
  have hTc : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ContinuousOn (fun y => lO 3 (1 - ε) y * rp (D4f (1 - ε)) y) (Ioi 0) := by
    filter_upwards [hXpp, hYpp] with ε hx hy
    have c0 : (Polynomial.C (1 * (aE4 (1 - ε) - (-1 / 120))) * Polynomial.X ^ (2 + 2)).coeff 0 = 0 := by
      rw [Polynomial.coeff_C_mul_X_pow]
      norm_num
    have c1 : (Polynomial.C (1 * (aE4 (1 - ε) - (-1 / 120))) * Polynomial.X ^ (2 + 2)).coeff 1 = 0 := by
      rw [Polynomial.coeff_C_mul_X_pow]
      norm_num
    exact hx.continuousOn.mul (hy.isPP_rp c0 c1).continuousOn
  have hTb : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ, 1 ≤ y →
      |lO 3 (1 - ε) y * rp (D4f (1 - ε)) y| ≤ KT * Real.exp (-(π * y)) := by
    filter_upwards [hev] with ε hε y hy
    rw [hKT]
    exact abs_mul_top_le hKX (abs_lO3_top _ hy) (abs_rp_D4_top hε.1 (by linarith [hε.2]) hy)
  have hRb : ∀ y : ℝ, 1 ≤ y → ∀ᶠ ε in 𝓝[>] (0 : ℝ), |rp (D4f (1 - ε)) y| ≤ 4 * lcA 4 / π := by
    intro y hy
    filter_upwards [hev] with ε hε
    have h := abs_rp_D4_top hε.1 (by linarith [hε.2]) hy
    have he : Real.exp (-(π * y)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h2 : 4 * lcA 4 / π * Real.exp (-(π * y)) ≤ 4 * lcA 4 / π := mul_le_of_le_one_right hKY he
    linarith
  have hTμ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |(fun _ => 1) ε| ≤ KT := by
    filter_upwards [hev] with ε hε
    have h1 : (1 : ℝ) ≤ KT := by rw [hKT]; have := mul_nonneg hKX hKY; linarith
    show |(1 : ℝ)| ≤ KT
    rw [abs_one]
    exact h1
  have hTlim : ∀ y : ℝ, 1 ≤ y → Tendsto (fun ε => (fun _ => 1) ε * (lO 3 (1 - ε) y * rp (D4f (1 - ε)) y)) (𝓝[>] 0) (𝓝 0) := by
    intro y hy
    have h := ev_bdd_mul_tendsto_zero (hRb y hy) (tendsto_lO3_pt (y := y) (by linarith))
    refine h.congr' (Eventually.of_forall (fun ε => ?_))
    beta_reduce
    ring
  have htop := top_soft_tendsto (F := fun ε y => lO 3 (1 - ε) y * rp (D4f (1 - ε)) y) (μ := (fun _ => 1)) 2 hpi hKT0 hTc hTb hTμ hTlim
  have hCX : (0 : ℝ) ≤ 2 ^ (3 - 1) * (hT 3 1 (1 / 2) + hT 3 (1 / 2) (1 / 2)) := mul_nonneg (by norm_num) (add_nonneg (hT_nonneg 3 one_pos _) (hT_nonneg 3 (by norm_num) _))
  have hCY : (0 : ℝ) ≤ (10 * hT 4 1 (1 / 2) + 8 * hT 4 (1 / 2) (1 / 2)) := add_nonneg (mul_nonneg (by norm_num) (hT_nonneg 4 one_pos _)) (mul_nonneg (by norm_num) (hT_nonneg 4 (by norm_num) _))
  have h := pm_tendsto_lim (X := fun ε => lO 3 (1 - ε)) (Y := fun ε => D4f (1 - ε)) (HX := HD3) (HY := HD4)
    (αX := fun ε => aO3 (1 - ε)) (αY := fun ε => aE4 (1 - ε) - (-1 / 120)) (μ := (fun _ => 1)) (cz := fun ε => -Fbt 2 0)
    (BX := fun _ => Polynomial.C 0) (a := 3) (q := 2) (r := 2) (p := 3) (ρX := 1) (sX := (-1)) (ρY := 1) (sY := (-1))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by positivity) hCX hCY hXpp hXz hYpp hYz hHX hHY hHYc
    hHYlim hczv tendsto_aO3 hcz hβ hμ hμH hμα hμε htop
  refine h.congr' (Eventually.of_forall (fun ε => ?_))
  beta_reduce
  ring

set_option maxHeartbeats 1000000 in
/-- **PM(D4, D3, -1)**. -/
theorem pm_D4D3 : Tendsto (fun ε => 1 * (Mstar (fun y => D4f (1 - ε) y * rp (lO 3 (1 - ε)) y) (1 - ((2 : ℕ) : ℤ))
    - PMlead 1 (-1) 1 (-1) (aE4 (1 - ε) - (-1 / 120)) (aO3 (1 - ε)) ((ε - 1 / 2) / 12) ε 4 4 1 2)) (𝓝[>] 0) (𝓝 0) := by
  have hpi := Real.pi_pos
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo (0 : ℝ) (1 / 2) := Ioo_mem_nhdsGT (by norm_num)
  have hXpp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsPP (D4f (1 - ε)) (Polynomial.C (1 * (aE4 (1 - ε) - (-1 / 120))) * Polynomial.X ^ 4) (Polynomial.C 0) := by
    filter_upwards [hev] with ε hε
    exact D4_pp hε.1 (by linarith [hε.2])
  have hXz : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ Z : ℝ, 1 ≤ Z →
      D4f (1 - ε) Z⁻¹ = 1 * Z ^ 4 * ((aE4 (1 - ε) - (-1 / 120)) + (-1) * ε ^ (4 - 1) * Sb (ε * Z) + HD4 ε Z) := by
    filter_upwards [hev] with ε hε Z hZ
    exact D4_z hε.1 (by linarith [hε.2]) (by linarith)
  have hYpp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsPP (lO 3 (1 - ε)) (Polynomial.C (1 * (aO3 (1 - ε))) * Polynomial.X ^ (1 + 2)) (Polynomial.C 0) := by
    filter_upwards [hev] with ε hε
    exact D3_pp hε.1 (by linarith [hε.2])
  have hYz : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ Z : ℝ, 1 ≤ Z →
      lO 3 (1 - ε) Z⁻¹ = 1 * Z ^ (1 + 2) * ((aO3 (1 - ε)) + (-1) * ε ^ (1 + 1) * Sb (ε * Z) + HD3 ε Z) := by
    filter_upwards [hev] with ε hε Z hZ
    exact D3_z hε.1 (by linarith [hε.2]) (by linarith)
  have hHX : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ Z : ℝ, 1 ≤ Z → |HD4 ε Z| ≤ (10 * hT 4 1 (1 / 2) + 8 * hT 4 (1 / 2) (1 / 2)) * Real.exp (-(π / 2 * Z)) := by
    filter_upwards [hev] with ε hε Z hZ
    exact abs_HD4_le hε.1 hε.2.le hZ
  have hHY : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ Z : ℝ, 1 ≤ Z → |HD3 ε Z| ≤ 2 ^ (3 - 1) * (hT 3 1 (1 / 2) + hT 3 (1 / 2) (1 / 2)) * Real.exp (-(π / 2 * Z)) := by
    filter_upwards [hev] with ε hε Z hZ
    exact abs_HD3_le hε.1 hε.2.le hZ
  have hHYc : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ContinuousOn (HD3 ε) (Ici 1) := by
    filter_upwards [hev] with ε hε
    exact continuousOn_HD3 hε.1 hε.2.le
  have hHYlim : ∀ Z : ℝ, 1 ≤ Z → Tendsto (fun ε => HD3 ε Z) (𝓝[>] 0) (𝓝 0) :=
    fun Z hZ => tendsto_HD3 (by linarith)
  have hczv : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      czero (lO 3 (1 - ε)) (Polynomial.C (1 * (aO3 (1 - ε))) * Polynomial.X ^ (1 + 2)) (Polynomial.C 0) = (ε - 1 / 2) / 12 := by
    filter_upwards [hev] with ε hε
    exact czD3 hε.1 (by linarith [hε.2])
  have hcz : Tendsto (fun ε : ℝ => (ε - 1 / 2) / 12) (𝓝[>] 0) (𝓝 (((0 : ℝ) - 1 / 2) / 12)) := ((continuous_id.sub continuous_const).div_const 12).tendsto 0 |>.mono_left nhdsWithin_le_nhds
  have hβ : Tendsto (fun ε : ℝ => 1 * (aO3 (1 - ε)) / ((1 : ℕ) + 1 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have h := (tendsto_aO3.const_mul 1).div_const ((1 : ℕ) + 1 : ℝ)
    rw [mul_zero, zero_div] at h
    exact h
  have hμH : ∀ Z : ℝ, 1 ≤ Z → Tendsto (fun ε => (1 : ℝ) * HD4 ε Z) (𝓝[>] 0) (𝓝 0) := by
    intro Z hZ
    have h := (tendsto_HD4 (Z := Z) (by linarith)).const_mul 1
    rw [mul_zero] at h
    exact h
  have hμα : Tendsto (fun ε : ℝ => (1 : ℝ) * (aE4 (1 - ε) - (-1 / 120))) (𝓝[>] 0) (𝓝 0) := by
    have h := tendsto_aE4.const_mul 1
    rw [mul_zero] at h
    exact h
  have hμε : Tendsto (fun ε : ℝ => (1 : ℝ) * ε ^ (4 - 2)) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun ε : ℝ => (1 : ℝ) * ε ^ (4 - 2)) (𝓝 0) (𝓝 (1 * 0 ^ (4 - 2))) :=
      (continuous_const.mul (continuous_pow (4 - 2))).tendsto 0
    rw [show (1 : ℝ) * 0 ^ (4 - 2) = 0 by norm_num] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hμ : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[>] 0) (𝓝 1) := tendsto_const_nhds
  obtain ⟨KT, hKT⟩ : ∃ K : ℝ, K = 4 * lcA 4 * (2 * lcA 3 / π) + 1 := ⟨_, rfl⟩
  have hKX : (0 : ℝ) ≤ 4 * lcA 4 := mul_nonneg (by norm_num) (lcA_nonneg 4)
  have hKY : (0 : ℝ) ≤ 2 * lcA 3 / π := div_nonneg (mul_nonneg (by norm_num) (lcA_nonneg 3)) hpi.le
  have hKT0 : 0 ≤ KT := by rw [hKT]; have := mul_nonneg hKX hKY; linarith
  have hTc : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ContinuousOn (fun y => D4f (1 - ε) y * rp (lO 3 (1 - ε)) y) (Ioi 0) := by
    filter_upwards [hXpp, hYpp] with ε hx hy
    have c0 : (Polynomial.C (1 * (aO3 (1 - ε))) * Polynomial.X ^ (1 + 2)).coeff 0 = 0 := by
      rw [Polynomial.coeff_C_mul_X_pow]
      norm_num
    have c1 : (Polynomial.C (1 * (aO3 (1 - ε))) * Polynomial.X ^ (1 + 2)).coeff 1 = 0 := by
      rw [Polynomial.coeff_C_mul_X_pow]
      norm_num
    exact hx.continuousOn.mul (hy.isPP_rp c0 c1).continuousOn
  have hTb : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ, 1 ≤ y →
      |D4f (1 - ε) y * rp (lO 3 (1 - ε)) y| ≤ KT * Real.exp (-(π * y)) := by
    filter_upwards [hev] with ε hε y hy
    rw [hKT]
    exact abs_mul_top_le hKX (abs_D4f_top _ hy) (abs_rp_D3_top hε.1 (by linarith [hε.2]) hy)
  have hRb : ∀ y : ℝ, 1 ≤ y → ∀ᶠ ε in 𝓝[>] (0 : ℝ), |rp (lO 3 (1 - ε)) y| ≤ 2 * lcA 3 / π := by
    intro y hy
    filter_upwards [hev] with ε hε
    have h := abs_rp_D3_top hε.1 (by linarith [hε.2]) hy
    have he : Real.exp (-(π * y)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h2 : 2 * lcA 3 / π * Real.exp (-(π * y)) ≤ 2 * lcA 3 / π := mul_le_of_le_one_right hKY he
    linarith
  have hTμ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |(fun _ => 1) ε| ≤ KT := by
    filter_upwards [hev] with ε hε
    have h1 : (1 : ℝ) ≤ KT := by rw [hKT]; have := mul_nonneg hKX hKY; linarith
    show |(1 : ℝ)| ≤ KT
    rw [abs_one]
    exact h1
  have hTlim : ∀ y : ℝ, 1 ≤ y → Tendsto (fun ε => (fun _ => 1) ε * (D4f (1 - ε) y * rp (lO 3 (1 - ε)) y)) (𝓝[>] 0) (𝓝 0) := by
    intro y hy
    have h := ev_bdd_mul_tendsto_zero (hRb y hy) (tendsto_D4f_pt (y := y) (by linarith))
    refine h.congr' (Eventually.of_forall (fun ε => ?_))
    beta_reduce
    ring
  have htop := top_soft_tendsto (F := fun ε y => D4f (1 - ε) y * rp (lO 3 (1 - ε)) y) (μ := (fun _ => 1)) 2 hpi hKT0 hTc hTb hTμ hTlim
  have hCX : (0 : ℝ) ≤ (10 * hT 4 1 (1 / 2) + 8 * hT 4 (1 / 2) (1 / 2)) := add_nonneg (mul_nonneg (by norm_num) (hT_nonneg 4 one_pos _)) (mul_nonneg (by norm_num) (hT_nonneg 4 (by norm_num) _))
  have hCY : (0 : ℝ) ≤ 2 ^ (3 - 1) * (hT 3 1 (1 / 2) + hT 3 (1 / 2) (1 / 2)) := mul_nonneg (by norm_num) (add_nonneg (hT_nonneg 3 one_pos _) (hT_nonneg 3 (by norm_num) _))
  have h := pm_tendsto_lim (X := fun ε => D4f (1 - ε)) (Y := fun ε => lO 3 (1 - ε)) (HX := HD4) (HY := HD3)
    (αX := fun ε => aE4 (1 - ε) - (-1 / 120)) (αY := fun ε => aO3 (1 - ε)) (μ := (fun _ => 1)) (cz := fun ε => (ε - 1 / 2) / 12)
    (BX := fun _ => Polynomial.C 0) (a := 4) (q := 1) (r := 2) (p := 4) (ρX := 1) (sX := (-1)) (ρY := 1) (sY := (-1))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by positivity) hCX hCY hXpp hXz hYpp hYz hHX hHY hHYc
    hHYlim hczv tendsto_aE4 hcz hβ hμ hμH hμα hμε htop
  refine h.congr' (Eventually.of_forall (fun ε => ?_))
  beta_reduce
  ring

set_option maxHeartbeats 1000000 in
/-- **PM(S2, D3, -3)**. -/
theorem pm_S2D3 : Tendsto (fun ε => ε * (Mstar (fun y => lE 2 (1 - ε) y * rp (lO 3 (1 - ε)) y) (1 - ((4 : ℕ) : ℤ))
    - PMlead (-1) (-1) 1 (-1) (bernoulliFun 2 (1 - ε) / 2) (aO3 (1 - ε)) ((ε - 1 / 2) / 12) ε 2 4 1 4)) (𝓝[>] 0) (𝓝 0) := by
  have hpi := Real.pi_pos
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo (0 : ℝ) (1 / 2) := Ioo_mem_nhdsGT (by norm_num)
  have hXpp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsPP (lE 2 (1 - ε)) (Polynomial.C ((-1) * (bernoulliFun 2 (1 - ε) / 2)) * Polynomial.X ^ 2) (Polynomial.C ((bernoulli 2 : ℝ) / 2)) := by
    filter_upwards [hev] with ε hε
    exact S2_pp hε.1 (by linarith [hε.2])
  have hXz : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ Z : ℝ, 1 ≤ Z →
      lE 2 (1 - ε) Z⁻¹ = (-1) * Z ^ 2 * ((bernoulliFun 2 (1 - ε) / 2) + (-1) * ε ^ (2 - 1) * Sb (ε * Z) + HS2 ε Z) := by
    filter_upwards [hev] with ε hε Z hZ
    exact S2_z hε.1 (by linarith [hε.2]) (by linarith)
  have hYpp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsPP (lO 3 (1 - ε)) (Polynomial.C (1 * (aO3 (1 - ε))) * Polynomial.X ^ (1 + 2)) (Polynomial.C 0) := by
    filter_upwards [hev] with ε hε
    exact D3_pp hε.1 (by linarith [hε.2])
  have hYz : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ Z : ℝ, 1 ≤ Z →
      lO 3 (1 - ε) Z⁻¹ = 1 * Z ^ (1 + 2) * ((aO3 (1 - ε)) + (-1) * ε ^ (1 + 1) * Sb (ε * Z) + HD3 ε Z) := by
    filter_upwards [hev] with ε hε Z hZ
    exact D3_z hε.1 (by linarith [hε.2]) (by linarith)
  have hHX : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ Z : ℝ, 1 ≤ Z → |HS2 ε Z| ≤ (2 * hT 2 (1 / 2) (1 / 2) + 2 * hT 2 1 (1 / 2)) * Real.exp (-(π / 2 * Z)) := by
    filter_upwards [hev] with ε hε Z hZ
    exact abs_HS2_le hε.1 hε.2.le hZ
  have hHY : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ Z : ℝ, 1 ≤ Z → |HD3 ε Z| ≤ 2 ^ (3 - 1) * (hT 3 1 (1 / 2) + hT 3 (1 / 2) (1 / 2)) * Real.exp (-(π / 2 * Z)) := by
    filter_upwards [hev] with ε hε Z hZ
    exact abs_HD3_le hε.1 hε.2.le hZ
  have hHYc : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ContinuousOn (HD3 ε) (Ici 1) := by
    filter_upwards [hev] with ε hε
    exact continuousOn_HD3 hε.1 hε.2.le
  have hHYlim : ∀ Z : ℝ, 1 ≤ Z → Tendsto (fun ε => HD3 ε Z) (𝓝[>] 0) (𝓝 0) :=
    fun Z hZ => tendsto_HD3 (by linarith)
  have hczv : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      czero (lO 3 (1 - ε)) (Polynomial.C (1 * (aO3 (1 - ε))) * Polynomial.X ^ (1 + 2)) (Polynomial.C 0) = (ε - 1 / 2) / 12 := by
    filter_upwards [hev] with ε hε
    exact czD3 hε.1 (by linarith [hε.2])
  have hcz : Tendsto (fun ε : ℝ => (ε - 1 / 2) / 12) (𝓝[>] 0) (𝓝 (((0 : ℝ) - 1 / 2) / 12)) := ((continuous_id.sub continuous_const).div_const 12).tendsto 0 |>.mono_left nhdsWithin_le_nhds
  have hβ : Tendsto (fun ε : ℝ => 1 * (aO3 (1 - ε)) / ((1 : ℕ) + 1 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have h := (tendsto_aO3.const_mul 1).div_const ((1 : ℕ) + 1 : ℝ)
    rw [mul_zero, zero_div] at h
    exact h
  have hHXb : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ Z : ℝ, 1 ≤ Z → |HS2 ε Z| ≤ (2 * hT 2 (1 / 2) (1 / 2) + 2 * hT 2 1 (1 / 2)) := by
    filter_upwards [hHX] with ε h Z hZ
    have h1 := h Z hZ
    have he : Real.exp (-(π / 2 * Z)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h2 : (2 * hT 2 (1 / 2) (1 / 2) + 2 * hT 2 1 (1 / 2)) * Real.exp (-(π / 2 * Z)) ≤ (2 * hT 2 (1 / 2) (1 / 2) + 2 * hT 2 1 (1 / 2)) := mul_le_of_le_one_right (add_nonneg (mul_nonneg (by norm_num) (hT_nonneg 2 (by norm_num) _)) (mul_nonneg (by norm_num) (hT_nonneg 2 one_pos _))) he
    linarith
  have hμH : ∀ Z : ℝ, 1 ≤ Z → Tendsto (fun ε => ε * HS2 ε Z) (𝓝[>] 0) (𝓝 0) := by
    intro Z hZ
    have h := ev_bdd_mul_tendsto_zero (k := fun ε => HS2 ε Z) (K := (2 * hT 2 (1 / 2) (1 / 2) + 2 * hT 2 1 (1 / 2)))
      (by filter_upwards [hHXb] with ε h; exact h Z hZ) tendsto_id_nhdsGT
    refine h.congr' (Eventually.of_forall (fun ε => ?_))
    beta_reduce
    ring
  have hμα : Tendsto (fun ε : ℝ => ε * (bernoulliFun 2 (1 - ε) / 2)) (𝓝[>] 0) (𝓝 0) := by
    have h := tendsto_id_nhdsGT.mul tendsto_bS2
    rw [zero_mul] at h
    exact h
  have hμε : Tendsto (fun ε : ℝ => ε * ε ^ (2 - 2)) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun ε : ℝ => ε * ε ^ (2 - 2)) (𝓝 0) (𝓝 (0 * 0 ^ (2 - 2))) :=
      (continuous_id.mul (continuous_pow (2 - 2))).tendsto 0
    rw [zero_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hμ : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_id_nhdsGT
  obtain ⟨KT, hKT⟩ : ∃ K : ℝ, K = (|(bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ)| + 2 * lcA 2) * (2 * lcA 3 / π) + 1 := ⟨_, rfl⟩
  have hKX : (0 : ℝ) ≤ (|(bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ)| + 2 * lcA 2) := add_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) (lcA_nonneg 2))
  have hKY : (0 : ℝ) ≤ 2 * lcA 3 / π := div_nonneg (mul_nonneg (by norm_num) (lcA_nonneg 3)) hpi.le
  have hKT0 : 0 ≤ KT := by rw [hKT]; have := mul_nonneg hKX hKY; linarith
  have hTc : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ContinuousOn (fun y => lE 2 (1 - ε) y * rp (lO 3 (1 - ε)) y) (Ioi 0) := by
    filter_upwards [hXpp, hYpp] with ε hx hy
    have c0 : (Polynomial.C (1 * (aO3 (1 - ε))) * Polynomial.X ^ (1 + 2)).coeff 0 = 0 := by
      rw [Polynomial.coeff_C_mul_X_pow]
      norm_num
    have c1 : (Polynomial.C (1 * (aO3 (1 - ε))) * Polynomial.X ^ (1 + 2)).coeff 1 = 0 := by
      rw [Polynomial.coeff_C_mul_X_pow]
      norm_num
    exact hx.continuousOn.mul (hy.isPP_rp c0 c1).continuousOn
  have hTb : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ, 1 ≤ y →
      |lE 2 (1 - ε) y * rp (lO 3 (1 - ε)) y| ≤ KT * Real.exp (-(π * y)) := by
    filter_upwards [hev] with ε hε y hy
    rw [hKT]
    exact abs_mul_top_le hKX (abs_lE2_top _ hy) (abs_rp_D3_top hε.1 (by linarith [hε.2]) hy)
  have hRb : ∀ y : ℝ, 1 ≤ y → ∀ᶠ ε in 𝓝[>] (0 : ℝ), |rp (lO 3 (1 - ε)) y| ≤ 2 * lcA 3 / π := by
    intro y hy
    filter_upwards [hev] with ε hε
    have h := abs_rp_D3_top hε.1 (by linarith [hε.2]) hy
    have he : Real.exp (-(π * y)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h2 : 2 * lcA 3 / π * Real.exp (-(π * y)) ≤ 2 * lcA 3 / π := mul_le_of_le_one_right hKY he
    linarith
  have hTμ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |(fun ε => ε) ε| ≤ KT := by
    filter_upwards [hev] with ε hε
    have h1 : (1 : ℝ) ≤ KT := by rw [hKT]; have := mul_nonneg hKX hKY; linarith
    show |ε| ≤ KT
    rw [abs_of_pos hε.1]
    linarith [hε.2]
  have hTlim : ∀ y : ℝ, 1 ≤ y → Tendsto (fun ε => (fun ε => ε) ε * (lE 2 (1 - ε) y * rp (lO 3 (1 - ε)) y)) (𝓝[>] 0) (𝓝 0) := by
    intro y hy
    have hb : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |lE 2 (1 - ε) y * rp (lO 3 (1 - ε)) y| ≤ (|(bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ)| + 2 * lcA 2) * (2 * lcA 3 / π) := by
      filter_upwards [hRb y hy] with ε h2
      rw [abs_mul]
      exact mul_le_mul (abs_lE2_top _ hy) h2 (abs_nonneg _) hKX
    have h := ev_bdd_mul_tendsto_zero hb tendsto_id_nhdsGT
    refine h.congr' (Eventually.of_forall (fun ε => ?_))
    beta_reduce
    ring
  have htop := top_soft_tendsto (F := fun ε y => lE 2 (1 - ε) y * rp (lO 3 (1 - ε)) y) (μ := (fun ε => ε)) 4 hpi hKT0 hTc hTb hTμ hTlim
  have hCX : (0 : ℝ) ≤ (2 * hT 2 (1 / 2) (1 / 2) + 2 * hT 2 1 (1 / 2)) := add_nonneg (mul_nonneg (by norm_num) (hT_nonneg 2 (by norm_num) _)) (mul_nonneg (by norm_num) (hT_nonneg 2 one_pos _))
  have hCY : (0 : ℝ) ≤ 2 ^ (3 - 1) * (hT 3 1 (1 / 2) + hT 3 (1 / 2) (1 / 2)) := mul_nonneg (by norm_num) (add_nonneg (hT_nonneg 3 one_pos _) (hT_nonneg 3 (by norm_num) _))
  have h := pm_tendsto_lim (X := fun ε => lE 2 (1 - ε)) (Y := fun ε => lO 3 (1 - ε)) (HX := HS2) (HY := HD3)
    (αX := fun ε => bernoulliFun 2 (1 - ε) / 2) (αY := fun ε => aO3 (1 - ε)) (μ := (fun ε => ε)) (cz := fun ε => (ε - 1 / 2) / 12)
    (BX := fun _ => Polynomial.C ((bernoulli 2 : ℝ) / 2)) (a := 2) (q := 1) (r := 4) (p := 4) (ρX := (-1)) (sX := (-1)) (ρY := 1) (sY := (-1))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by positivity) hCX hCY hXpp hXz hYpp hYz hHX hHY hHYc
    hHYlim hczv tendsto_bS2 hcz hβ hμ hμH hμα hμε htop
  refine h.congr' (Eventually.of_forall (fun ε => ?_))
  beta_reduce
  ring

set_option maxHeartbeats 1000000 in
/-- **PM(S2, D4, -2)**. -/
theorem pm_S2D4 : Tendsto (fun ε => ε * (Mstar (fun y => lE 2 (1 - ε) y * rp (D4f (1 - ε)) y) (1 - ((3 : ℕ) : ℤ))
    - PMlead (-1) (-1) 1 (-1) (bernoulliFun 2 (1 - ε) / 2) (aE4 (1 - ε) - (-1 / 120)) (-Fbt 2 0) ε 2 3 2 3)) (𝓝[>] 0) (𝓝 0) := by
  have hpi := Real.pi_pos
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo (0 : ℝ) (1 / 2) := Ioo_mem_nhdsGT (by norm_num)
  have hXpp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsPP (lE 2 (1 - ε)) (Polynomial.C ((-1) * (bernoulliFun 2 (1 - ε) / 2)) * Polynomial.X ^ 2) (Polynomial.C ((bernoulli 2 : ℝ) / 2)) := by
    filter_upwards [hev] with ε hε
    exact S2_pp hε.1 (by linarith [hε.2])
  have hXz : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ Z : ℝ, 1 ≤ Z →
      lE 2 (1 - ε) Z⁻¹ = (-1) * Z ^ 2 * ((bernoulliFun 2 (1 - ε) / 2) + (-1) * ε ^ (2 - 1) * Sb (ε * Z) + HS2 ε Z) := by
    filter_upwards [hev] with ε hε Z hZ
    exact S2_z hε.1 (by linarith [hε.2]) (by linarith)
  have hYpp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsPP (D4f (1 - ε)) (Polynomial.C (1 * (aE4 (1 - ε) - (-1 / 120))) * Polynomial.X ^ (2 + 2)) (Polynomial.C 0) := by
    filter_upwards [hev] with ε hε
    exact D4_pp hε.1 (by linarith [hε.2])
  have hYz : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ Z : ℝ, 1 ≤ Z →
      D4f (1 - ε) Z⁻¹ = 1 * Z ^ (2 + 2) * ((aE4 (1 - ε) - (-1 / 120)) + (-1) * ε ^ (2 + 1) * Sb (ε * Z) + HD4 ε Z) := by
    filter_upwards [hev] with ε hε Z hZ
    exact D4_z hε.1 (by linarith [hε.2]) (by linarith)
  have hHX : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ Z : ℝ, 1 ≤ Z → |HS2 ε Z| ≤ (2 * hT 2 (1 / 2) (1 / 2) + 2 * hT 2 1 (1 / 2)) * Real.exp (-(π / 2 * Z)) := by
    filter_upwards [hev] with ε hε Z hZ
    exact abs_HS2_le hε.1 hε.2.le hZ
  have hHY : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ Z : ℝ, 1 ≤ Z → |HD4 ε Z| ≤ (10 * hT 4 1 (1 / 2) + 8 * hT 4 (1 / 2) (1 / 2)) * Real.exp (-(π / 2 * Z)) := by
    filter_upwards [hev] with ε hε Z hZ
    exact abs_HD4_le hε.1 hε.2.le hZ
  have hHYc : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ContinuousOn (HD4 ε) (Ici 1) := by
    filter_upwards [hev] with ε hε
    exact continuousOn_HD4 hε.1 hε.2.le
  have hHYlim : ∀ Z : ℝ, 1 ≤ Z → Tendsto (fun ε => HD4 ε Z) (𝓝[>] 0) (𝓝 0) :=
    fun Z hZ => tendsto_HD4 (by linarith)
  have hczv : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      czero (D4f (1 - ε)) (Polynomial.C (1 * (aE4 (1 - ε) - (-1 / 120))) * Polynomial.X ^ (2 + 2)) (Polynomial.C 0) = -Fbt 2 0 := by
    filter_upwards [hev] with ε hε
    exact czD4 hε.1 (by linarith [hε.2])
  have hcz : Tendsto (fun ε : ℝ => -Fbt 2 0) (𝓝[>] 0) (𝓝 (-Fbt 2 0)) := tendsto_const_nhds
  have hβ : Tendsto (fun ε : ℝ => 1 * (aE4 (1 - ε) - (-1 / 120)) / ((2 : ℕ) + 1 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have h := (tendsto_aE4.const_mul 1).div_const ((2 : ℕ) + 1 : ℝ)
    rw [mul_zero, zero_div] at h
    exact h
  have hHXb : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ Z : ℝ, 1 ≤ Z → |HS2 ε Z| ≤ (2 * hT 2 (1 / 2) (1 / 2) + 2 * hT 2 1 (1 / 2)) := by
    filter_upwards [hHX] with ε h Z hZ
    have h1 := h Z hZ
    have he : Real.exp (-(π / 2 * Z)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h2 : (2 * hT 2 (1 / 2) (1 / 2) + 2 * hT 2 1 (1 / 2)) * Real.exp (-(π / 2 * Z)) ≤ (2 * hT 2 (1 / 2) (1 / 2) + 2 * hT 2 1 (1 / 2)) := mul_le_of_le_one_right (add_nonneg (mul_nonneg (by norm_num) (hT_nonneg 2 (by norm_num) _)) (mul_nonneg (by norm_num) (hT_nonneg 2 one_pos _))) he
    linarith
  have hμH : ∀ Z : ℝ, 1 ≤ Z → Tendsto (fun ε => ε * HS2 ε Z) (𝓝[>] 0) (𝓝 0) := by
    intro Z hZ
    have h := ev_bdd_mul_tendsto_zero (k := fun ε => HS2 ε Z) (K := (2 * hT 2 (1 / 2) (1 / 2) + 2 * hT 2 1 (1 / 2)))
      (by filter_upwards [hHXb] with ε h; exact h Z hZ) tendsto_id_nhdsGT
    refine h.congr' (Eventually.of_forall (fun ε => ?_))
    beta_reduce
    ring
  have hμα : Tendsto (fun ε : ℝ => ε * (bernoulliFun 2 (1 - ε) / 2)) (𝓝[>] 0) (𝓝 0) := by
    have h := tendsto_id_nhdsGT.mul tendsto_bS2
    rw [zero_mul] at h
    exact h
  have hμε : Tendsto (fun ε : ℝ => ε * ε ^ (2 - 2)) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun ε : ℝ => ε * ε ^ (2 - 2)) (𝓝 0) (𝓝 (0 * 0 ^ (2 - 2))) :=
      (continuous_id.mul (continuous_pow (2 - 2))).tendsto 0
    rw [zero_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hμ : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_id_nhdsGT
  obtain ⟨KT, hKT⟩ : ∃ K : ℝ, K = (|(bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ)| + 2 * lcA 2) * (4 * lcA 4 / π) + 1 := ⟨_, rfl⟩
  have hKX : (0 : ℝ) ≤ (|(bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ)| + 2 * lcA 2) := add_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) (lcA_nonneg 2))
  have hKY : (0 : ℝ) ≤ 4 * lcA 4 / π := div_nonneg (mul_nonneg (by norm_num) (lcA_nonneg 4)) hpi.le
  have hKT0 : 0 ≤ KT := by rw [hKT]; have := mul_nonneg hKX hKY; linarith
  have hTc : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ContinuousOn (fun y => lE 2 (1 - ε) y * rp (D4f (1 - ε)) y) (Ioi 0) := by
    filter_upwards [hXpp, hYpp] with ε hx hy
    have c0 : (Polynomial.C (1 * (aE4 (1 - ε) - (-1 / 120))) * Polynomial.X ^ (2 + 2)).coeff 0 = 0 := by
      rw [Polynomial.coeff_C_mul_X_pow]
      norm_num
    have c1 : (Polynomial.C (1 * (aE4 (1 - ε) - (-1 / 120))) * Polynomial.X ^ (2 + 2)).coeff 1 = 0 := by
      rw [Polynomial.coeff_C_mul_X_pow]
      norm_num
    exact hx.continuousOn.mul (hy.isPP_rp c0 c1).continuousOn
  have hTb : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ, 1 ≤ y →
      |lE 2 (1 - ε) y * rp (D4f (1 - ε)) y| ≤ KT * Real.exp (-(π * y)) := by
    filter_upwards [hev] with ε hε y hy
    rw [hKT]
    exact abs_mul_top_le hKX (abs_lE2_top _ hy) (abs_rp_D4_top hε.1 (by linarith [hε.2]) hy)
  have hRb : ∀ y : ℝ, 1 ≤ y → ∀ᶠ ε in 𝓝[>] (0 : ℝ), |rp (D4f (1 - ε)) y| ≤ 4 * lcA 4 / π := by
    intro y hy
    filter_upwards [hev] with ε hε
    have h := abs_rp_D4_top hε.1 (by linarith [hε.2]) hy
    have he : Real.exp (-(π * y)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h2 : 4 * lcA 4 / π * Real.exp (-(π * y)) ≤ 4 * lcA 4 / π := mul_le_of_le_one_right hKY he
    linarith
  have hTμ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |(fun ε => ε) ε| ≤ KT := by
    filter_upwards [hev] with ε hε
    have h1 : (1 : ℝ) ≤ KT := by rw [hKT]; have := mul_nonneg hKX hKY; linarith
    show |ε| ≤ KT
    rw [abs_of_pos hε.1]
    linarith [hε.2]
  have hTlim : ∀ y : ℝ, 1 ≤ y → Tendsto (fun ε => (fun ε => ε) ε * (lE 2 (1 - ε) y * rp (D4f (1 - ε)) y)) (𝓝[>] 0) (𝓝 0) := by
    intro y hy
    have hb : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |lE 2 (1 - ε) y * rp (D4f (1 - ε)) y| ≤ (|(bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ)| + 2 * lcA 2) * (4 * lcA 4 / π) := by
      filter_upwards [hRb y hy] with ε h2
      rw [abs_mul]
      exact mul_le_mul (abs_lE2_top _ hy) h2 (abs_nonneg _) hKX
    have h := ev_bdd_mul_tendsto_zero hb tendsto_id_nhdsGT
    refine h.congr' (Eventually.of_forall (fun ε => ?_))
    beta_reduce
    ring
  have htop := top_soft_tendsto (F := fun ε y => lE 2 (1 - ε) y * rp (D4f (1 - ε)) y) (μ := (fun ε => ε)) 3 hpi hKT0 hTc hTb hTμ hTlim
  have hCX : (0 : ℝ) ≤ (2 * hT 2 (1 / 2) (1 / 2) + 2 * hT 2 1 (1 / 2)) := add_nonneg (mul_nonneg (by norm_num) (hT_nonneg 2 (by norm_num) _)) (mul_nonneg (by norm_num) (hT_nonneg 2 one_pos _))
  have hCY : (0 : ℝ) ≤ (10 * hT 4 1 (1 / 2) + 8 * hT 4 (1 / 2) (1 / 2)) := add_nonneg (mul_nonneg (by norm_num) (hT_nonneg 4 one_pos _)) (mul_nonneg (by norm_num) (hT_nonneg 4 (by norm_num) _))
  have h := pm_tendsto_lim (X := fun ε => lE 2 (1 - ε)) (Y := fun ε => D4f (1 - ε)) (HX := HS2) (HY := HD4)
    (αX := fun ε => bernoulliFun 2 (1 - ε) / 2) (αY := fun ε => aE4 (1 - ε) - (-1 / 120)) (μ := (fun ε => ε)) (cz := fun ε => -Fbt 2 0)
    (BX := fun _ => Polynomial.C ((bernoulli 2 : ℝ) / 2)) (a := 2) (q := 2) (r := 3) (p := 3) (ρX := (-1)) (sX := (-1)) (ρY := 1) (sY := (-1))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by positivity) hCX hCY hXpp hXz hYpp hYz hHX hHY hHYc
    hHYlim hczv tendsto_bS2 hcz hβ hμ hμH hμα hμε htop
  refine h.congr' (Eventually.of_forall (fun ε => ?_))
  beta_reduce
  ring

end Tower.C6
