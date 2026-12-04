import Mathlib
import Tower.C6.Word2Split

/-!
# Wave C6-L118: word 2, part 2 — `T₁ → 0`

The fL side of the anchor, word 2 (design v3, A2).  With the soft-pair primitive `G_x(y) = rp(lO_a(x)·rp lO_b(x))(y)` (`Gp`):
`|G_x(y)| ≤ hT_a(1,y) hT_b(1,y)/(2π²)` uniformly in `x` (**`abs_Gp_le`**) and `G_{1-3s}(y) → 0` (**`tendsto_Gp_soft`**, dominated
convergence).  With the uniform bounds of the hard letter `lE₂(1/3 - s)` (remainder at `0` from `lE_rem_le`, boundedness at `∞`) a second
dominated convergence gives **`tendsto_T1w2`**: the `T₁` term of word 2 tends to `0`.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

/-- The soft-pair primitive `G(y) = rp(lO_a(x) · rp lO_b(x))(y)`. -/
noncomputable def Gp (a b : ℕ) (x y : ℝ) : ℝ := rp (fun z => lO a x z * rp (lO b x) z) y

theorem abs_lO_mul_rp_le (a : ℕ) {b : ℕ} (hb : 3 ≤ b) (hob : Odd b) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {z : ℝ}
    (hz : 0 < z) : |lO a x z * rp (lO b x) z| ≤ 2 / π * (hT a 1 z * hT b 1 z) := by
  rw [abs_mul]
  have h1 := abs_lO_le_hT a x hz
  have h2 := abs_rp_lO_le hb hob hx0 hx1 hz
  have h0 : 0 ≤ 2 * hT a 1 z := le_trans (abs_nonneg _) h1
  calc |lO a x z| * |rp (lO b x) z| ≤ (2 * hT a 1 z) * (hT b 1 z / π) :=
        mul_le_mul h1 h2 (abs_nonneg _) h0
    _ = 2 / π * (hT a 1 z * hT b 1 z) := by ring

theorem isPP_lO_mul_rp {a b : ℕ} (ha : 3 ≤ a) (hoa : Odd a) (hb : 3 ≤ b) (hob : Odd b) {x : ℝ} (hx0 : 0 < x)
    (hx1 : x < 1) : ∃ A : Polynomial ℝ, IsPP (fun z => lO a x z * rp (lO b x) z) A 0 := by
  obtain ⟨c0, c1⟩ := coeff_CX_pow_zero_one ((-1) ^ ((b - 1) / 2) * (bernoulliFun b x / (b : ℝ))) (k := b) (by omega)
  have hrh := isPP_rp_C (isPP_lO hb hob hx0 hx1) c0 c1
  have h := (isPP_lO ha hoa hx0 hx1).mul hrh
  have e : Polynomial.C (0 : ℝ) * (Polynomial.C (-0) * Polynomial.X ^ 1) = 0 := by simp
  rw [e] at h
  exact ⟨_, h⟩

theorem continuousOn_Gp {a b : ℕ} (ha : 3 ≤ a) (hoa : Odd a) (hb : 3 ≤ b) (hob : Odd b) {x : ℝ} (hx0 : 0 < x)
    (hx1 : x < 1) : ContinuousOn (Gp a b x) (Ioi 0) := by
  obtain ⟨A, hF⟩ := isPP_lO_mul_rp ha hoa hb hob hx0 hx1
  intro y hy
  exact (hasDerivAt_rp hF.continuousOn hy).continuousAt.continuousWithinAt

/-- The pointwise exponential bound of the soft pair at `z ≥ y`. -/
theorem abs_lO_mul_rp_le_exp (a : ℕ) {b : ℕ} (hb : 3 ≤ b) (hob : Odd b) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    {y z : ℝ} (hy : 0 < y) (hyz : y ≤ z) :
    |lO a x z * rp (lO b x) z|
      ≤ 2 / π * (hT a 1 y * Real.exp (2 * π * y) * (hT b 1 y * Real.exp (2 * π * y))) * Real.exp (-(4 * π) * z) := by
  have hz0 : 0 < z := lt_of_lt_of_le hy hyz
  have hA := hT_one_le_shift a hy hyz
  have hB := hT_one_le_shift b hy hyz
  have hA0 : 0 ≤ hT a 1 z := hT_nonneg a one_pos z
  have hB0 : 0 ≤ hT b 1 z := hT_nonneg b one_pos z
  have hpi := Real.pi_pos
  have hE : Real.exp (-(2 * π) * z) * Real.exp (-(2 * π) * z) = Real.exp (-(4 * π) * z) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc |lO a x z * rp (lO b x) z| ≤ 2 / π * (hT a 1 z * hT b 1 z) := abs_lO_mul_rp_le a hb hob hx0 hx1 hz0
    _ ≤ 2 / π * ((hT a 1 y * Real.exp (2 * π * y) * Real.exp (-(2 * π) * z))
          * (hT b 1 y * Real.exp (2 * π * y) * Real.exp (-(2 * π) * z))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hA hB hB0 (le_trans hA0 hA)) (by positivity)
    _ = 2 / π * (hT a 1 y * Real.exp (2 * π * y) * (hT b 1 y * Real.exp (2 * π * y))) * Real.exp (-(4 * π) * z) := by
        rw [← hE]
        ring

/-- **`|G_x(y)| ≤ hT_a(1,y) hT_b(1,y)/(2π²)`**, uniformly in `x`. -/
theorem abs_Gp_le {a b : ℕ} (ha : 3 ≤ a) (hoa : Odd a) (hb : 3 ≤ b) (hob : Odd b) {x : ℝ} (hx0 : 0 < x)
    (hx1 : x < 1) {y : ℝ} (hy : 0 < y) : |Gp a b x y| ≤ hT a 1 y * hT b 1 y / (2 * π ^ 2) := by
  obtain ⟨A, hF⟩ := isPP_lO_mul_rp ha hoa hb hob hx0 hx1
  have hpi := Real.pi_pos
  have hc : -(4 * π) < 0 := by linarith
  set C := 2 / π * (hT a 1 y * Real.exp (2 * π * y) * (hT b 1 y * Real.exp (2 * π * y))) with hCdef
  have hg : IntegrableOn (fun z : ℝ => C * Real.exp (-(4 * π) * z)) (Ioi y) :=
    (integrableOn_exp_mul_Ioi hc y).const_mul _
  unfold Gp
  rw [hF.rp_eq_integral_Ioi hy, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hg ?_).trans ?_
  · refine ae_restrict_of_forall_mem measurableSet_Ioi (fun z hz => ?_)
    have hz' : y < z := hz
    rw [Real.norm_eq_abs, hCdef]
    exact abs_lO_mul_rp_le_exp a hb hob hx0 hx1 hy hz'.le
  · rw [integral_const_mul, integral_exp_mul_Ioi hc y]
    have he : Real.exp (2 * π * y) * Real.exp (2 * π * y) * Real.exp (-(4 * π) * y) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add, show 2 * π * y + 2 * π * y + -(4 * π) * y = 0 by ring, Real.exp_zero]
    have e : C * (-Real.exp (-(4 * π) * y) / -(4 * π))
        = hT a 1 y * hT b 1 y * (Real.exp (2 * π * y) * Real.exp (2 * π * y) * Real.exp (-(4 * π) * y))
          / (2 * π ^ 2) := by
      rw [hCdef, neg_div_neg_eq]
      ring
    rw [e, he, mul_one]

/-- **The soft pair vanishes in the limit**: `G_{1-3s}(y) → 0`. -/
theorem tendsto_Gp_soft {a b : ℕ} (ha : 3 ≤ a) (hoa : Odd a) (hb : 3 ≤ b) (hob : Odd b) {y : ℝ} (hy : 0 < y) :
    Tendsto (fun s : ℝ => Gp a b (1 - 3 * s) y) (𝓝[>] 0) (𝓝 0) := by
  have hpi := Real.pi_pos
  have hc : -(4 * π) < 0 := by linarith
  set C := 2 / π * (hT a 1 y * Real.exp (2 * π * y) * (hT b 1 y * Real.exp (2 * π * y))) with hCdef
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo (0 : ℝ) (1 / 3) := Ioo_mem_nhdsGT (by norm_num)
  have hmeas : ∀ᶠ s in 𝓝[>] (0 : ℝ), AEStronglyMeasurable
      (fun z => lO a (1 - 3 * s) z * rp (lO b (1 - 3 * s)) z) (volume.restrict (Ioi y)) := by
    filter_upwards [hev] with s hs
    have hx0 : 0 < 1 - 3 * s := by linarith [hs.2]
    have hx1 : 1 - 3 * s < 1 := by linarith [hs.1]
    obtain ⟨A, hF⟩ := isPP_lO_mul_rp ha hoa hb hob hx0 hx1
    exact (hF.continuousOn.mono (Ioi_subset_Ioi hy.le)).aestronglyMeasurable measurableSet_Ioi
  have hbound : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ᵐ z ∂(volume.restrict (Ioi y)),
      ‖lO a (1 - 3 * s) z * rp (lO b (1 - 3 * s)) z‖ ≤ C * Real.exp (-(4 * π) * z) := by
    filter_upwards [hev] with s hs
    have hx0 : 0 < 1 - 3 * s := by linarith [hs.2]
    have hx1 : 1 - 3 * s < 1 := by linarith [hs.1]
    refine ae_restrict_of_forall_mem measurableSet_Ioi (fun z hz => ?_)
    have hz' : y < z := hz
    rw [Real.norm_eq_abs, hCdef]
    exact abs_lO_mul_rp_le_exp a hb hob hx0 hx1 hy hz'.le
  have hlim : ∀ᵐ z ∂(volume.restrict (Ioi y)),
      Tendsto (fun s : ℝ => lO a (1 - 3 * s) z * rp (lO b (1 - 3 * s)) z) (𝓝[>] 0) (𝓝 0) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi (fun z hz => ?_)
    have hz0 : 0 < z := lt_trans hy hz
    have h1 : Tendsto (fun s : ℝ => |lO a (1 - 3 * s) z| * (hT b 1 z / π)) (𝓝[>] 0) (𝓝 0) := by
      have h := ((tendsto_lO_soft a (by omega) hz0).mono_left nhdsWithin_le_nhds).abs.mul_const (hT b 1 z / π)
      simpa using h
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [hev] with s hs
    have hx0 : 0 < 1 - 3 * s := by linarith [hs.2]
    have hx1 : 1 - 3 * s < 1 := by linarith [hs.1]
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_rp_lO_le hb hob hx0 hx1 hz0) (abs_nonneg _)
  have hD := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioi y))
    (fun z => C * Real.exp (-(4 * π) * z)) hmeas hbound ((integrableOn_exp_mul_Ioi hc y).const_mul _) hlim
  rw [integral_zero] at hD
  refine hD.congr' ?_
  filter_upwards [hev] with s hs
  have hx0 : 0 < 1 - 3 * s := by linarith [hs.2]
  have hx1 : 1 - 3 * s < 1 := by linarith [hs.1]
  obtain ⟨A, hF⟩ := isPP_lO_mul_rp ha hoa hb hob hx0 hx1
  unfold Gp
  rw [hF.rp_eq_integral_Ioi hy]

/-- `hT_k(1, y) ≤ (k+1)!/(2π)^{k+1} W2(k+1) · y^{-(k+1)}`. -/
theorem hT_one_le_poly (k : ℕ) (hk : 1 ≤ k) {y : ℝ} (hy : 0 < y) :
    hT k 1 y ≤ ((k + 1).factorial : ℝ) / (2 * π) ^ (k + 1) * W2 (k + 1) * y⁻¹ ^ (k + 1) := by
  have h := mnS_zero_le_poly (k - 1) hy
  have e : k - 1 + 2 = k + 1 := by omega
  rw [e] at h
  have e2 : hT k 1 y = mnS 0 (k - 1) y := by
    rw [hT_one_eq]
    unfold mnS
    refine tsum_congr (fun p => ?_)
    unfold ew
    ring
  have e3 : ((k + 1).factorial : ℝ) / (2 * π * y) ^ (k + 1) * W2 (k + 1)
      = ((k + 1).factorial : ℝ) / (2 * π) ^ (k + 1) * W2 (k + 1) * y⁻¹ ^ (k + 1) := by
    simp only [mul_pow, div_eq_mul_inv, mul_inv, inv_pow]
    ring
  rw [e2, ← e3]
  exact h

theorem W2_nonneg (N : ℕ) : 0 ≤ W2 N :=
  tsum_nonneg (fun q => mul_nonneg (inv_nonneg.mpr (by positivity)) (inv_nonneg.mpr (by positivity)))

/-- The coefficient `c(t) = -B₂(t)/2` of `y^{-2}` in `lE₂(t)` at `0`. -/
noncomputable def cE2 (t : ℝ) : ℝ := (-1) ^ (2 / 2) * (bernoulliFun 2 t / ((2 : ℕ) : ℝ))

/-- The `T₁` term of word 2. -/
noncomputable def T1w2 (s : ℝ) : ℝ :=
  ∫ y in Ioi 0, (lE 2 (1 / 3 - s) y - cE2 (1 / 3 - s) * y⁻¹ ^ 2) * Gp 3 5 (1 - 3 * s) y

theorem abs_lE2_sub_le_bot {t : ℝ} (ht0 : 1 / 6 ≤ t) (ht1 : t ≤ 5 / 6) {y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) :
    |lE 2 t y - cE2 t * y⁻¹ ^ 2|
      ≤ 2 * (1 / 6 : ℝ) ^ (1 - ((2 : ℕ) : ℤ)) * hT 2 (1 / 6) (1 / 2)
        * (y⁻¹ ^ 2 * Real.exp (-(π * (1 / 6) * y⁻¹))) :=
  lE_rem_le (m := 2) (by norm_num) (by decide) (by norm_num) ht0 (by linarith) hy hy1

theorem abs_lE2_sub_le_top {Kc : ℝ} {t : ℝ} (hK : |cE2 t| ≤ Kc) {y : ℝ} (hy : 1 ≤ y) :
    |lE 2 t y - cE2 t * y⁻¹ ^ 2| ≤ (|(bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ)| + 2 * lcA 2) + Kc := by
  have hy0 : 0 < y := by linarith
  have hlc := abs_lc_le 2 t hy
  have he : Real.exp (-(π * y)) ≤ 1 := Real.exp_le_one_iff.mpr (by have := Real.pi_pos; nlinarith)
  have hA := lcA_nonneg 2
  have hlc1 : |lc 2 t y| ≤ lcA 2 := le_trans hlc (by nlinarith)
  have hyi : y⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hy0.le) (inv_le_one_of_one_le₀ hy)
  have hyi0 : 0 ≤ y⁻¹ ^ 2 := by positivity
  have h1 : |lE 2 t y| ≤ |(bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ)| + 2 * lcA 2 := by
    unfold lE
    calc |(bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ) - 2 * lc 2 t y|
        ≤ |(bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ)| + |2 * lc 2 t y| := abs_sub _ _
      _ = |(bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ)| + 2 * |lc 2 t y| := by
          rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num]
      _ ≤ |(bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ)| + 2 * lcA 2 := by linarith
  have h2 : |cE2 t * y⁻¹ ^ 2| ≤ Kc := by
    rw [abs_mul, abs_of_nonneg hyi0]
    calc |cE2 t| * y⁻¹ ^ 2 ≤ |cE2 t| * 1 := mul_le_mul_of_nonneg_left hyi (abs_nonneg _)
      _ ≤ Kc := by linarith
  calc |lE 2 t y - cE2 t * y⁻¹ ^ 2| ≤ |lE 2 t y| + |cE2 t * y⁻¹ ^ 2| := abs_sub _ _
    _ ≤ _ := by linarith

/-- **`T₁ → 0` for word 2.** -/
theorem tendsto_T1w2 : Tendsto T1w2 (𝓝[>] 0) (𝓝 0) := by
  have hpi := Real.pi_pos
  obtain ⟨Kc, hKc⟩ : ∃ Kc, ∀ t ∈ Icc (1 / 6 : ℝ) (5 / 6), ‖cE2 t‖ ≤ Kc := by
    have hcont : ContinuousOn cE2 (Icc (1 / 6 : ℝ) (5 / 6)) := by
      unfold cE2
      exact (continuous_const.mul ((continuous_bernoulliFun' 2).div_const _)).continuousOn
    exact isCompact_Icc.exists_bound_of_continuousOn hcont
  set C0 : ℝ := 2 * (1 / 6 : ℝ) ^ (1 - ((2 : ℕ) : ℤ)) * hT 2 (1 / 6) (1 / 2) with hC0
  set P3 : ℝ := ((3 + 1).factorial : ℝ) / (2 * π) ^ (3 + 1) * W2 (3 + 1) with hP3
  set P5 : ℝ := ((5 + 1).factorial : ℝ) / (2 * π) ^ (5 + 1) * W2 (5 + 1) with hP5
  set κ : ℝ := π * (1 / 6) with hκ
  set Kφ : ℝ := (|(bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ)| + 2 * lcA 2) + Kc with hKφ
  set Kt : ℝ := hT 3 1 1 * Real.exp (2 * π * 1) * (hT 5 1 1 * Real.exp (2 * π * 1)) / (2 * π ^ 2) with hKt
  set Cc : ℝ := C0 * (P3 * P5 / (2 * π ^ 2)) * ((2 / κ) ^ 12 * (Nat.factorial 12 : ℝ)) with hCc
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hT20 : 0 ≤ hT 2 (1 / 6) (1 / 2) := hT_nonneg 2 (by norm_num) _
  have hC00 : 0 ≤ C0 := by rw [hC0]; positivity
  have hP30 : 0 ≤ P3 := by rw [hP3]; have := W2_nonneg (3 + 1); positivity
  have hP50 : 0 ≤ P5 := by rw [hP5]; have := W2_nonneg (5 + 1); positivity
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo (0 : ℝ) (1 / 18) := Ioo_mem_nhdsGT (by norm_num)
  -- the uniform bound of the hard letter
  have hφ : ∀ s ∈ Ioo (0 : ℝ) (1 / 18), ∀ y : ℝ, 0 < y →
      |lE 2 (1 / 3 - s) y - cE2 (1 / 3 - s) * y⁻¹ ^ 2|
        ≤ if y ≤ 1 then C0 * (y⁻¹ ^ 2 * Real.exp (-(κ * y⁻¹))) else Kφ := by
    intro s hs y hy
    have ht0 : 1 / 6 ≤ 1 / 3 - s := by linarith [hs.2]
    have ht1 : 1 / 3 - s ≤ 5 / 6 := by linarith [hs.1]
    split_ifs with hy1
    · have h := abs_lE2_sub_le_bot ht0 ht1 hy hy1
      rw [hC0, hκ]
      exact h
    · have hK : |cE2 (1 / 3 - s)| ≤ Kc := by
        have := hKc (1 / 3 - s) ⟨ht0, ht1⟩
        rwa [Real.norm_eq_abs] at this
      exact abs_lE2_sub_le_top hK (by linarith)
  -- the bound of the soft pair at y > 1
  have hGtop : ∀ s ∈ Ioo (0 : ℝ) (1 / 18), ∀ y : ℝ, 1 < y → |Gp 3 5 (1 - 3 * s) y| ≤ Kt * Real.exp (-(4 * π) * y) := by
    intro s hs y hy
    have hx0 : 0 < 1 - 3 * s := by linarith [hs.2]
    have hx1 : 1 - 3 * s < 1 := by linarith [hs.1]
    have h := abs_Gp_le (a := 3) (b := 5) (by norm_num) (by decide) (by norm_num) (by decide) hx0 hx1
      (by linarith : (0 : ℝ) < y)
    have h3 := hT_one_le_shift 3 one_pos hy.le
    have h5 := hT_one_le_shift 5 one_pos hy.le
    have h30 : 0 ≤ hT 3 1 y := hT_nonneg 3 one_pos y
    have h50 : 0 ≤ hT 5 1 y := hT_nonneg 5 one_pos y
    have hE : Real.exp (-(2 * π) * y) * Real.exp (-(2 * π) * y) = Real.exp (-(4 * π) * y) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc |Gp 3 5 (1 - 3 * s) y| ≤ hT 3 1 y * hT 5 1 y / (2 * π ^ 2) := h
      _ ≤ (hT 3 1 1 * Real.exp (2 * π * 1) * Real.exp (-(2 * π) * y))
            * (hT 5 1 1 * Real.exp (2 * π * 1) * Real.exp (-(2 * π) * y)) / (2 * π ^ 2) :=
          div_le_div_of_nonneg_right (mul_le_mul h3 h5 h50 (le_trans h30 h3)) (by positivity)
      _ = Kt * Real.exp (-(4 * π) * y) := by
          rw [hKt, ← hE]
          ring
  -- the bound of the soft pair at y ≤ 1
  have hGbot : ∀ s ∈ Ioo (0 : ℝ) (1 / 18), ∀ y : ℝ, 0 < y → |Gp 3 5 (1 - 3 * s) y| ≤ P3 * y⁻¹ ^ 4 * (P5 * y⁻¹ ^ 6) / (2 * π ^ 2) := by
    intro s hs y hy
    have hx0 : 0 < 1 - 3 * s := by linarith [hs.2]
    have hx1 : 1 - 3 * s < 1 := by linarith [hs.1]
    have h := abs_Gp_le (a := 3) (b := 5) (by norm_num) (by decide) (by norm_num) (by decide) hx0 hx1 hy
    have h3 := hT_one_le_poly 3 (by norm_num) hy
    have h5 := hT_one_le_poly 5 (by norm_num) hy
    have h50 : 0 ≤ hT 5 1 y := hT_nonneg 5 one_pos y
    have h30 : 0 ≤ hT 3 1 y := hT_nonneg 3 one_pos y
    calc |Gp 3 5 (1 - 3 * s) y| ≤ hT 3 1 y * hT 5 1 y / (2 * π ^ 2) := h
      _ ≤ P3 * y⁻¹ ^ 4 * (P5 * y⁻¹ ^ 6) / (2 * π ^ 2) := by
          refine div_le_div_of_nonneg_right (mul_le_mul ?_ ?_ h50 (le_trans h30 ?_)) (by positivity)
          · rw [hP3]; exact h3
          · rw [hP5]; exact h5
          · rw [hP3]; exact h3
  -- the dominating function
  set bound : ℝ → ℝ := fun y => if y ≤ 1 then Cc else Kφ * Kt * Real.exp (-(4 * π) * y) with hbound_def
  have hbound_int : Integrable bound (volume.restrict (Ioi 0)) := by
    have h1 : IntegrableOn bound (Ioc 0 1) := by
      have hc : IntegrableOn (fun _ : ℝ => Cc) (Ioc 0 1) := integrableOn_const
      refine hc.congr_fun (fun y hy => ?_) measurableSet_Ioc
      simp only [hbound_def, if_pos hy.2]
    have h2 : IntegrableOn bound (Ioi 1) := by
      have hc : IntegrableOn (fun y : ℝ => Kφ * Kt * Real.exp (-(4 * π) * y)) (Ioi 1) :=
        (integrableOn_exp_mul_Ioi (by linarith) 1).const_mul _
      refine hc.congr_fun (fun y hy => ?_) measurableSet_Ioi
      have hy' : ¬ y ≤ 1 := not_le.mpr hy
      simp only [hbound_def, if_neg hy']
    have h := h1.union h2
    rwa [Ioc_union_Ioi_eq_Ioi zero_le_one] at h
  have hmeas : ∀ᶠ s in 𝓝[>] (0 : ℝ), AEStronglyMeasurable
      (fun y => (lE 2 (1 / 3 - s) y - cE2 (1 / 3 - s) * y⁻¹ ^ 2) * Gp 3 5 (1 - 3 * s) y) (volume.restrict (Ioi 0)) := by
    filter_upwards [hev] with s hs
    have hx0 : 0 < 1 - 3 * s := by linarith [hs.2]
    have hx1 : 1 - 3 * s < 1 := by linarith [hs.1]
    have ht0 : 0 < 1 / 3 - s := by linarith [hs.2]
    have ht1 : 1 / 3 - s < 1 := by linarith [hs.1]
    have hE := (isPP_lE (k := 2) (by norm_num) (by decide) ht0 ht1).continuousOn
    have hinv : ContinuousOn (fun y : ℝ => y⁻¹ ^ 2) (Ioi 0) :=
      (continuousOn_inv₀.mono (fun y hy => (ne_of_gt hy : y ≠ 0))).pow 2
    have hG := continuousOn_Gp (a := 3) (b := 5) (by norm_num) (by decide) (by norm_num) (by decide) hx0 hx1
    exact ((hE.sub (continuousOn_const.mul hinv)).mul hG).aestronglyMeasurable measurableSet_Ioi
  have hbnd : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ᵐ y ∂(volume.restrict (Ioi 0)),
      ‖(lE 2 (1 / 3 - s) y - cE2 (1 / 3 - s) * y⁻¹ ^ 2) * Gp 3 5 (1 - 3 * s) y‖ ≤ bound y := by
    filter_upwards [hev] with s hs
    refine ae_restrict_of_forall_mem measurableSet_Ioi (fun y hy => ?_)
    have hy0 : 0 < y := hy
    have hp := hφ s hs y hy0
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hy1 : y ≤ 1
    · rw [if_pos hy1] at hp
      simp only [hbound_def, if_pos hy1]
      have hG := hGbot s hs y hy0
      have hY : 0 ≤ y⁻¹ := inv_nonneg.mpr hy0.le
      have hpe := pow_mul_exp_neg_le 12 hκ0 hY
      have hex : Real.exp (-(κ / 2 * y⁻¹)) ≤ 1 := Real.exp_le_one_iff.mpr (by have := hκ0; nlinarith)
      have hfac : (0 : ℝ) ≤ (2 / κ) ^ 12 * (Nat.factorial 12 : ℝ) := by positivity
      calc |lE 2 (1 / 3 - s) y - cE2 (1 / 3 - s) * y⁻¹ ^ 2| * |Gp 3 5 (1 - 3 * s) y|
          ≤ C0 * (y⁻¹ ^ 2 * Real.exp (-(κ * y⁻¹))) * (P3 * y⁻¹ ^ 4 * (P5 * y⁻¹ ^ 6) / (2 * π ^ 2)) :=
            mul_le_mul hp hG (abs_nonneg _) (le_trans (abs_nonneg _) hp)
        _ = C0 * (P3 * P5 / (2 * π ^ 2)) * (y⁻¹ ^ 12 * Real.exp (-(κ * y⁻¹))) := by ring
        _ ≤ C0 * (P3 * P5 / (2 * π ^ 2)) * ((2 / κ) ^ 12 * (Nat.factorial 12 : ℝ) * 1) := by
            refine mul_le_mul_of_nonneg_left (hpe.trans ?_) (by positivity)
            exact mul_le_mul_of_nonneg_left hex hfac
        _ = Cc := by rw [hCc]; ring
    · rw [if_neg hy1] at hp
      have hy1' : 1 < y := not_le.mp hy1
      simp only [hbound_def, if_neg hy1]
      have hG := hGtop s hs y hy1'
      have hKφ0 : 0 ≤ Kφ := le_trans (abs_nonneg _) hp
      calc |lE 2 (1 / 3 - s) y - cE2 (1 / 3 - s) * y⁻¹ ^ 2| * |Gp 3 5 (1 - 3 * s) y|
          ≤ Kφ * (Kt * Real.exp (-(4 * π) * y)) := mul_le_mul hp hG (abs_nonneg _) hKφ0
        _ = Kφ * Kt * Real.exp (-(4 * π) * y) := by ring
  have hlim : ∀ᵐ y ∂(volume.restrict (Ioi 0)),
      Tendsto (fun s : ℝ => (lE 2 (1 / 3 - s) y - cE2 (1 / 3 - s) * y⁻¹ ^ 2) * Gp 3 5 (1 - 3 * s) y)
        (𝓝[>] 0) (𝓝 0) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi (fun y hy => ?_)
    have hy0 : 0 < y := hy
    set M : ℝ := if y ≤ 1 then C0 * (y⁻¹ ^ 2 * Real.exp (-(κ * y⁻¹))) else Kφ with hM
    have h1 : Tendsto (fun s : ℝ => M * |Gp 3 5 (1 - 3 * s) y|) (𝓝[>] 0) (𝓝 0) := by
      have h := (tendsto_Gp_soft (a := 3) (b := 5) (by norm_num) (by decide) (by norm_num) (by decide) hy0).abs.const_mul M
      simpa using h
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [hev] with s hs
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hφ s hs y hy0) (abs_nonneg _)
  have hD := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioi 0)) bound hmeas hbnd
    hbound_int hlim
  rw [integral_zero] at hD
  exact hD

end Tower.C6
