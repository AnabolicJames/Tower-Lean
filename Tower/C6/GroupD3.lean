import Mathlib
import Tower.C6.HardRI2
import Tower.C6.RegShuffle

/-!
# Wave C6-L134: the D3 group of `f_L`

The 19 words of `f_L` with exactly one soft letter `D₃ = lO₃(3t)` (shapes (D3,H,H), (H,D3,H), (H,H,D3)) form `GD3 t`.  The shuffle
gives (**`GD3_eq`**) `GD3 = RI₁(D₃)(R + P) - Q` with the hard part `R(t)` (five two-letter words), the pair part
`P = Σ γ RI₂(lO₃@a, lE₄@b)` and `Q = Σ γ RI₃(D₃, lO₃@a, lE₄@b)`, `a, b ∈ {t, 2t}`, `γ = -36864, 36864, 73728, -73728`.
Each soft-first word is expanded by `soft_first_tendsto` (**`D3_word_tendsto`**); the `RI₂ · M*(D₃, 1)` terms cancel `RI₁(D₃) P`,
the `M*(D₃, -1)` terms cancel because `RI₁(lE₄@t) = RI₁(lE₄@2t)` (L130), and `M*(D₃, -4) = -C ε⁻⁵ + o(1)` (L127).  Hence
(**`tendsto_GD3`**) `GD3(1/3 - s) - E(s) → (1/2 - 1) B₂/2 · R(1/3) = -R(1/3)/24` with the explicit Laurent function `E = ED3`.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

/-- The leading coefficient of `lO₃(x)` at `0`. -/
noncomputable def aO3 (x : ℝ) : ℝ := (-1) ^ ((3 - 1) / 2) * (bernoulliFun 3 x / ((3 : ℕ) : ℝ))

/-- The leading coefficient of `lE₄(x)` at `0`. -/
noncomputable def aE4 (x : ℝ) : ℝ := (-1) ^ (4 / 2) * (bernoulliFun 4 x / ((4 : ℕ) : ℝ))

/-- The constant of `lE₄` at `∞`. -/
noncomputable def bE4 : ℝ := (bernoulli 4 : ℝ) / ((4 : ℕ) : ℝ)

noncomputable def a1D3 (u v : ℝ) : ℝ := aO3 u * (aE4 v / (((4 : ℕ) : ℝ) - 1)) / (((3 + (4 - 1) : ℕ) : ℝ) - 1)

noncomputable def a2D3 (u v : ℝ) : ℝ := aO3 u * czH (lE 4 v) (aE4 v) bE4 4 / (((3 : ℕ) : ℝ) - 1)

/-- The leading term of `M*(lO₃(1 - 3s), -4)`. -/
noncomputable def LeadD3 (s : ℝ) : ℝ :=
  (-1) ^ ((3 - 1) / 2) * (((4 + 3 - 1).factorial : ℝ) / (2 * π) ^ (4 + 3 - 1 + 1) * zr (4 + 3 - 1 + 1))
    * (3 * s) ^ (-((4 + 1 : ℕ) : ℤ))

/-- The words of `f_L` with exactly one soft letter `lO₃(3t)`. -/
noncomputable def GD3 (t : ℝ) : ℝ :=
  221184 * RI3 (lO 3 (3 * t)) (lE 2 t) (lO 5 t)
  - 221184 * RI3 (lO 3 (3 * t)) (lE 2 t) (lO 5 (2 * t))
  - 663552 * RI3 (lO 3 (3 * t)) (lO 3 t) (lE 4 0)
  + 552960 * RI3 (lO 3 (3 * t)) (lO 3 t) (lE 4 t)
  + 110592 * RI3 (lO 3 (3 * t)) (lO 3 t) (lE 4 (2 * t))
  + 221184 * RI3 (lE 2 t) (lO 3 (3 * t)) (lO 5 t)
  - 221184 * RI3 (lE 2 t) (lO 3 (3 * t)) (lO 5 (2 * t))
  - 663552 * RI3 (lO 3 t) (lO 3 (3 * t)) (lE 4 0)
  + 516096 * RI3 (lO 3 t) (lO 3 (3 * t)) (lE 4 t)
  + 147456 * RI3 (lO 3 t) (lO 3 (3 * t)) (lE 4 (2 * t))
  + 73728 * RI3 (lO 3 (2 * t)) (lO 3 (3 * t)) (lE 4 t)
  - 73728 * RI3 (lO 3 (2 * t)) (lO 3 (3 * t)) (lE 4 (2 * t))
  + 221184 * RI3 (lE 2 t) (lO 5 t) (lO 3 (3 * t))
  - 221184 * RI3 (lE 2 t) (lO 5 (2 * t)) (lO 3 (3 * t))
  - 663552 * RI3 (lO 3 t) (lE 4 0) (lO 3 (3 * t))
  + 516096 * RI3 (lO 3 t) (lE 4 t) (lO 3 (3 * t))
  + 147456 * RI3 (lO 3 t) (lE 4 (2 * t)) (lO 3 (3 * t))
  + 73728 * RI3 (lO 3 (2 * t)) (lE 4 t) (lO 3 (3 * t))
  - 73728 * RI3 (lO 3 (2 * t)) (lE 4 (2 * t)) (lO 3 (3 * t))

/-- The hard part. -/
noncomputable def RD3 (t : ℝ) : ℝ :=
  221184 * RI2 (lE 2 t) (lO 5 t) - 221184 * RI2 (lE 2 t) (lO 5 (2 * t)) - 663552 * RI2 (lO 3 t) (lE 4 0)
  + 552960 * RI2 (lO 3 t) (lE 4 t) + 110592 * RI2 (lO 3 t) (lE 4 (2 * t))

/-- The pair part. -/
noncomputable def PD3 (t : ℝ) : ℝ :=
  -36864 * RI2 (lO 3 t) (lE 4 t) + 36864 * RI2 (lO 3 t) (lE 4 (2 * t))
  + 73728 * RI2 (lO 3 (2 * t)) (lE 4 t) - 73728 * RI2 (lO 3 (2 * t)) (lE 4 (2 * t))

/-- The soft-first words. -/
noncomputable def QD3 (t : ℝ) : ℝ :=
  -36864 * RI3 (lO 3 (3 * t)) (lO 3 t) (lE 4 t) + 36864 * RI3 (lO 3 (3 * t)) (lO 3 t) (lE 4 (2 * t))
  + 73728 * RI3 (lO 3 (3 * t)) (lO 3 (2 * t)) (lE 4 t) - 73728 * RI3 (lO 3 (3 * t)) (lO 3 (2 * t)) (lE 4 (2 * t))

/-- The explicit singular function. -/
noncomputable def ED3 (s : ℝ) : ℝ :=
  -(-36864 * a1D3 (1 / 3 - s) (1 / 3 - s) + 36864 * a1D3 (1 / 3 - s) (2 * (1 / 3 - s))
    + 73728 * a1D3 (2 * (1 / 3 - s)) (1 / 3 - s) - 73728 * a1D3 (2 * (1 / 3 - s)) (2 * (1 / 3 - s))) * LeadD3 s

/-- **The shuffle reduction of the D3 group.** -/
theorem GD3_eq {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    GD3 t = RI1 (lO 3 (3 * t)) * (RD3 t + PD3 t) - QD3 t := by
  have hX := isLetter_lO (k := 3) (by norm_num) (by decide) (x := 3 * t) (by linarith) (by linarith)
  have hE2 := isLetter_lE (k := 2) (by norm_num) (⟨1, rfl⟩ : Even 2) (x := t) ht0 (by linarith)
  have hO5 := isLetter_lO (k := 5) (by norm_num) (by decide) (x := t) ht0 (by linarith)
  have hO5' := isLetter_lO (k := 5) (by norm_num) (by decide) (x := 2 * t) (by linarith) (by linarith)
  have hO3 := isLetter_lO (k := 3) (by norm_num) (by decide) (x := t) ht0 (by linarith)
  have hO3' := isLetter_lO (k := 3) (by norm_num) (by decide) (x := 2 * t) (by linarith) (by linarith)
  have hE4 := isLetter_lE (k := 4) (by norm_num) (⟨2, rfl⟩ : Even 4) (x := t) ht0 (by linarith)
  have hE4' := isLetter_lE (k := 4) (by norm_num) (⟨2, rfl⟩ : Even 4) (x := 2 * t) (by linarith) (by linarith)
  have hZ := isLetter_lE_four_zero
  have s1 := RI3_shuffle hX hE2 hO5
  have s2 := RI3_shuffle hX hE2 hO5'
  have s3 := RI3_shuffle hX hO3 hZ
  have s4 := RI3_shuffle hX hO3 hE4
  have s5 := RI3_shuffle hX hO3 hE4'
  have s6 := RI3_shuffle hX hO3' hE4
  have s7 := RI3_shuffle hX hO3' hE4'
  unfold GD3 RD3 PD3 QD3
  linear_combination (-221184) * s1 + 221184 * s2 + 663552 * s3 + (-516096) * s4 + (-147456) * s5
    + (-73728) * s6 + 73728 * s7

/-! ### Letter families -/

theorem fam_lO {k : ℕ} (hk : 3 ≤ k) (ho : Odd k) {u : ℝ → ℝ} {u0 : ℝ} (hu : Tendsto u (𝓝[>] 0) (𝓝 u0))
    (hu1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), u s ∈ Icc (1 / 6 : ℝ) (5 / 6)) (hu0 : u0 ∈ Icc (1 / 6 : ℝ) (5 / 6)) :
    (∀ᶠ s in 𝓝[>] (0 : ℝ), IsPPc (lO k (u s))
        (Polynomial.C ((-1) ^ ((k - 1) / 2) * (bernoulliFun k (u s) / k)) * Polynomial.X ^ k)
        (Polynomial.C 0) (KLet k (1 / 6)) (π * (1 / 6) / 2))
    ∧ IsPPc (lO k u0) (Polynomial.C ((-1) ^ ((k - 1) / 2) * (bernoulliFun k u0 / k)) * Polynomial.X ^ k)
        (Polynomial.C 0) (KLet k (1 / 6)) (π * (1 / 6) / 2)
    ∧ (∀ y, 0 < y → Tendsto (fun s => lO k (u s) y) (𝓝[>] 0) (𝓝 (lO k u0 y)))
    ∧ Tendsto (fun s => (-1) ^ ((k - 1) / 2) * (bernoulliFun k (u s) / k)) (𝓝[>] 0)
        (𝓝 ((-1) ^ ((k - 1) / 2) * (bernoulliFun k u0 / k))) := by
  refine ⟨?_, isPPc_lO hk ho (by norm_num) hu0.1 (by linarith [hu0.2]), fun y hy => ?_, ?_⟩
  · filter_upwards [hu1] with s hs
    exact isPPc_lO hk ho (by norm_num) hs.1 (by linarith [hs.2])
  · exact ((continuous_lO_x (by omega) hy).tendsto u0).comp hu
  · exact (((continuous_bernoulliFun' k).tendsto u0).comp hu).div_const _ |>.const_mul _

theorem fam_lE {k : ℕ} (hk : 2 ≤ k) (he : Even k) {u : ℝ → ℝ} {u0 : ℝ} (hu : Tendsto u (𝓝[>] 0) (𝓝 u0))
    (hu1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), u s ∈ Icc (1 / 6 : ℝ) (5 / 6)) (hu0 : u0 ∈ Icc (1 / 6 : ℝ) (5 / 6)) :
    (∀ᶠ s in 𝓝[>] (0 : ℝ), IsPPc (lE k (u s))
        (Polynomial.C ((-1) ^ (k / 2) * (bernoulliFun k (u s) / k)) * Polynomial.X ^ k)
        (Polynomial.C ((bernoulli k : ℝ) / k)) (KLet k (1 / 6)) (π * (1 / 6) / 2))
    ∧ IsPPc (lE k u0) (Polynomial.C ((-1) ^ (k / 2) * (bernoulliFun k u0 / k)) * Polynomial.X ^ k)
        (Polynomial.C ((bernoulli k : ℝ) / k)) (KLet k (1 / 6)) (π * (1 / 6) / 2)
    ∧ (∀ y, 0 < y → Tendsto (fun s => lE k (u s) y) (𝓝[>] 0) (𝓝 (lE k u0 y)))
    ∧ Tendsto (fun s => (-1) ^ (k / 2) * (bernoulliFun k (u s) / k)) (𝓝[>] 0)
        (𝓝 ((-1) ^ (k / 2) * (bernoulliFun k u0 / k))) := by
  refine ⟨?_, isPPc_lE hk he (by norm_num) hu0.1 (by linarith [hu0.2]), fun y hy => ?_, ?_⟩
  · filter_upwards [hu1] with s hs
    exact isPPc_lE hk he (by norm_num) hs.1 (by linarith [hs.2])
  · exact ((continuous_lE_x k (by omega) hy).tendsto u0).comp hu
  · exact (((continuous_bernoulliFun' k).tendsto u0).comp hu).div_const _ |>.const_mul _

/-- The constant `czH` of `lE₄` is `RI₁`, independent of the point. -/
theorem czH_lE4 {v : ℝ} (hv0 : 0 < v) (hv1 : v < 1) :
    czH (lE 4 v) (aE4 v) bE4 4 = RI1 (lE 4 0) - (2 : ℝ) / (2 * π) ^ 3 * zr 3 := by
  have hf := isPP_lE (k := 4) (by norm_num) (⟨2, rfl⟩ : Even 4) hv0 hv1
  obtain ⟨c0, c1⟩ := coeff_CX_pow_zero_one (aE4 v) (k := 4) (by norm_num)
  rw [← RI1_lE4_eq hv0 hv1]
  exact (RI1_eq hf c0 c1).symm

/-! ### One soft-first word -/

theorem D3_word_tendsto {u v : ℝ → ℝ} {u0 v0 : ℝ} (hu : Tendsto u (𝓝[>] 0) (𝓝 u0))
    (hv : Tendsto v (𝓝[>] 0) (𝓝 v0))
    (hu1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), u s ∈ Icc (1 / 6 : ℝ) (5 / 6))
    (hv1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), v s ∈ Icc (1 / 6 : ℝ) (5 / 6))
    (hu0 : u0 ∈ Icc (1 / 6 : ℝ) (5 / 6)) (hv0 : v0 ∈ Icc (1 / 6 : ℝ) (5 / 6)) :
    Tendsto (fun s => RI3 (lO 3 (1 - 3 * s)) (lO 3 (u s)) (lE 4 (v s))
      - (a1D3 (u s) (v s) * Mstar (lO 3 (1 - 3 * s)) (1 - ((3 + (4 - 1) - 1 : ℕ) : ℤ))
        + a2D3 (u s) (v s) * Mstar (lO 3 (1 - 3 * s)) (1 - ((3 - 1 : ℕ) : ℤ))
        + RI2 (lO 3 (u s)) (lE 4 (v s)) * Mstar (lO 3 (1 - 3 * s)) (1 - ((0 : ℕ) : ℤ)))) (𝓝[>] 0) (𝓝 0) := by
  have hpi := Real.pi_pos
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo (0 : ℝ) (1 / 3) := Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨Fg, Fg0, Fglim, Fgc⟩ := fam_lO (k := 3) (by norm_num) (by decide) hu hu1 hu0
  obtain ⟨Fh, Fh0, Fhlim, Fhc⟩ := fam_lE (k := 4) (by norm_num) (⟨2, rfl⟩ : Even 4) hv hv1 hv0
  have hK3 : 0 ≤ KLet 3 (1 / 6) := Fg0.2.1
  have hK4 : 0 ≤ KLet 4 (1 / 6) := Fh0.2.1
  have hκ : 0 < π * (1 / 6) / 2 := by positivity
  -- the hard constant RI₂ converges, so it is bounded
  have hR2 := tendsto_RI2_pair (by norm_num) (by norm_num) Fg Fh Fg0 Fh0 Fglim Fhlim Fgc tendsto_const_nhds Fhc
    tendsto_const_nhds
  -- the constants
  set P3 : ℝ := ((3 + 1).factorial : ℝ) / (2 * π) ^ (3 + 1) * W2 (3 + 1) with hP3
  have hP30 : 0 ≤ P3 := by rw [hP3]; have := W2_nonneg (3 + 1); positivity
  have hT0 : 0 ≤ hT 3 1 (1 / 2) := hT_nonneg 3 one_pos _
  set c4 : ℝ := RI1 (lE 4 0) - (2 : ℝ) / (2 * π) ^ 3 * zr 3 with hc4
  set Ca : ℝ := |aO3 u0| + |aE4 v0| + |bE4| + |c4| + |RI2 (lO 3 u0) (lE 4 v0)| + 1 with hCa
  have hCa0 : 0 ≤ Ca := by rw [hCa]; positivity
  have hb : ∀ᶠ s in 𝓝[>] (0 : ℝ), |aO3 (u s)| ≤ Ca ∧ |aE4 (v s)| ≤ Ca ∧ |(0 : ℝ)| ≤ Ca ∧ |bE4| ≤ Ca
      ∧ |czH (lE 4 (v s)) (aE4 (v s)) bE4 4| ≤ Ca ∧ |RI2 (lO 3 (u s)) (lE 4 (v s))| ≤ Ca := by
    filter_upwards [ev_abs_le_of_tendsto Fgc, ev_abs_le_of_tendsto Fhc, ev_abs_le_of_tendsto hR2, hv1]
      with s h1 h2 h3 hvs
    have a1 := abs_nonneg (aO3 u0)
    have a2 := abs_nonneg (aE4 v0)
    have a3 := abs_nonneg bE4
    have a4 := abs_nonneg c4
    have a5 := abs_nonneg (RI2 (lO 3 u0) (lE 4 v0))
    have e : czH (lE 4 (v s)) (aE4 (v s)) bE4 4 = c4 :=
      czH_lE4 (by linarith [hvs.1]) (by linarith [hvs.2])
    rw [e]
    have h1' : |aO3 (u s)| ≤ |aO3 u0| + 1 := h1
    have h2' : |aE4 (v s)| ≤ |aE4 v0| + 1 := h2
    refine ⟨by linarith, by linarith, by rw [abs_zero]; exact hCa0, by linarith, by linarith, by linarith⟩
  have hS := soft_first_tendsto (X := fun s => lO 3 (1 - 3 * s)) (AX := fun s => Polynomial.C (aO3 (1 - 3 * s))
      * Polynomial.X ^ 3)
    (g := fun s => lO 3 (u s)) (h := fun s => lE 4 (v s)) (ag := fun s => aO3 (u s)) (bg := fun _ => 0)
    (ah := fun s => aE4 (v s)) (bh := fun _ => bE4) (k := 3 + 1) (kg := 3) (kh := 4)
    (CX := 2 * (P3 + hT 3 1 (1 / 2))) (c := π) (K := KLet 3 (1 / 6) + KLet 4 (1 / 6)) (κ := π * (1 / 6) / 2)
    (Ca := Ca) (by norm_num) (by norm_num) hpi (mul_nonneg zero_le_two (add_nonneg hP30 hT0))
    (add_nonneg hK3 hK4) hκ hCa0
    (by
      filter_upwards [hev] with s hs
      have h := isPP_lO (k := 3) (by norm_num) (by decide) (x := 1 - 3 * s) (by linarith [hs.2]) (by linarith [hs.1])
      have hC : (Polynomial.C (0 : ℝ)) = 0 := map_zero _
      rw [hC] at h
      exact h)
    (Eventually.of_forall (fun s => ⟨coeff_CX_pow_lt _ (by norm_num), coeff_CX_pow_lt _ (by norm_num)⟩))
    (Eventually.of_forall (fun s y hy0 _ => by
      have h1 := abs_lO_le_hT 3 (1 - 3 * s) hy0
      have h2 := hT_one_le_poly 3 (by norm_num) hy0
      have hU : 0 ≤ y⁻¹ ^ (3 + 1) := pow_nonneg (inv_pos.mpr hy0).le _
      show |lO 3 (1 - 3 * s) y| ≤ 2 * (P3 + hT 3 1 (1 / 2)) * y⁻¹ ^ (3 + 1)
      rw [← hP3] at h2
      nlinarith))
    (Eventually.of_forall (fun s y hy => by
      have hy0 : 0 < y := by linarith
      have h1 := abs_lO_le_hT 3 (1 - 3 * s) hy0
      have h2 := hT_le 3 (x := 1) one_pos le_rfl hy
      rw [mul_one] at h2
      have hE := (Real.exp_pos (-(π * y))).le
      show |lO 3 (1 - 3 * s) y| ≤ 2 * (P3 + hT 3 1 (1 / 2)) * Real.exp (-(π * y))
      nlinarith))
    (fun y hy => (tendsto_lO_soft 3 (by norm_num) hy).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
    (by
      filter_upwards [Fg] with s hs
      exact hs.mono (le_add_of_nonneg_right hK4) hκ le_rfl)
    (by
      filter_upwards [Fh] with s hs
      exact hs.mono (le_add_of_nonneg_left hK3) hκ le_rfl)
    hb
  exact hS


/-! ### The group -/

/-- **The D3 group at the cusp**: `GD3(1/3 - s) - E(s) → (1/2 - 1) B₂/2 · R(1/3)`. -/
theorem tendsto_GD3 :
    Tendsto (fun s => GD3 (1 / 3 - s) - ED3 s) (𝓝[>] 0)
      (𝓝 ((1 / 2 - 1) * ((bernoulli (3 - 1) : ℝ) / ((3 - 1 : ℕ) : ℝ)) * RD3 (1 / 3))) := by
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
  -- the four soft-first words
  have w1 := D3_word_tendsto ht ht ht1 ht1 ht0 ht0
  have w2 := D3_word_tendsto ht h2t ht1 h2t1 ht0 h2t0
  have w3 := D3_word_tendsto h2t ht h2t1 ht1 h2t0 ht0
  have w4 := D3_word_tendsto h2t h2t h2t1 h2t1 h2t0 h2t0
  have hW := (((w1.const_mul (-36864)).add (w2.const_mul 36864)).add (w3.const_mul 73728)).sub (w4.const_mul 73728)
  rw [show (-36864 : ℝ) * 0 + 36864 * 0 + 73728 * 0 - 73728 * 0 = 0 by norm_num] at hW
  -- the letter families
  obtain ⟨E2t, E2t0, E2tl, E2tc⟩ := fam_lE (k := 2) (by norm_num) (⟨1, rfl⟩ : Even 2) ht ht1 ht0
  obtain ⟨O5t, O5t0, O5tl, O5tc⟩ := fam_lO (k := 5) (by norm_num) (by decide) ht ht1 ht0
  obtain ⟨O52, O520, O52l, O52c⟩ := fam_lO (k := 5) (by norm_num) (by decide) h2t h2t1 h2t0
  obtain ⟨O3t, O3t0, O3tl, O3tc⟩ := fam_lO (k := 3) (by norm_num) (by decide) ht ht1 ht0
  obtain ⟨O32, O320, O32l, O32c⟩ := fam_lO (k := 3) (by norm_num) (by decide) h2t h2t1 h2t0
  obtain ⟨E4t, E4t0, E4tl, E4tc⟩ := fam_lE (k := 4) (by norm_num) (⟨2, rfl⟩ : Even 4) ht ht1 ht0
  obtain ⟨E42, E420, E42l, E42c⟩ := fam_lE (k := 4) (by norm_num) (⟨2, rfl⟩ : Even 4) h2t h2t1 h2t0
  obtain ⟨K0, κ0, hZ0⟩ := isPP_lE_four_zero.exists_isPPc
  -- the hard part
  have r1 := tendsto_RI2_pair (by norm_num) (by norm_num) E2t O5t E2t0 O5t0 E2tl O5tl E2tc tendsto_const_nhds O5tc
    tendsto_const_nhds
  have r2 := tendsto_RI2_pair (by norm_num) (by norm_num) E2t O52 E2t0 O520 E2tl O52l E2tc tendsto_const_nhds O52c
    tendsto_const_nhds
  have r3 := tendsto_RI2_pair (h := fun _ => lE 4 0) (by norm_num) (by norm_num) O3t
    (Eventually.of_forall (fun _ => hZ0)) O3t0 hZ0 O3tl (fun y _ => tendsto_const_nhds) O3tc tendsto_const_nhds
    tendsto_const_nhds tendsto_const_nhds
  have r4 := tendsto_RI2_pair (by norm_num) (by norm_num) O3t E4t O3t0 E4t0 O3tl E4tl O3tc tendsto_const_nhds E4tc
    tendsto_const_nhds
  have r5 := tendsto_RI2_pair (by norm_num) (by norm_num) O3t E42 O3t0 E420 O3tl E42l O3tc tendsto_const_nhds E42c
    tendsto_const_nhds
  have hRD : Tendsto (fun s => RD3 (1 / 3 - s)) (𝓝[>] 0) (𝓝 (RD3 (1 / 3))) := by
    unfold RD3
    exact ((((r1.const_mul 221184).sub (r2.const_mul 221184)).sub (r3.const_mul 663552)).add
      (r4.const_mul 552960)).add (r5.const_mul 110592)
  -- RI₁ of the soft letter
  have hR1 : Tendsto (fun s => RI1 (lO 3 (1 - 3 * s))) (𝓝[>] 0)
      (𝓝 ((1 / 2 - 1) * ((bernoulli (3 - 1) : ℝ) / ((3 - 1 : ℕ) : ℝ)))) := by
    have h := ((by fun_prop : Continuous fun s : ℝ => (1 / 2 - (1 - 3 * s)) * ((bernoulli (3 - 1) : ℝ)
      / ((3 - 1 : ℕ) : ℝ))).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rw [mul_zero, sub_zero] at h
    refine h.congr' ?_
    filter_upwards [hev] with s hs
    rw [RI1_lO (k := 3) (by norm_num) (by decide) (x := 1 - 3 * s) (by linarith [hs.2]) (by linarith [hs.1])]
  -- the leading Mellin term
  have h3 : Tendsto (fun s : ℝ => 3 * s) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h : Tendsto (fun s : ℝ => 3 * s) (𝓝 0) (𝓝 (3 * 0)) := (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul 3
      rw [mul_zero] at h
      exact h.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact Set.mem_Ioi.mpr (mul_pos (by norm_num) (show (0 : ℝ) < s from hs))
  have hM := (tendsto_Mstar_lO_soft (l := 3) (by norm_num) (by decide) (r := 4) (by norm_num)).comp h3
  have e4 : (1 : ℤ) - ((3 + (4 - 1) - 1 : ℕ) : ℤ) = -((4 : ℕ) : ℤ) := by norm_num
  have hM' : Tendsto (fun s => Mstar (lO 3 (1 - 3 * s)) (1 - ((3 + (4 - 1) - 1 : ℕ) : ℤ)) - LeadD3 s) (𝓝[>] 0)
      (𝓝 0) := by
    rw [e4]
    exact hM
  -- the coefficients converge
  have a11 := (O3tc.mul (E4tc.div_const (((4 : ℕ) : ℝ) - 1))).div_const ((((3 + (4 - 1) : ℕ) : ℝ) - 1))
  have a12 := (O3tc.mul (E42c.div_const (((4 : ℕ) : ℝ) - 1))).div_const ((((3 + (4 - 1) : ℕ) : ℝ) - 1))
  have a13 := (O32c.mul (E4tc.div_const (((4 : ℕ) : ℝ) - 1))).div_const ((((3 + (4 - 1) : ℕ) : ℝ) - 1))
  have a14 := (O32c.mul (E42c.div_const (((4 : ℕ) : ℝ) - 1))).div_const ((((3 + (4 - 1) : ℕ) : ℝ) - 1))
  have p1 := a11.mul hM'
  rw [mul_zero] at p1
  have p2 := a12.mul hM'
  rw [mul_zero] at p2
  have p3 := a13.mul hM'
  rw [mul_zero] at p3
  have p4 := a14.mul hM'
  rw [mul_zero] at p4
  have hA := (((p1.const_mul (-36864)).add (p2.const_mul 36864)).add (p3.const_mul 73728)).sub (p4.const_mul 73728)
  rw [show (-36864 : ℝ) * 0 + 36864 * 0 + 73728 * 0 - 73728 * 0 = 0 by norm_num] at hA
  have hlim := ((hR1.mul hRD).sub hW).sub hA
  rw [show (1 / 2 - 1) * ((bernoulli (3 - 1) : ℝ) / ((3 - 1 : ℕ) : ℝ)) * RD3 (1 / 3) - 0 - 0
    = (1 / 2 - 1) * ((bernoulli (3 - 1) : ℝ) / ((3 - 1 : ℕ) : ℝ)) * RD3 (1 / 3) by ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [hev] with s hs
  have hs0 : 0 < 1 / 3 - s := by linarith [hs.2]
  have hs1 : 1 / 3 - s < 1 / 3 := by linarith [hs.1]
  have eM0 : Mstar (lO 3 (1 - 3 * s)) (1 - ((0 : ℕ) : ℤ)) = RI1 (lO 3 (1 - 3 * s)) := by
    have hf := isPP_lO (k := 3) (by norm_num) (by decide) (x := 1 - 3 * s) (by linarith [hs.2]) (by linarith [hs.1])
    obtain ⟨c0, c1⟩ := coeff_CX_pow_zero_one ((-1) ^ ((3 - 1) / 2) * (bernoulliFun 3 (1 - 3 * s) / ((3 : ℕ) : ℝ)))
      (k := 3) (by norm_num)
    rw [RI1_eq_Mstar hf c0 c1]
    norm_num
  have eA2 : -36864 * a2D3 (1 / 3 - s) (1 / 3 - s) + 36864 * a2D3 (1 / 3 - s) (2 * (1 / 3 - s))
      + 73728 * a2D3 (2 * (1 / 3 - s)) (1 / 3 - s) - 73728 * a2D3 (2 * (1 / 3 - s)) (2 * (1 / 3 - s)) = 0 := by
    unfold a2D3
    rw [czH_lE4 (v := 1 / 3 - s) hs0 (by linarith), czH_lE4 (v := 2 * (1 / 3 - s)) (by linarith) (by linarith)]
    ring
  rw [GD3_eq hs0 hs1]
  unfold QD3 PD3 ED3 a1D3 aO3 aE4
  rw [show (3 : ℝ) * (1 / 3 - s) = 1 - 3 * s by ring]
  beta_reduce
  linear_combination (-36864 * RI2 (lO 3 (1 / 3 - s)) (lE 4 (1 / 3 - s))
      + 36864 * RI2 (lO 3 (1 / 3 - s)) (lE 4 (2 * (1 / 3 - s)))
      + 73728 * RI2 (lO 3 (2 * (1 / 3 - s))) (lE 4 (1 / 3 - s))
      - 73728 * RI2 (lO 3 (2 * (1 / 3 - s))) (lE 4 (2 * (1 / 3 - s)))) * eM0
    + Mstar (lO 3 (1 - 3 * s)) (1 - ((3 - 1 : ℕ) : ℤ)) * eA2

end Tower.C6
