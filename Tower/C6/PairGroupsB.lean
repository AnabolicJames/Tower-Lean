import Mathlib
import Tower.C6.PairGroupsA

/-!
# Wave C6-L146: the triple `(S2, D4, D4)`

`rp D₄` at `1 - ε` has the Z-frame form `-F̃₂(0) + β Z³ + F̃₂(εZ) + K` (`rp_soft_inv`, `czD4`), and `S₂ = lE₂(1 - ε)` has
`S₂(1/Z) = -Z²(α - εS(εZ) + HS2)`; so `triple_soft_tendsto` applies (**`tri_S2D4`**):
`M*(S₂ (rp D₄)², 1) - ETri - polZero(Atri, 1) → 0`.  The word `6144 RI₃(S₂, D₄, D₄)` is
`3072 M*(S₂ (rp D₄)², 1)` (`rp(D₄ rp D₄) = (rp D₄)²/2`, `GTR_eq`), hence (**`tendsto_GTR`**) `GTR(1/3 - s) - ETR(s) → 0`.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

theorem czD4' {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    czero (D4f (1 - ε)) (Polynomial.C (1 * (aE4 (1 - ε) - (-1 / 120))) * Polynomial.X ^ 4) 0 = -Fbt 2 0 := by
  have h := czD4 hε0 hε1
  rwa [Polynomial.C_0] at h

theorem D4_pp' {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    IsPP (D4f (1 - ε)) (Polynomial.C (1 * (aE4 (1 - ε) - (-1 / 120))) * Polynomial.X ^ 4) 0 := by
  have h := D4_pp hε0 hε1
  rwa [Polynomial.C_0] at h

/-- The pure-power data of `S₂ (rp D₄)²`. -/
theorem isPP_tri {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    IsPP (fun y => lE 2 (1 - ε) y * rp (D4f (1 - ε)) y ^ 2)
      (Atri (-1) (bernoulliFun 2 (1 - ε) / 2) (-Fbt 2 0) (1 * (aE4 (1 - ε) - (-1 / 120)) / (((2 : ℕ) : ℝ) + 1))) 0 := by
  have hD := D4_pp' hε0 hε1
  have c0 : (Polynomial.C (1 * (aE4 (1 - ε) - (-1 / 120))) * Polynomial.X ^ 4).coeff 0 = 0 := by
    rw [Polynomial.coeff_C_mul_X_pow]
    norm_num
  have c1 : (Polynomial.C (1 * (aE4 (1 - ε) - (-1 / 120))) * Polynomial.X ^ 4).coeff 1 = 0 := by
    rw [Polynomial.coeff_C_mul_X_pow]
    norm_num
  have hR := hD.isPP_rp c0 c1
  rw [czD4' hε0 hε1, intB_zero, neg_zero, intA_CXpow (1 * (aE4 (1 - ε) - (-1 / 120))) (m := 4) (by norm_num)] at hR
  have hR2 := (hR.mul hR).congr (fun y _ => (sq (rp (D4f (1 - ε)) y)).symm)
  have hS := S2_pp hε0 hε1
  have h := hS.mul hR2
  have eA : Polynomial.C ((-1) * (bernoulliFun 2 (1 - ε) / 2)) * Polynomial.X ^ 2
      * ((Polynomial.C (1 * (aE4 (1 - ε) - (-1 / 120)) / (((4 : ℕ) : ℝ) - 1)) * Polynomial.X ^ (4 - 1)
          + Polynomial.C (-Fbt 2 0))
        * (Polynomial.C (1 * (aE4 (1 - ε) - (-1 / 120)) / (((4 : ℕ) : ℝ) - 1)) * Polynomial.X ^ (4 - 1)
          + Polynomial.C (-Fbt 2 0)))
      = Atri (-1) (bernoulliFun 2 (1 - ε) / 2) (-Fbt 2 0) (1 * (aE4 (1 - ε) - (-1 / 120)) / (((2 : ℕ) : ℝ) + 1)) := by
    unfold Atri
    rw [show (4 - 1 : ℕ) = 3 from rfl, show (((4 : ℕ) : ℝ) - 1) = (((2 : ℕ) : ℝ) + 1) by norm_num]
    ring
  have eB : Polynomial.C ((bernoulli 2 : ℝ) / 2) * ((0 : Polynomial ℝ) * 0) = 0 := by simp
  rw [eA, eB] at h
  exact h

set_option maxHeartbeats 1000000 in
/-- **The triple at the soft point.** -/
theorem tri_S2D4 : Tendsto (fun ε => Mstar (fun y => lE 2 (1 - ε) y * rp (D4f (1 - ε)) y ^ 2) 1
    - ETri (-1) (-1) 1 (bernoulliFun 2 (1 - ε) / 2) (-Fbt 2 0) (1 * (aE4 (1 - ε) - (-1 / 120)) / (((2 : ℕ) : ℝ) + 1)) ε
    - polZero (Atri (-1) (bernoulliFun 2 (1 - ε) / 2) (-Fbt 2 0)
        (1 * (aE4 (1 - ε) - (-1 / 120)) / (((2 : ℕ) : ℝ) + 1))) 1) (𝓝[>] 0) (𝓝 0) := by
  have hpi := Real.pi_pos
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo (0 : ℝ) (1 / 2) := Ioo_mem_nhdsGT (by norm_num)
  have hc : 0 < π / 2 / 2 := by positivity
  have hc2 : 0 < π / 2 := by positivity
  obtain ⟨CS, hCS⟩ : ∃ C : ℝ, C = 2 * hT 2 (1 / 2) (1 / 2) + 2 * hT 2 1 (1 / 2) := ⟨_, rfl⟩
  obtain ⟨CD, hCD⟩ : ∃ C : ℝ, C = 10 * hT 4 1 (1 / 2) + 8 * hT 4 (1 / 2) (1 / 2) := ⟨_, rfl⟩
  have hCS0 : 0 ≤ CS := by
    rw [hCS]
    exact add_nonneg (mul_nonneg (by norm_num) (hT_nonneg 2 (by norm_num) _)) (mul_nonneg (by norm_num) (hT_nonneg 2 one_pos _))
  have hCD0 : 0 ≤ CD := by
    rw [hCD]
    exact add_nonneg (mul_nonneg (by norm_num) (hT_nonneg 4 one_pos _)) (mul_nonneg (by norm_num) (hT_nonneg 4 (by norm_num) _))
  obtain ⟨CT, hCT⟩ : ∃ C : ℝ, C = CD * ((2 / (π / 2)) ^ 2 * ((2 : ℕ).factorial : ℝ) * (2 / (π / 2))) := ⟨_, rfl⟩
  have hCT0 : 0 ≤ CT := by rw [hCT]; positivity
  have hHD : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u, 1 ≤ u → |HD4 ε u| ≤ CD * Real.exp (-(π / 2 * u)) := by
    filter_upwards [hev] with ε hε u hu
    rw [hCD]
    exact abs_HD4_le hε.1 hε.2.le hu
  have hHi : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IntegrableOn (fun u => u ^ 2 * HD4 ε u) (Ioi 1) := by
    filter_upwards [hev, hHD] with ε hε hb
    exact integrableOn_tail_of_bound 2 hc2 (continuousOn_HD4 hε.1 hε.2.le) hb
  have hα := tendsto_bS2
  have hβ : Tendsto (fun ε : ℝ => 1 * (aE4 (1 - ε) - (-1 / 120)) / (((2 : ℕ) : ℝ) + 1)) (𝓝[>] 0) (𝓝 0) := by
    have h := (tendsto_aE4.const_mul 1).div_const (((2 : ℕ) : ℝ) + 1)
    rw [mul_zero, zero_div] at h
    exact h
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = CS + CT + (|bernoulliFun 2 1 / 2| + 1) + 1 := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  have hE : ∀ Z : ℝ, 1 ≤ Z → Real.exp (-(π / 2 * Z)) ≤ Real.exp (-(π / 2 / 2 * Z)) := fun Z hZ =>
    Real.exp_le_exp.mpr (by nlinarith)
  have hXz : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ Z : ℝ, 1 ≤ Z →
      lE 2 (1 - ε) Z⁻¹ = (-1) * Z ^ 2 * (bernoulliFun 2 (1 - ε) / 2 + (-1) * ε * Sb (ε * Z) + HS2 ε Z) := by
    filter_upwards [hev] with ε hε Z hZ
    have h := S2_z hε.1 (by linarith [hε.2]) (by linarith : (0 : ℝ) < Z)
    rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one] at h
    exact h
  have hRz : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ Z : ℝ, 1 ≤ Z →
      rp (D4f (1 - ε)) Z⁻¹ = -Fbt 2 0 + 1 * (aE4 (1 - ε) - (-1 / 120)) / (((2 : ℕ) : ℝ) + 1) * Z ^ 3
        + 1 * Fbt 2 (ε * Z) + (-1) * (∫ u in Ioi Z, u ^ 2 * HD4 ε u) := by
    filter_upwards [hev, hHi] with ε hε hi Z hZ
    have hY := D4_pp' hε.1 (by linarith [hε.2])
    have hYz : ∀ u : ℝ, 1 ≤ u → D4f (1 - ε) u⁻¹ = 1 * (aE4 (1 - ε) - (-1 / 120)) * u ^ (2 + 2)
        + 1 * u ^ (2 + 2) * ((-1) * ε ^ (2 + 1) * Sb (ε * u) + HD4 ε u) := by
      intro u hu
      rw [D4_z hε.1 (by linarith [hε.2]) (by linarith : (0 : ℝ) < u), show (4 - 1 : ℕ) = 2 + 1 from rfl]
      ring
    have h := rp_soft_inv (q := 2) hε.1 hY hYz hi hZ
    have hcz' : czero (D4f (1 - ε)) (Polynomial.C (1 * (aE4 (1 - ε) - (-1 / 120))) * Polynomial.X ^ (2 + 2)) 0
        = -Fbt 2 0 := czD4' hε.1 (by linarith [hε.2])
    rw [hcz'] at h
    rw [h]
    ring
  have hK4 : 0 ≤ 4 * lcA 4 / π := div_nonneg (mul_nonneg (by norm_num) (lcA_nonneg 4)) hpi.le
  have hKD : 0 ≤ 4 * (P4c + lcA 4) := by have := P4c_nonneg; have := lcA_nonneg 4; positivity
  have hTK : 0 ≤ KS2 * (4 * lcA 4 / π) ^ 2 := mul_nonneg KS2_nonneg (sq_nonneg _)
  have hTb : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y, 1 ≤ y →
      |lE 2 (1 - ε) y * rp (D4f (1 - ε)) y ^ 2| ≤ (KS2 * (4 * lcA 4 / π) ^ 2 + 1) * Real.exp (-(π * y)) := by
    filter_upwards [hev] with ε hε y hy
    have h1 := lE2_top (1 - ε) hy
    have h2 := abs_rp_D4_top hε.1 (by linarith [hε.2]) hy
    have he1 : Real.exp (-(π * y)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have he0 := (Real.exp_pos (-(π * y))).le
    have h3 : |rp (D4f (1 - ε)) y ^ 2| ≤ (4 * lcA 4 / π) ^ 2 * Real.exp (-(π * y)) := by
      rw [abs_pow]
      calc |rp (D4f (1 - ε)) y| ^ 2 ≤ (4 * lcA 4 / π * Real.exp (-(π * y))) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) h2 2
        _ = (4 * lcA 4 / π) ^ 2 * (Real.exp (-(π * y)) * Real.exp (-(π * y))) := by ring
        _ ≤ (4 * lcA 4 / π) ^ 2 * (Real.exp (-(π * y)) * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he1 he0) (sq_nonneg _)
        _ = (4 * lcA 4 / π) ^ 2 * Real.exp (-(π * y)) := by ring
    exact abs_mul_top_le KS2_nonneg h1 h3
  have hTlim : ∀ y : ℝ, 1 ≤ y → Tendsto (fun ε => (fun _ => (1 : ℝ)) ε
      * (lE 2 (1 - ε) y * rp (D4f (1 - ε)) y ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    intro y hy
    have hy0 : 0 < y := by linarith
    have hr := tendsto_rp_zero (l := 𝓝[>] (0 : ℝ)) (F := fun ε => D4f (1 - ε))
      (A := fun ε => Polynomial.C (1 * (aE4 (1 - ε) - (-1 / 120))) * Polynomial.X ^ 4) hpi hKD
      (by filter_upwards [hev] with ε hε; exact D4_pp' hε.1 (by linarith [hε.2]))
      (Eventually.of_forall (fun ε y hy0 _ => D4f_bot _ hy0))
      (Eventually.of_forall (fun ε y hy => D4f_top _ hy))
      (fun y hy => tendsto_D4f_pt hy) hy0
    have hb : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |lE 2 (1 - ε) y * rp (D4f (1 - ε)) y| ≤ KS2 * (4 * lcA 4 / π) := by
      filter_upwards [hev] with ε hε
      have he1 : Real.exp (-(π * y)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have h2 := abs_rp_D4_top hε.1 (by linarith [hε.2]) hy
      have h2' : |rp (D4f (1 - ε)) y| ≤ 4 * lcA 4 / π := h2.trans (mul_le_of_le_one_right hK4 he1)
      rw [abs_mul]
      exact mul_le_mul (lE2_top _ hy) h2' (abs_nonneg _) KS2_nonneg
    have h := ev_bdd_mul_tendsto_zero hb hr
    refine h.congr' (Eventually.of_forall (fun ε => ?_))
    beta_reduce
    ring
  have hTc : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ContinuousOn (fun y => lE 2 (1 - ε) y * rp (D4f (1 - ε)) y ^ 2) (Ioi 0) := by
    filter_upwards [hev] with ε hε
    exact (isPP_tri hε.1 (by linarith [hε.2])).continuousOn
  have hTμ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |(fun _ => (1 : ℝ)) ε| ≤ KS2 * (4 * lcA 4 / π) ^ 2 + 1 := by
    refine Eventually.of_forall (fun ε => ?_)
    show |(1 : ℝ)| ≤ _
    rw [abs_one]
    linarith
  have htop0 := top_soft_tendsto (F := fun ε y => lE 2 (1 - ε) y * rp (D4f (1 - ε)) y ^ 2)
    (μ := fun _ => (1 : ℝ)) 0 hpi (by linarith) hTc hTb hTμ hTlim
  have htop : Tendsto (fun ε => ∫ y in Ioi (1 : ℝ), lE 2 (1 - ε) y * rp (D4f (1 - ε)) y ^ 2 * y ^ ((1 : ℤ) - 1))
      (𝓝[>] 0) (𝓝 0) := by
    refine htop0.congr' (Eventually.of_forall (fun ε => ?_))
    simp only [one_mul, Nat.cast_zero, sub_zero, sub_self, zpow_zero, mul_one]
  have hPP : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsPP (fun y => lE 2 (1 - ε) y * rp (D4f (1 - ε)) y ^ 2)
      (Atri (-1) (bernoulliFun 2 (1 - ε) / 2) (-Fbt 2 0) (1 * (aE4 (1 - ε) - (-1 / 120)) / (((2 : ℕ) : ℝ) + 1))) 0 := by
    filter_upwards [hev] with ε hε
    exact isPP_tri hε.1 (by linarith [hε.2])
  have hcz : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (fun _ : ℝ => -Fbt 2 0) ε = -1 * Fbt 2 0 :=
    Eventually.of_forall (fun ε => by show -Fbt 2 0 = -1 * Fbt 2 0; ring)
  have hCS1 : CS ≤ C := by rw [hC]; have := abs_nonneg (bernoulliFun 2 1 / 2); linarith
  have hCT1 : CT ≤ C := by rw [hC]; have := abs_nonneg (bernoulliFun 2 1 / 2); linarith
  have hH : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ Z, 1 ≤ Z → |HS2 ε Z| ≤ C * Real.exp (-(π / 2 / 2 * Z)) := by
    filter_upwards [hev] with ε hε Z hZ
    have h1 := abs_HS2_le hε.1 hε.2.le hZ
    rw [← hCS] at h1
    have h2 := mul_le_mul_of_nonneg_left (hE Z hZ) hCS0
    have h4 := mul_le_mul_of_nonneg_right hCS1 (Real.exp_pos (-(π / 2 / 2 * Z))).le
    linarith
  have hK : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ Z, 1 ≤ Z →
      |(-1) * (∫ u in Ioi Z, u ^ 2 * HD4 ε u)| ≤ C * Real.exp (-(π / 2 / 2 * Z)) := by
    filter_upwards [hHD] with ε hb Z hZ
    have h1 := abs_tail_le 2 hc2 hCD0 hb hZ
    rw [← hCT] at h1
    rw [abs_mul, abs_neg, abs_one, one_mul]
    have h4 := mul_le_mul_of_nonneg_right hCT1 (Real.exp_pos (-(π / 2 / 2 * Z))).le
    linarith
  have hbd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |bernoulliFun 2 (1 - ε) / 2| ≤ C
      ∧ |1 * (aE4 (1 - ε) - (-1 / 120)) / (((2 : ℕ) : ℝ) + 1)| ≤ C := by
    filter_upwards [ev_abs_le_of_tendsto hα, ev_abs_le_of_tendsto hβ] with ε h1 h2
    rw [abs_zero] at h2
    refine ⟨?_, ?_⟩
    · rw [hC]; linarith [abs_nonneg (bernoulliFun 2 1 / 2)]
    · rw [hC]; linarith [abs_nonneg (bernoulliFun 2 1 / 2)]
  have hKl : ∀ Z : ℝ, 1 ≤ Z → Tendsto (fun ε => (-1) * (∫ u in Ioi Z, u ^ 2 * HD4 ε u)) (𝓝[>] 0) (𝓝 0) := by
    intro Z hZ
    have h := (tendsto_tail 2 hc2 hCD0 hHD hHi (fun u hu => tendsto_HD4 (by linarith)) hZ).const_mul (-1)
    rw [mul_zero] at h
    exact h
  exact triple_soft_tendsto (X := fun ε => lE 2 (1 - ε)) (R := fun ε => rp (D4f (1 - ε))) (HX := HS2)
    (KR := fun ε Z => (-1) * ∫ u in Ioi Z, u ^ 2 * HD4 ε u) (α := fun ε => bernoulliFun 2 (1 - ε) / 2)
    (cz := fun _ => -Fbt 2 0) (β := fun ε => 1 * (aE4 (1 - ε) - (-1 / 120)) / (((2 : ℕ) : ℝ) + 1))
    (ρ := -1) (s := -1) (τ := 1) (C := C) (c := π / 2 / 2)
    hc hC0 hPP hXz hRz hcz hH hK hbd hβ hKl htop

/-! ### The triple word -/

/-- The word `(S2, D4, D4)`. -/
noncomputable def GTR (t : ℝ) : ℝ := 6144 * RI3 (lE 2 (3 * t)) (D4f (3 * t)) (D4f (3 * t))

/-- The explicit leading function. -/
noncomputable def ETR (s : ℝ) : ℝ :=
  6144 * (1 / 2) * (ETri (-1) (-1) 1 (bernoulliFun 2 (1 - 3 * s) / 2) (-Fbt 2 0)
      (1 * (aE4 (1 - 3 * s) - (-1 / 120)) / (((2 : ℕ) : ℝ) + 1)) (3 * s)
    + polZero (Atri (-1) (bernoulliFun 2 (1 - 3 * s) / 2) (-Fbt 2 0)
      (1 * (aE4 (1 - 3 * s) - (-1 / 120)) / (((2 : ℕ) : ℝ) + 1))) 1)

theorem GTR_eq {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    RI3 (lE 2 x) (D4f x) (D4f x) = 1 / 2 * Mstar (fun y => lE 2 x y * rp (D4f x) y ^ 2) 1 := by
  have hSp := isPP_lE (k := 2) (by norm_num) (⟨1, rfl⟩ : Even 2) hx0 hx1
  have hS := isLetter_lE (k := 2) (by norm_num) (⟨1, rfl⟩ : Even 2) hx0 hx1
  have hDl := isLetter_D4f hx0 hx1
  have hG := hDl.mul hDl.hasPP_rp
  obtain ⟨A, B, hPP, c0, c1⟩ := hS.mul hG.hasPP_rp
  have hD := isPP_D4f hx0 hx1
  obtain ⟨d0, d1⟩ := D4f_coeff x
  have hR := hD.isPP_rp d0 d1
  have hF := hD.mul hR
  rw [zero_mul] at hF
  have hR2 := (hR.mul hR).congr (fun y _ => (sq (rp (D4f x) y)).symm)
  have hQ : HasPP (fun y => lE 2 x y * rp (D4f x) y ^ 2) := ⟨_, _, hSp.mul hR2⟩
  rw [RI3_eq_RI1, RI1_eq_Mstar hPP c0 c1,
    Mstar_congr_pos hPP (g := fun y => 1 / 2 * (lE 2 x y * rp (D4f x) y ^ 2)) (fun y hy => by
      beta_reduce
      rw [rp_mul_rp_self hD hF hy]
      ring) 1]
  exact Mstar_const_mul hQ (1 / 2) 1

/-- **The triple group at the cusp.** -/
theorem tendsto_GTR : Tendsto (fun s => GTR (1 / 3 - s) - ETR s) (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_comp_three tri_S2D4).const_mul (6144 * (1 / 2))
  rw [mul_zero] at h
  refine h.congr' ?_
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo (0 : ℝ) (1 / 6) := Ioo_mem_nhdsGT (by norm_num)
  filter_upwards [hev] with s hs
  show _ = GTR (1 / 3 - s) - ETR s
  unfold GTR ETR
  rw [show 3 * (1 / 3 - s) = 1 - 3 * s by ring, GTR_eq (by linarith [hs.2]) (by linarith [hs.1])]
  ring

end Tower.C6
