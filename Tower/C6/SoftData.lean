import Mathlib
import Tower.C6.SoftZ

/-!
# Wave C6-L140: the three soft letters in the `Z`-frame

For `ε ∈ (0, 1/2]` and `Z ≥ 1` (`D3 = lO₃(1-ε)`, `D4 = lE₄(1-ε) - lE₄(0)`, `S2 = lE₂(1-ε)`):
* `D3(1/Z) = Z³ (a_{O3}(1-ε) - ε² S(εZ) + H₃)`, `H₃ = hT₃(1-ε) - hTp₃(ε)` (**`D3_z`**, **`D3_pp`**);
* `D4(1/Z) = Z⁴ (a_{E4}(1-ε) + 1/120 - ε³ S(εZ) + H₄)`, `H₄ = 2 lc₄(0) - hT₄(1-ε) - hTp₄(ε)` (**`D4_z`**, **`D4_pp`**);
* `S2(1/Z) = -Z² (B₂(1-ε)/2 - ε S(εZ) + H₂)`, `H₂ = -hT₂(1-ε) - hTp₂(ε)` (**`S2_z`**, **`S2_pp`**);
each rest is `O(e^{-πZ/2})` (`abs_HD3_le`, `abs_HD4_le`, `abs_HS2_le`), continuous, and `H₃, H₄ → 0` as `ε → 0⁺`.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

/-! ### D3 -/

noncomputable def HD3 (ε Z : ℝ) : ℝ := hT 3 (1 - ε) Z - hTp 3 ε Z

theorem D3_pp {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    IsPP (lO 3 (1 - ε)) (Polynomial.C (1 * aO3 (1 - ε)) * Polynomial.X ^ 3) (Polynomial.C 0) := by
  rw [one_mul]
  exact isPP_lO (k := 3) (by norm_num) (by decide) (by linarith) (by linarith)

theorem D3_z {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {Z : ℝ} (hZ : 0 < Z) :
    lO 3 (1 - ε) Z⁻¹ = 1 * Z ^ 3 * (aO3 (1 - ε) + (-1) * ε ^ (3 - 1) * Sb (ε * Z) + HD3 ε Z) := by
  rw [lO3_inv hε0 hε1 hZ]
  have e : a3w (1 - ε) = aO3 (1 - ε) := rfl
  rw [e, show (3 - 1 : ℕ) = 2 from rfl]
  unfold HD3
  ring

theorem abs_HD3_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) {Z : ℝ} (hZ : 1 ≤ Z) :
    |HD3 ε Z| ≤ 2 ^ (3 - 1) * (hT 3 1 (1 / 2) + hT 3 (1 / 2) (1 / 2)) * Real.exp (-(π / 2 * Z)) := by
  unfold HD3
  rw [abs_sub_comm]
  exact abs_H_le 3 hε0 hε1 hZ

theorem continuousOn_HD3 {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) : ContinuousOn (HD3 ε) (Ici 1) :=
  (continuousOn_hT_Ici 3 (by linarith) (by linarith)).sub (continuousOn_hTp_Ici 3 hε0 (by linarith))

theorem tendsto_HD3 {Z : ℝ} (hZ : 0 < Z) : Tendsto (fun ε => HD3 ε Z) (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_hT_one_sub 3 hZ).sub (tendsto_hTp 3 hZ)
  rw [sub_self] at h
  exact h

/-! ### D4 -/

noncomputable def HD4 (ε Z : ℝ) : ℝ := 2 * lc 4 0 Z - hT 4 (1 - ε) Z - hTp 4 ε Z

theorem D4_pp {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    IsPP (D4f (1 - ε)) (Polynomial.C (1 * (aE4 (1 - ε) - (-1 / 120))) * Polynomial.X ^ 4) (Polynomial.C 0) := by
  have h := isPP_D4f (x := 1 - ε) (by linarith) (by linarith)
  have hA : Polynomial.C (aE4 (1 - ε)) * Polynomial.X ^ 4 + Polynomial.C (-1) * (Polynomial.C (-1 / 120) * Polynomial.X ^ 4)
      = Polynomial.C (1 * (aE4 (1 - ε) - (-1 / 120))) * Polynomial.X ^ 4 := by
    have hC : Polynomial.C (aE4 (1 - ε) - (-1 / 120))
        = Polynomial.C (aE4 (1 - ε)) + Polynomial.C (-1) * Polynomial.C (-1 / 120) := by
      rw [← Polynomial.C_mul, ← Polynomial.C_add]
      congr 1
      ring
    rw [one_mul, hC]
    ring
  have hB : (0 : Polynomial ℝ) = Polynomial.C 0 := (map_zero _).symm
  rw [hA, hB] at h
  exact h

theorem D4_z {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {Z : ℝ} (hZ : 0 < Z) :
    D4f (1 - ε) Z⁻¹ = 1 * Z ^ 4 * ((aE4 (1 - ε) - (-1 / 120)) + (-1) * ε ^ (4 - 1) * Sb (ε * Z) + HD4 ε Z) := by
  have hs := lE_soft (k := 4) (by norm_num) (⟨2, rfl⟩ : Even 4) hε0 hε1 (inv_pos.mpr hZ)
  have hz := lE_four_zero_rem (inv_pos.mpr hZ)
  rw [one_div, inv_inv] at hs
  rw [inv_inv] at hz
  have hz' : lE 4 0 Z⁻¹ = (-1 / 120) * Z ^ 4 - 2 * Z ^ 4 * lc 4 0 Z := by linarith
  unfold D4f HD4 aE4
  rw [hs, hz']
  have e1 : ((-1 : ℝ)) ^ (4 / 2) = 1 := by norm_num
  have e2 : ((4 : ℕ) : ℝ) = 4 := by norm_num
  have e3 : ε ^ (4 - 1) = ε ^ 3 := by norm_num
  rw [e1, e2, e3, one_div, inv_pow, inv_inv]
  ring

theorem abs_HD4_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) {Z : ℝ} (hZ1 : 1 ≤ Z) :
    |HD4 ε Z| ≤ (10 * hT 4 1 (1 / 2) + 8 * hT 4 (1 / 2) (1 / 2)) * Real.exp (-(π / 2 * Z)) := by
  have hpi := Real.pi_pos
  have hZ0 : 0 < Z := by linarith
  have h := tower_diff_bound hε0 hε1 hZ1
  have hZ2 : 0 < Z ^ 2 := by positivity
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hZ2] at h
  have e : Z ^ 2 * |2 * lc 4 0 Z - hT 4 (1 - ε) Z - hTp 4 ε Z|
      ≤ Z ^ 2 * ((10 * hT 4 1 (1 / 2) + 8 * hT 4 (1 / 2) (1 / 2)) * Real.exp (-(π / 2 * Z))) := by
    calc Z ^ 2 * |2 * lc 4 0 Z - hT 4 (1 - ε) Z - hTp 4 ε Z|
        ≤ (10 * hT 4 1 (1 / 2) + 8 * hT 4 (1 / 2) (1 / 2)) * (Z ^ 2 * Real.exp (-(π / 2 * Z))) := h
      _ = _ := by ring
  unfold HD4
  exact le_of_mul_le_mul_left e hZ2

theorem continuousOn_HD4 {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) : ContinuousOn (HD4 ε) (Ici 1) := by
  have hl : ContinuousOn (fun Z => lc 4 0 Z) (Ici 1) :=
    (continuousOn_lc (k := 4) (by norm_num) 0).mono (Ici_subset_Ioi.mpr one_pos)
  exact ((continuousOn_const.mul hl).sub (continuousOn_hT_Ici 4 (by linarith) (by linarith))).sub
    (continuousOn_hTp_Ici 4 hε0 (by linarith))

theorem tendsto_HD4 {Z : ℝ} (hZ : 0 < Z) : Tendsto (fun ε => HD4 ε Z) (𝓝[>] 0) (𝓝 0) := by
  have h := ((tendsto_const_nhds (x := 2 * lc 4 0 Z)).sub (tendsto_hT_one_sub 4 hZ)).sub (tendsto_hTp 4 hZ)
  have e0 : 2 * lc 4 0 Z - hT 4 1 Z - hT 4 1 Z = 0 := by rw [lc_zero_eq_hT_one]; ring
  rw [e0] at h
  exact h

/-! ### S2 -/

noncomputable def HS2 (ε Z : ℝ) : ℝ := -hT 2 (1 - ε) Z - hTp 2 ε Z

theorem S2_pp {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    IsPP (lE 2 (1 - ε)) (Polynomial.C ((-1) * (bernoulliFun 2 (1 - ε) / 2)) * Polynomial.X ^ 2)
      (Polynomial.C ((bernoulli 2 : ℝ) / 2)) := by
  have h := isPP_lE (k := 2) (by norm_num) (⟨1, rfl⟩ : Even 2) (x := 1 - ε) (by linarith) (by linarith)
  have e1 : ((-1 : ℝ)) ^ (2 / 2) * (bernoulliFun 2 (1 - ε) / ((2 : ℕ) : ℝ)) = (-1) * (bernoulliFun 2 (1 - ε) / 2) := by
    norm_num
  have e2 : ((bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ)) = (bernoulli 2 : ℝ) / 2 := by norm_num
  rw [e1, e2] at h
  exact h

theorem S2_z {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {Z : ℝ} (hZ : 0 < Z) :
    lE 2 (1 - ε) Z⁻¹ = (-1) * Z ^ 2 * (bernoulliFun 2 (1 - ε) / 2 + (-1) * ε ^ (2 - 1) * Sb (ε * Z) + HS2 ε Z) := by
  have hs := lE_soft (k := 2) (by norm_num) (⟨1, rfl⟩ : Even 2) hε0 hε1 (inv_pos.mpr hZ)
  rw [one_div, inv_inv] at hs
  rw [hs]
  unfold HS2
  have e1 : ((-1 : ℝ)) ^ (2 / 2) = -1 := by norm_num
  have e2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
  have e3 : (-1 : ℝ) / Z⁻¹ ^ 2 = -Z ^ 2 := by rw [inv_pow, div_inv_eq_mul]; ring
  rw [e1, e2, e3]
  ring

theorem abs_HS2_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) {Z : ℝ} (hZ1 : 1 ≤ Z) :
    |HS2 ε Z| ≤ (2 * hT 2 (1 / 2) (1 / 2) + 2 * hT 2 1 (1 / 2)) * Real.exp (-(π / 2 * Z)) := by
  have hpi := Real.pi_pos
  have hZ0 : 0 < Z := by linarith
  have h1 := hT_one_sub_le 2 hε0.le hε1 hZ0
  have h2 := hTp_le 2 hε0.le (by linarith) hZ0
  have hA := hT_le 2 (x := 1) one_pos le_rfl hZ1
  have hB := hT_le 2 (x := 1 / 2) (by norm_num) (by norm_num) hZ1
  have h8 : (2 : ℝ) ^ (2 - 1) = 2 := by norm_num
  rw [h8] at h1 h2
  have hn1 := hT_nonneg 2 (by linarith : (0 : ℝ) < 1 - ε) Z
  have hn2 := hTp_nonneg 2 hε0.le Z
  have hC1 : 0 ≤ hT 2 1 (1 / 2) := hT_nonneg 2 one_pos _
  have e1 : Real.exp (-(π * 1 * Z)) ≤ Real.exp (-(π / 2 * Z)) := Real.exp_le_exp.mpr (by nlinarith)
  have e2 : Real.exp (-(π * (1 / 2) * Z)) = Real.exp (-(π / 2 * Z)) := by congr 1; ring
  rw [e2] at hB
  have pA := mul_le_mul_of_nonneg_left e1 hC1
  have hC2 : 0 ≤ hT 2 (1 / 2) (1 / 2) := hT_nonneg 2 (by norm_num) _
  have q1 := mul_nonneg hC1 (Real.exp_pos (-(π / 2 * Z))).le
  have q2 := mul_nonneg hC2 (Real.exp_pos (-(π / 2 * Z))).le
  unfold HS2
  rw [abs_le]
  constructor <;> nlinarith

theorem continuousOn_HS2 {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) : ContinuousOn (HS2 ε) (Ici 1) :=
  ((continuousOn_hT_Ici 2 (by linarith) (by linarith)).neg).sub (continuousOn_hTp_Ici 2 hε0 (by linarith))

end Tower.C6
