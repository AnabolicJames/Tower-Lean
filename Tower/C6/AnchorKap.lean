import Mathlib
import Tower.C6.AnchorCot
import Tower.C6.C3Letters

/-!
# The anchor, Ψ-side step 4: the soft letters `κ_K(1 - 3s)`, `K = 1..5`, to `o(1)`

Written by `tools/gen_anchorkap.py`.  With `w = 3πs·cot(3πs)` (`wS`) and `κ₁(1 - 3s) = -w/(6πs)` (`kap_one_soft`), `kap_solved` makes
`κ_K(1 - 3s)` a polynomial in `w/s`.  Substituting `W₄(3πs) = 1 - (3πs)²/3 - (3πs)⁴/45` gives the Laurent part

`Λ₁ = -1/(6πs)`, `Λ₂ = -1/12 - 1/(36π²s²)`, `Λ₃ = 1/(108π³s³)`, `Λ₄ = 1/120 + 1/(216π⁴s⁴)`, `Λ₅ = -1/(324π⁵s⁵)`,

and **`kapK_soft_eq`**: `κ_K(1 - 3s) = Λ_K(s) + s·T_K(s) + vS(s)·U_K(s, w)` with polynomials `T_K`, `U_K` and
`vS = (w - W₄)/s⁵ → 0` (**`tendsto_vS`**, from `ucot_le`, `ucot_ge`).  Hence **`kapK_soft`**: `κ_K(1 - 3s) - Λ_K(s) → 0` as `s → 0⁺`.
-/

namespace Tower.C6

open Real Filter Topology Set

/-- `w(s) = 3πs·cot(3πs)`. -/
noncomputable def wS (s : ℝ) : ℝ := 3 * π * s * Real.cot (3 * π * s)

/-- `vS(s) = (w(s) - W₄(3πs))/s⁵`. -/
noncomputable def vS (s : ℝ) : ℝ := (wS s - (1 - (3 * π * s) ^ 2 / 3 - (3 * π * s) ^ 4 / 45)) / s ^ 5

theorem vS_bounds {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / (3 * π)) :
    -((3 * π) ^ 6 * s / 360) ≤ vS s ∧ vS s ≤ 0 := by
  have h3 : 0 < 3 * π := by positivity
  have hu0 : 0 < 3 * π * s := by positivity
  have hu1 : 3 * π * s ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hs1.le h3.le
    rwa [mul_one_div_cancel h3.ne'] at h
  have hl := ucot_le hu0 hu1
  have hg := ucot_ge hu0 hu1
  have h5 : 0 < s ^ 5 := by positivity
  unfold vS wS
  constructor
  · rw [le_div_iff₀ h5]
    have e : -((3 * π) ^ 6 * s / 360) * s ^ 5 = -((3 * π * s) ^ 6 / 360) := by ring
    rw [e]
    linarith
  · rw [div_le_iff₀ h5, zero_mul]
    linarith

/-- **`vS(s) → 0`** as `s → 0⁺`. -/
theorem tendsto_vS : Tendsto vS (𝓝[>] 0) (𝓝 0) := by
  have hc : (0 : ℝ) < 1 / (3 * π) := by positivity
  have hlow : Tendsto (fun s : ℝ => -((3 * π) ^ 6 * s / 360)) (𝓝[>] 0) (𝓝 0) := by
    have hc' : Continuous (fun s : ℝ => -((3 * π) ^ 6 * s / 360)) := by fun_prop
    exact tendsto_nhdsWithin_of_tendsto_nhds (hc'.tendsto' 0 0 (by simp))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT hc] with s hs
    exact (vS_bounds hs.1 hs.2).1
  · filter_upwards [Ioo_mem_nhdsGT hc] with s hs
    exact (vS_bounds hs.1 hs.2).2

theorem wS_eq {s : ℝ} (hs : s ≠ 0) :
    wS s = (1 - (3 * π * s) ^ 2 / 3 - (3 * π * s) ^ 4 / 45) + s ^ 5 * vS s := by
  have h5 : s ^ 5 ≠ 0 := pow_ne_zero 5 hs
  unfold vS
  rw [mul_div_cancel₀ _ h5]
  ring

/-- **`w(s) → 1`** as `s → 0⁺`. -/
theorem tendsto_wS : Tendsto wS (𝓝[>] 0) (𝓝 1) := by
  have hev : (fun s => (1 - (3 * π * s) ^ 2 / 3 - (3 * π * s) ^ 4 / 45) + s ^ 5 * vS s) =ᶠ[𝓝[>] 0] wS := by
    filter_upwards [eventually_mem_nhdsWithin] with s hs
    exact (wS_eq (ne_of_gt hs)).symm
  refine Tendsto.congr' hev ?_
  have h1 : Tendsto (fun s : ℝ => 1 - (3 * π * s) ^ 2 / 3 - (3 * π * s) ^ 4 / 45) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun s : ℝ => 1 - (3 * π * s) ^ 2 / 3 - (3 * π * s) ^ 4 / 45) := by fun_prop
    exact tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto' 0 1 (by simp))
  have h2 : Tendsto (fun s : ℝ => s ^ 5) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun s : ℝ => s ^ 5) := by fun_prop
    exact tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto' 0 0 (by simp))
  have h3 := h1.add (h2.mul tendsto_vS)
  rw [zero_mul, add_zero] at h3
  exact h3

/-- **`f = Λ + s·T + vS·U(s, w)` near `0⁺` gives `f - Λ → 0`.** -/
theorem tendsto_soft_of_eq {f Λ T : ℝ → ℝ} {U : ℝ → ℝ → ℝ} (hT : Continuous T)
    (hU : Continuous fun p : ℝ × ℝ => U p.1 p.2)
    (heq : ∀ s, 0 < s → s < 1 / (3 * π) → f s = Λ s + s * T s + vS s * U s (wS s)) :
    Tendsto (fun s => f s - Λ s) (𝓝[>] 0) (𝓝 0) := by
  have hc : (0 : ℝ) < 1 / (3 * π) := by positivity
  have hev : (fun s => s * T s + vS s * U s (wS s)) =ᶠ[𝓝[>] 0] (fun s => f s - Λ s) := by
    filter_upwards [Ioo_mem_nhdsGT hc] with s hs
    rw [heq s hs.1 hs.2]
    ring
  refine Tendsto.congr' hev ?_
  have h1 : Tendsto (fun s => s * T s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds ((continuous_id.mul hT).tendsto' 0 0 (by simp))
  have hs0 : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h2 : Tendsto (fun s => U s (wS s)) (𝓝[>] 0) (𝓝 (U 0 1)) :=
    (hU.tendsto (0, 1)).comp (hs0.prodMk_nhds tendsto_wS)
  have h3 := tendsto_vS.mul h2
  rw [zero_mul] at h3
  have h4 := h1.add h3
  rw [add_zero] at h4
  exact h4

theorem soft_small {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / (3 * π)) : 0 < 1 - 3 * s ∧ 1 - 3 * s < 1 := by
  have h3 : 0 < 3 * π := by positivity
  have h := (lt_div_iff₀ h3).mp hs1
  have hp := Real.pi_gt_three
  constructor <;> nlinarith

/-- `Λ_1(s)`. -/
noncomputable def LK1 (s : ℝ) : ℝ := (-1) / (6*π*s)

noncomputable def TK1 (s : ℝ) : ℝ :=
  ((1 : ℝ) / 2) * π
      + ((3 : ℝ) / 10) * s ^ 2 * π ^ 3

noncomputable def UK1 (s w : ℝ) : ℝ :=
  ((-1 : ℝ) / 6) * s ^ 4 / π ^ 1

set_option maxHeartbeats 1600000 in
theorem kap1_soft_eq {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / (3 * π)) :
    kap 1 (1 - 3 * s) = LK1 s + s * TK1 s + vS s * UK1 s (wS s) := by
  have hs : s ≠ 0 := hs0.ne'
  have hp : π ≠ 0 := Real.pi_ne_zero
  have hw : kap 1 (1 - 3 * s) = -wS s / (6 * π * s) := by
    rw [kap_one_soft hs]
    unfold wS
    ring
  rw [hw]
  unfold LK1 TK1 UK1 vS
  field_simp
  ring

/-- **`κ_1(1 - 3s) - Λ_1(s) → 0`** as `s → 0⁺`. -/
theorem kap1_soft : Tendsto (fun s => kap 1 (1 - 3 * s) - LK1 s) (𝓝[>] 0) (𝓝 0) :=
  tendsto_soft_of_eq (T := TK1) (U := UK1) (by unfold TK1; fun_prop) (by unfold UK1; fun_prop)
    (fun s hs0 hs1 => kap1_soft_eq hs0 hs1)

/-- `Λ_2(s)`. -/
noncomputable def LK2 (s : ℝ) : ℝ := (-1) / (12) + (-1) / (36*π^2*s^2)

noncomputable def TK2 (s : ℝ) : ℝ :=
  ((-3 : ℝ) / 20) * s * π ^ 2
      + ((-3 : ℝ) / 10) * s ^ 3 * π ^ 4
      + ((-9 : ℝ) / 100) * s ^ 5 * π ^ 6

noncomputable def UK2 (s w : ℝ) : ℝ :=
  ((-1 : ℝ) / 36) * s ^ 3 / π ^ 2
      + ((-1 : ℝ) / 36) * s ^ 3 * w / π ^ 2
      + ((1 : ℝ) / 12) * s ^ 5
      + ((1 : ℝ) / 20) * s ^ 7 * π ^ 2

set_option maxHeartbeats 1600000 in
theorem kap2_soft_eq {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / (3 * π)) :
    kap 2 (1 - 3 * s) = LK2 s + s * TK2 s + vS s * UK2 s (wS s) := by
  have hs : s ≠ 0 := hs0.ne'
  have hp : π ≠ 0 := Real.pi_ne_zero
  have hw : kap 1 (1 - 3 * s) = -wS s / (6 * π * s) := by
    rw [kap_one_soft hs]
    unfold wS
    ring
  obtain ⟨ha0, ha1⟩ := soft_small hs0 hs1
  obtain ⟨h2, h3, h4, h5, -⟩ := kap_solved ha0 ha1
  rw [h2]
  rw [hw]
  unfold LK2 TK2 UK2 vS
  field_simp
  ring

/-- **`κ_2(1 - 3s) - Λ_2(s) → 0`** as `s → 0⁺`. -/
theorem kap2_soft : Tendsto (fun s => kap 2 (1 - 3 * s) - LK2 s) (𝓝[>] 0) (𝓝 0) :=
  tendsto_soft_of_eq (T := TK2) (U := UK2) (by unfold TK2; fun_prop) (by unfold UK2; fun_prop)
    (fun s hs0 hs1 => kap2_soft_eq hs0 hs1)

/-- `Λ_3(s)`. -/
noncomputable def LK3 (s : ℝ) : ℝ := (1) / (108*π^3*s^3)

noncomputable def TK3 (s : ℝ) : ℝ :=
  ((-1 : ℝ) / 20) * π
      + ((-1 : ℝ) / 10) * s ^ 2 * π ^ 3
      + ((-9 : ℝ) / 25) * s ^ 4 * π ^ 5
      + ((-27 : ℝ) / 100) * s ^ 6 * π ^ 7
      + ((-27 : ℝ) / 500) * s ^ 8 * π ^ 9

noncomputable def UK3 (s w : ℝ) : ℝ :=
  ((1 : ℝ) / 108) * s ^ 2 / π ^ 3
      + ((1 : ℝ) / 108) * s ^ 2 * w / π ^ 3
      + ((1 : ℝ) / 108) * s ^ 2 * w ^ 2 / π ^ 3
      + ((1 : ℝ) / 36) * s ^ 4 / π ^ 1
      + ((-1 : ℝ) / 36) * s ^ 4 * w / π ^ 1
      + ((1 : ℝ) / 20) * s ^ 6 * π
      + ((-1 : ℝ) / 60) * s ^ 6 * w * π
      + ((1 : ℝ) / 10) * s ^ 8 * π ^ 3
      + ((3 : ℝ) / 100) * s ^ 10 * π ^ 5

set_option maxHeartbeats 1600000 in
theorem kap3_soft_eq {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / (3 * π)) :
    kap 3 (1 - 3 * s) = LK3 s + s * TK3 s + vS s * UK3 s (wS s) := by
  have hs : s ≠ 0 := hs0.ne'
  have hp : π ≠ 0 := Real.pi_ne_zero
  have hw : kap 1 (1 - 3 * s) = -wS s / (6 * π * s) := by
    rw [kap_one_soft hs]
    unfold wS
    ring
  obtain ⟨ha0, ha1⟩ := soft_small hs0 hs1
  obtain ⟨h2, h3, h4, h5, -⟩ := kap_solved ha0 ha1
  rw [h3, h2]
  rw [hw]
  unfold LK3 TK3 UK3 vS
  field_simp
  ring

/-- **`κ_3(1 - 3s) - Λ_3(s) → 0`** as `s → 0⁺`. -/
theorem kap3_soft : Tendsto (fun s => kap 3 (1 - 3 * s) - LK3 s) (𝓝[>] 0) (𝓝 0) :=
  tendsto_soft_of_eq (T := TK3) (U := UK3) (by unfold TK3; fun_prop) (by unfold UK3; fun_prop)
    (fun s hs0 hs1 => kap3_soft_eq hs0 hs1)

/-- `Λ_4(s)`. -/
noncomputable def LK4 (s : ℝ) : ℝ := (1) / (120) + (1) / (216*π^4*s^4)

noncomputable def TK4 (s : ℝ) : ℝ :=
  ((1 : ℝ) / 10) * s * π ^ 2
      + ((33 : ℝ) / 200) * s ^ 3 * π ^ 4
      + ((27 : ℝ) / 50) * s ^ 5 * π ^ 6
      + ((351 : ℝ) / 500) * s ^ 7 * π ^ 8
      + ((81 : ℝ) / 250) * s ^ 9 * π ^ 10
      + ((243 : ℝ) / 5000) * s ^ 11 * π ^ 12

noncomputable def UK4 (s w : ℝ) : ℝ :=
  ((1 : ℝ) / 216) * s / π ^ 4
      + ((1 : ℝ) / 216) * s * w / π ^ 4
      + ((1 : ℝ) / 216) * s * w ^ 2 / π ^ 4
      + ((1 : ℝ) / 216) * s * w ^ 3 / π ^ 4
      + ((1 : ℝ) / 72) * s ^ 3 / π ^ 2
      + ((1 : ℝ) / 36) * s ^ 3 * w / π ^ 2
      + ((-1 : ℝ) / 72) * s ^ 3 * w ^ 2 / π ^ 2
      + ((-1 : ℝ) / 15) * s ^ 5
      + ((1 : ℝ) / 40) * s ^ 5 * w
      + ((-1 : ℝ) / 120) * s ^ 5 * w ^ 2
      + ((-3 : ℝ) / 40) * s ^ 7 * π ^ 2
      + ((1 : ℝ) / 20) * s ^ 7 * w * π ^ 2
      + ((-9 : ℝ) / 50) * s ^ 9 * π ^ 4
      + ((3 : ℝ) / 200) * s ^ 9 * w * π ^ 4
      + ((-27 : ℝ) / 200) * s ^ 11 * π ^ 6
      + ((-27 : ℝ) / 1000) * s ^ 13 * π ^ 8

set_option maxHeartbeats 1600000 in
theorem kap4_soft_eq {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / (3 * π)) :
    kap 4 (1 - 3 * s) = LK4 s + s * TK4 s + vS s * UK4 s (wS s) := by
  have hs : s ≠ 0 := hs0.ne'
  have hp : π ≠ 0 := Real.pi_ne_zero
  have hw : kap 1 (1 - 3 * s) = -wS s / (6 * π * s) := by
    rw [kap_one_soft hs]
    unfold wS
    ring
  obtain ⟨ha0, ha1⟩ := soft_small hs0 hs1
  obtain ⟨h2, h3, h4, h5, -⟩ := kap_solved ha0 ha1
  rw [h4, h3, h2]
  rw [hw]
  unfold LK4 TK4 UK4 vS
  field_simp
  ring

/-- **`κ_4(1 - 3s) - Λ_4(s) → 0`** as `s → 0⁺`. -/
theorem kap4_soft : Tendsto (fun s => kap 4 (1 - 3 * s) - LK4 s) (𝓝[>] 0) (𝓝 0) :=
  tendsto_soft_of_eq (T := TK4) (U := UK4) (by unfold TK4; fun_prop) (by unfold UK4; fun_prop)
    (fun s hs0 hs1 => kap4_soft_eq hs0 hs1)

/-- `Λ_5(s)`. -/
noncomputable def LK5 (s : ℝ) : ℝ := (-1) / (324*π^5*s^5)

noncomputable def TK5 (s : ℝ) : ℝ :=
  ((1 : ℝ) / 5) * s ^ 2 * π ^ 3
      + ((9 : ℝ) / 20) * s ^ 4 * π ^ 5
      + ((27 : ℝ) / 25) * s ^ 6 * π ^ 7
      + ((189 : ℝ) / 100) * s ^ 8 * π ^ 9
      + ((729 : ℝ) / 500) * s ^ 10 * π ^ 11
      + ((243 : ℝ) / 500) * s ^ 12 * π ^ 13
      + ((729 : ℝ) / 12500) * s ^ 14 * π ^ 15

noncomputable def UK5 (s w : ℝ) : ℝ :=
  ((-1 : ℝ) / 324) / π ^ 5
      + ((-1 : ℝ) / 324) * w / π ^ 5
      + ((-1 : ℝ) / 324) * w ^ 2 / π ^ 5
      + ((-1 : ℝ) / 324) * w ^ 3 / π ^ 5
      + ((-1 : ℝ) / 324) * w ^ 4 / π ^ 5
      + ((-1 : ℝ) / 108) * s ^ 2 / π ^ 3
      + ((-1 : ℝ) / 54) * s ^ 2 * w / π ^ 3
      + ((-1 : ℝ) / 36) * s ^ 2 * w ^ 2 / π ^ 3
      + ((1 : ℝ) / 108) * s ^ 2 * w ^ 3 / π ^ 3
      + ((-1 : ℝ) / 30) * s ^ 4 / π ^ 1
      + ((13 : ℝ) / 180) * s ^ 4 * w / π ^ 1
      + ((-1 : ℝ) / 60) * s ^ 4 * w ^ 2 / π ^ 1
      + ((1 : ℝ) / 180) * s ^ 4 * w ^ 3 / π ^ 1
      + ((-7 : ℝ) / 60) * s ^ 6 * π
      + ((1 : ℝ) / 15) * s ^ 6 * w * π
      + ((-1 : ℝ) / 30) * s ^ 6 * w ^ 2 * π
      + ((-21 : ℝ) / 100) * s ^ 8 * π ^ 3
      + ((3 : ℝ) / 25) * s ^ 8 * w * π ^ 3
      + ((-1 : ℝ) / 100) * s ^ 8 * w ^ 2 * π ^ 3
      + ((-39 : ℝ) / 100) * s ^ 10 * π ^ 5
      + ((9 : ℝ) / 100) * s ^ 10 * w * π ^ 5
      + ((-117 : ℝ) / 250) * s ^ 12 * π ^ 7
      + ((9 : ℝ) / 500) * s ^ 12 * w * π ^ 7
      + ((-27 : ℝ) / 125) * s ^ 14 * π ^ 9
      + ((-81 : ℝ) / 2500) * s ^ 16 * π ^ 11

set_option maxHeartbeats 1600000 in
theorem kap5_soft_eq {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / (3 * π)) :
    kap 5 (1 - 3 * s) = LK5 s + s * TK5 s + vS s * UK5 s (wS s) := by
  have hs : s ≠ 0 := hs0.ne'
  have hp : π ≠ 0 := Real.pi_ne_zero
  have hw : kap 1 (1 - 3 * s) = -wS s / (6 * π * s) := by
    rw [kap_one_soft hs]
    unfold wS
    ring
  obtain ⟨ha0, ha1⟩ := soft_small hs0 hs1
  obtain ⟨h2, h3, h4, h5, -⟩ := kap_solved ha0 ha1
  rw [h5, h4, h3, h2]
  rw [hw]
  unfold LK5 TK5 UK5 vS
  field_simp
  ring

/-- **`κ_5(1 - 3s) - Λ_5(s) → 0`** as `s → 0⁺`. -/
theorem kap5_soft : Tendsto (fun s => kap 5 (1 - 3 * s) - LK5 s) (𝓝[>] 0) (𝓝 0) :=
  tendsto_soft_of_eq (T := TK5) (U := UK5) (by unfold TK5; fun_prop) (by unfold UK5; fun_prop)
    (fun s hs0 hs1 => kap5_soft_eq hs0 hs1)

end Tower.C6
