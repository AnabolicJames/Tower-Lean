import Mathlib
import Tower.C6.AnchorFlatInt

/-!
# The anchor, Ψ-side constant step 4: `c₀(Ψ_H)` in closed form

Written by `tools/gen_anchorc0.py`.  With `apqs_zero_eq`, `aflat_value`, the `M` polynomials at `1/3, 2/3, 0` and the relations of the
letters (`kap_solved` at `1/3`, `2/3`, `κ₁(2/3) = -κ₁(1/3)`, `κ₁(1/3)² = 1/12`, `κ⁰₂`, `κ⁰₄`) the constant of `psiS_anchor_lim` is
**`psiS_anchor_c0`**: `8π²·c₀`, `c₀ = (2816/21) ζ(3)/π³ - 48 ζ(5)/π⁵ - (37072/45) ζ(7)/π⁷` (the odd letters at the thirds cancel), and
**`psiH_anchor_lim`**: `Ψ_H(1/3 - s) - ASing(s)/(8π²) → c₀` as `s → 0⁺`.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

set_option maxHeartbeats 16000000 in
/-- **The Ψ-side constant of the anchor.** -/
theorem psiS_anchor_c0 :
    4 * APqS 0 + ARegS 0 + ACS 0 + Ag0
      = 8 * π ^ 2 * (2816 / 21 * zr 3 / π ^ 3 - 48 * zr 5 / π ^ 5 - 37072 / 45 * zr 7 / π ^ 7) := by
  obtain ⟨k2t, k3t, k4t, k5t, -⟩ := kap_solved (a := (1 / 3)) (by norm_num) (by norm_num)
  obtain ⟨k2w, k3w, k4w, k5w, -⟩ := kap_solved (a := (2 / 3)) (by norm_num) (by norm_num)
  have k23 := kap_one_twothirds
  have k3sq := kap1_third_sq
  have k02 := kap0_two
  have k04 := kap0_four
  rw [apqs_zero_eq, aflat_value, zr_two, zr_four, zr_six]
  rw [MK_poly_1_4 (x := 1 / 3) (by norm_num) (by norm_num)]
  rw [MK_poly_1_4 (x := 2 / 3) (by norm_num) (by norm_num)]
  rw [MK_poly_1_6 (x := 1 / 3) (by norm_num) (by norm_num)]
  rw [MK_poly_2_4 (x := 0) (by norm_num) (by norm_num)]
  rw [MK_poly_2_4 (x := 1 / 3) (by norm_num) (by norm_num)]
  rw [MK_poly_2_4 (x := 2 / 3) (by norm_num) (by norm_num)]
  rw [MK_poly_2_6 (x := 0) (by norm_num) (by norm_num)]
  rw [MK_poly_2_6 (x := 1 / 3) (by norm_num) (by norm_num)]
  rw [MK_poly_2_6 (x := 2 / 3) (by norm_num) (by norm_num)]
  rw [MK_poly_3_4 (x := 1 / 3) (by norm_num) (by norm_num)]
  rw [MK_poly_3_4 (x := 2 / 3) (by norm_num) (by norm_num)]
  rw [MK_poly_3_6 (x := 1 / 3) (by norm_num) (by norm_num)]
  rw [MK_poly_3_6 (x := 2 / 3) (by norm_num) (by norm_num)]
  rw [MK_poly_4_6 (x := 0) (by norm_num) (by norm_num)]
  rw [MK_poly_4_6 (x := 1 / 3) (by norm_num) (by norm_num)]
  rw [MK_poly_4_6 (x := 2 / 3) (by norm_num) (by norm_num)]
  rw [MK_poly_5_6 (x := 2 / 3) (by norm_num) (by norm_num)]
  unfold ARegS ACS Ag0
  simp only [show (1 : ℝ) * (1 / 3 - 0) = 1 / 3 by norm_num, show (2 : ℝ) * (1 / 3 - 0) = 2 / 3 by norm_num]
  have hπ : π ≠ 0 := Real.pi_ne_zero
  linear_combination (norm := skip) (((-86528 : ℝ) / 15) * (zr 5) / π ^ 1 + ((230912 : ℝ) / 5) * (zr 7) / π ^ 3) * k02
    + (((6777856 : ℝ) / 945) * (zr 7) / π ^ 1) * k04
  first
    | (field_simp; ring1)
    | (field_simp; done)
    | ring1

/-- **`Ψ_H(1/3 - s) - ASing(s)/(8π²) → c₀`** as `s → 0⁺`. -/
theorem psiH_anchor_lim :
    Tendsto (fun s => PsiH (1 / 3 - s) - ASing s / (8 * π ^ 2)) (𝓝[>] 0)
      (𝓝 (2816 / 21 * zr 3 / π ^ 3 - 48 * zr 5 / π ^ 5 - 37072 / 45 * zr 7 / π ^ 7)) := by
  have h := psiS_anchor_lim.div_const (8 * π ^ 2)
  rw [psiS_anchor_c0] at h
  have hπ : (8 * π ^ 2 : ℝ) ≠ 0 := by positivity
  rw [mul_div_cancel_left₀ _ hπ] at h
  refine Tendsto.congr (fun s => ?_) h
  unfold PsiH
  ring

end Tower.C6
