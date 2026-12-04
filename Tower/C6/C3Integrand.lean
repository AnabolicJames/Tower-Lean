import Mathlib
import Tower.C6.C3Axis
import Tower.C6.WordClosed

/-!
# The Gram rung, C3 step 5b: the integrand of `Ψ^S(1/6)`

Written by `tools/gen_c3integrand.py`.  `PsiSint Z` is the integrand of `Ψ^S(1/6)` (the `PiF`, `PiF0` of the definition of `PsiS`
at the points `1/6, 1/3, 1/2`).  **`psiS_integrand`**: for `Z > 0`, `PsiSint Z = Z⁴ J4 Z + Z⁶ J6 Z`, where `J4` is a combination of
`Σ σ₃(n) e^{-2πndZ}` and `Σ n σ₁(n) e^{-2πndZ}` and `J6` of `Ψ^W (T_A + T_B)`, `Σ σ₅(n) e^{-2πndZ}` and `Σ n σ₃(n) e^{-2πndZ}` (`d ∣ 6`).

The odd letters leave through `W4x_eq`, `W6x_eq` (and vanish at `1/2`); the even letters are Eisenstein series (`LT2sixth_eq`, …);
their products are `Q4_axis`, `Q6_axis`; the derivative letters `qc_{a,1}(x)` and `H̃₆(1/3)` reduce to `x = 0` by the distribution
relation, and `qc_{k+1,1}(0, Z) = Σ n σ_k(n) e^{-2πnZ}` (**`qc_one_zero`**, by uniqueness of derivatives).  The constants `Σ d κκ`
cancel: `κ_K` is a polynomial in `κ₁` (`kap_solved`), `κ₁(1/2) = 0`, `κ₁(1/6) = 3 κ₁(1/3)`, `κ₁(1/3)² = 1/12`.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

/-! ## `qc_{k+1,1}` at `x = 0` -/

theorem qc_swap_zero (a b : ℕ) (Z : ℝ) : qc a b 0 Z = qc b a 0 Z := by
  unfold qc
  rw [← (Equiv.prodComm ℕ ℕ).tsum_eq]
  refine tsum_congr (fun p => ?_)
  have he : ew Z ((Equiv.prodComm ℕ ℕ) p) = ew Z p := by
    unfold ew
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    congr 1
    ring
  rw [he]
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, mul_zero, Real.cos_zero]
  ring

theorem dC_zero_eq (k : ℕ) (y : ℝ) : dC (k + 1) 0 y = 2 * π * qc 1 (k + 1) 0 y := by
  unfold dC qc
  rw [← tsum_mul_left]
  refine tsum_congr (fun p => ?_)
  simp only [mul_zero, Real.cos_zero, pow_one]
  ring

theorem lc_zero_eq (k : ℕ) {y : ℝ} (hy : 0 < y) : lc (k + 1) 0 y = RV6.qa (RV6.sig k) y := by
  rw [← tsum_sig_eq_lc k hy, RV6.qa_eq_shift (RV6.sig_zero k) (RV6.summable_qa (RV6.sig_abs_le k) hy)]

/-- **`qc_{k+1,1}(0, y) = Σ n σ_k(n) e^{-2πny}`.** -/
theorem qc_one_zero (k : ℕ) {y : ℝ} (hy : 0 < y) :
    qc (k + 1) 1 0 y = RV6.qa (fun n => (n : ℝ) * RV6.sig k n) y := by
  have h1 : HasDerivAt (fun y => lc (k + 1) 0 y) (-dC (k + 1) 0 y) y := hasDerivAt_lc_y k 0 hy
  have h2 : HasDerivAt (RV6.qa (RV6.sig k)) (-(2 * π) * RV6.qa (fun n => (n : ℝ) * RV6.sig k n) y) y :=
    RV6.hasDerivAt_qa (RV6.sig_abs_le k) hy
  have heq : (fun y => lc (k + 1) 0 y) =ᶠ[𝓝 y] RV6.qa (RV6.sig k) :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds hy) (fun z hz => lc_zero_eq k hz)
  have h3 := (h1.congr_of_eventuallyEq heq.symm).unique h2
  rw [dC_zero_eq, qc_swap_zero] at h3
  have hpi : (0 : ℝ) < 2 * π := by positivity
  exact mul_left_cancel₀ hpi.ne' (by linarith [h3])

/-! ## `κ₁` -/

theorem kap1_half : kap 1 (1 / 2) = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp kap1_half_sq

theorem kap1_sixth_three : kap 1 (1 / 6) = 3 * kap 1 (1 / 3) := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  have hv6 : kap 1 (1 / 6) = Real.sqrt 3 / 2 := by
    rw [kap_one, show π * (1 / 6) = π / 6 by ring, Real.cot_eq_cos_div_sin, Real.cos_pi_div_six, Real.sin_pi_div_six]
    ring
  have hv3 : kap 1 (1 / 3) * (2 * Real.sqrt 3) = 1 := by
    rw [kap_one, show π * (1 / 3) = π / 3 by ring, Real.cot_eq_cos_div_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]
    first | (field_simp; done) | (field_simp; ring)
  rw [hv6]
  linear_combination (-(Real.sqrt 3 / 2)) * hv3 + kap 1 (1 / 3) * h3

/-! ## The letters on the axis -/

theorem Ht6_third_eq (Z : ℝ) : Ht 6 (1 / 3) Z = 2 * qc 5 0 (1 / 3) Z + kap 6 (1 / 3) := by
  have hq : Hq 6 (1 / 3) Z = qc 5 0 (1 / 3) Z := Hq_of_even ⟨3, rfl⟩ _ _
  unfold Ht
  rw [hq]

theorem LT2zero_eq {Z : ℝ} (hZ : 0 < Z) : 24 * Ht0 2 Z = LT2zeroR Z := by
  have hq : Hq 2 0 Z = qc 1 0 0 Z := Hq_of_even ⟨1, rfl⟩ _ _
  have e1 := qc_zero_sig 1 hZ
  unfold Ht0 LT2zeroR
  rw [hq, e1, kap0_two]
  ring

theorem LT2half_eq {Z : ℝ} (hZ : 0 < Z) : 24 * Ht 2 (1 / 2) Z = LT2halfR Z := by
  have hq : Hq 2 (1 / 2) Z = qc 1 0 (1 / 2) Z := Hq_of_even ⟨1, rfl⟩ _ _
  have hd := qc_half 1 0 hZ
  have e1 := qc_zero_sig 1 hZ
  have e2 := qc_zero_sig 1 (by linarith : (0 : ℝ) < 2 * Z)
  unfold Ht LT2halfR
  rw [hq, hd, e2, e1, kap2_half]
  ring

theorem LT2third_eq {Z : ℝ} (hZ : 0 < Z) : 24 * Ht 2 (1 / 3) Z = LT2thirdR Z := by
  have hq : Hq 2 (1 / 3) Z = qc 1 0 (1 / 3) Z := Hq_of_even ⟨1, rfl⟩ _ _
  have hd := qc_third 1 0 hZ
  have e1 := qc_zero_sig 1 hZ
  have e3 := qc_zero_sig 1 (by linarith : (0 : ℝ) < 3 * Z)
  unfold Ht LT2thirdR
  rw [hq, hd, e3, e1, kap2_third]
  ring

theorem LT2sixth_eq {Z : ℝ} (hZ : 0 < Z) : 24 * Ht 2 (1 / 6) Z = LT2sixthR Z := by
  have hq : Hq 2 (1 / 6) Z = qc 1 0 (1 / 6) Z := Hq_of_even ⟨1, rfl⟩ _ _
  have hd := qc_sixth 1 0 hZ
  have e1 := qc_zero_sig 1 hZ
  have e2 := qc_zero_sig 1 (by linarith : (0 : ℝ) < 2 * Z)
  have e3 := qc_zero_sig 1 (by linarith : (0 : ℝ) < 3 * Z)
  have e6 := qc_zero_sig 1 (by linarith : (0 : ℝ) < 6 * Z)
  unfold Ht LT2sixthR
  rw [hq, hd, e6, e3, e2, e1, kap2_sixth]
  ring

theorem LF4zero_eq {Z : ℝ} (hZ : 0 < Z) : 240 * Ht0 4 Z = LF4zeroR Z := by
  have hq : Hq 4 0 Z = qc 3 0 0 Z := Hq_of_even ⟨2, rfl⟩ _ _
  have e1 := qc_zero_sig 3 hZ
  unfold Ht0 LF4zeroR
  rw [hq, e1, kap0_four]
  ring

theorem LF4half_eq {Z : ℝ} (hZ : 0 < Z) : 240 * Ht 4 (1 / 2) Z = LF4halfR Z := by
  have hq : Hq 4 (1 / 2) Z = qc 3 0 (1 / 2) Z := Hq_of_even ⟨2, rfl⟩ _ _
  have hd := qc_half 3 0 hZ
  have e1 := qc_zero_sig 3 hZ
  have e2 := qc_zero_sig 3 (by linarith : (0 : ℝ) < 2 * Z)
  unfold Ht LF4halfR
  rw [hq, hd, e2, e1, kap4_half]
  ring

theorem LF4third_eq {Z : ℝ} (hZ : 0 < Z) : 240 * Ht 4 (1 / 3) Z = LF4thirdR Z := by
  have hq : Hq 4 (1 / 3) Z = qc 3 0 (1 / 3) Z := Hq_of_even ⟨2, rfl⟩ _ _
  have hd := qc_third 3 0 hZ
  have e1 := qc_zero_sig 3 hZ
  have e3 := qc_zero_sig 3 (by linarith : (0 : ℝ) < 3 * Z)
  unfold Ht LF4thirdR
  rw [hq, hd, e3, e1, kap4_third]
  ring

theorem LF4sixth_eq {Z : ℝ} (hZ : 0 < Z) : 240 * Ht 4 (1 / 6) Z = LF4sixthR Z := by
  have hq : Hq 4 (1 / 6) Z = qc 3 0 (1 / 6) Z := Hq_of_even ⟨2, rfl⟩ _ _
  have hd := qc_sixth 3 0 hZ
  have e1 := qc_zero_sig 3 hZ
  have e2 := qc_zero_sig 3 (by linarith : (0 : ℝ) < 2 * Z)
  have e3 := qc_zero_sig 3 (by linarith : (0 : ℝ) < 3 * Z)
  have e6 := qc_zero_sig 3 (by linarith : (0 : ℝ) < 6 * Z)
  unfold Ht LF4sixthR
  rw [hq, hd, e6, e3, e2, e1, kap4_sixth]
  ring

/-! ## The integrand -/

/-- The integrand of `Ψ^S(1/6)`: `Ψ^S(1/6) = Σ_q d_q ∫ PiF/PiF0 = ∫ PsiSint`. -/
noncomputable def PsiSint (Z : ℝ) : ℝ :=
  (110592 : ℝ) * PiF 1 3 (1 / 6) (1 / 6) 4 Z
    + (-331776 : ℝ) * PiF 1 3 (1 / 6) (1 / 3) 4 Z
    + (221184 : ℝ) * PiF 1 3 (1 / 6) (1 / 2) 4 Z
    + (-110592 : ℝ) * PiF 1 3 (1 / 3) (1 / 6) 4 Z
    + (221184 : ℝ) * PiF 1 3 (1 / 3) (1 / 2) 4 Z
    + (36864 : ℝ) * PiF 1 3 (1 / 2) (1 / 6) 4 Z
    + (331776 : ℝ) * PiF 1 3 (1 / 2) (1 / 3) 4 Z
    + (-294912 : ℝ) * PiF0 2 2 (1 / 6) 4 Z
    + (18432 : ℝ) * PiF0 2 2 (1 / 3) 4 Z
    + (184320 : ℝ) * PiF 2 2 (1 / 6) (1 / 6) 4 Z
    + (-147456 : ℝ) * PiF 2 2 (1 / 6) (1 / 3) 4 Z
    + (73728 : ℝ) * PiF 2 2 (1 / 6) (1 / 2) 4 Z
    + (-9216 : ℝ) * PiF 2 2 (1 / 3) (1 / 3) 4 Z
    + (-516096 : ℝ) * PiF 2 2 (1 / 3) (1 / 2) 4 Z
    + (221184 : ℝ) * PiF 1 5 (1 / 6) (1 / 3) 6 Z
    + (-147456 : ℝ) * PiF 1 5 (1 / 6) (1 / 2) 6 Z
    + (-147456 : ℝ) * PiF 1 5 (1 / 3) (1 / 2) 6 Z
    + (-221184 : ℝ) * PiF 1 5 (1 / 2) (1 / 3) 6 Z
    + (12288 : ℝ) * PiF0 2 4 (1 / 6) 6 Z
    + (24576 : ℝ) * PiF0 2 4 (1 / 3) 6 Z
    + (10240 : ℝ) * PiF0 2 4 (1 / 2) 6 Z
    + (294912 : ℝ) * PiF0 4 2 (1 / 6) 6 Z
    + (110592 : ℝ) * PiF 2 4 (1 / 6) (1 / 3) 6 Z
    + (36864 : ℝ) * PiF 2 4 (1 / 6) (1 / 2) 6 Z
    + (184320 : ℝ) * PiF0 4 2 (1 / 3) 6 Z
    + (700416 : ℝ) * PiF 2 4 (1 / 3) (1 / 2) 6 Z
    + (-4096 : ℝ) * PiF0 4 2 (1 / 2) 6 Z
    + (-12288 : ℝ) * PiF 2 4 (1 / 2) (1 / 6) 6 Z
    + (749568 : ℝ) * PiF 2 4 (1 / 2) (1 / 3) 6 Z
    + ((-14336 : ℝ) / 5) * PiF 2 4 (1 / 2) (1 / 2) 6 Z
    + (-55296 : ℝ) * PiF 3 3 (1 / 6) (1 / 6) 6 Z
    + (110592 : ℝ) * PiF 3 3 (1 / 6) (1 / 3) 6 Z
    + (-73728 : ℝ) * PiF 3 3 (1 / 6) (1 / 2) 6 Z
    + (-27648 : ℝ) * PiF 3 3 (1 / 3) (1 / 3) 6 Z
    + (-1069056 : ℝ) * PiF 3 3 (1 / 3) (1 / 2) 6 Z
    + ((-17408 : ℝ) / 5) * PiF 3 3 (1 / 2) (1 / 2) 6 Z

/-- The weight-4 part of the integrand, divided by `Z^4`. -/
noncomputable def J4 (Z : ℝ) : ℝ :=
  (7680 : ℝ) * (RV6.qa (RV6.sig 3) Z) + (-98304 : ℝ) * (RV6.qa (RV6.sig 3) (2 * Z)) + (-622080 : ℝ) * (RV6.qa (RV6.sig 3) (3 * Z)) + (7962624 : ℝ) * (RV6.qa (RV6.sig 3) (6 * Z)) + (-497664 : ℝ) * (RV6.qa (fun n => (n : ℝ) * RV6.sig 1 n) Z) + (3538944 : ℝ) * (RV6.qa (fun n => (n : ℝ) * RV6.sig 1 n) (2 * Z)) + (8957952 : ℝ) * (RV6.qa (fun n => (n : ℝ) * RV6.sig 1 n) (3 * Z))

/-- The weight-6 part of the integrand, divided by `Z^6`. -/
noncomputable def J6 (Z : ℝ) : ℝ :=
  ((221184 : ℝ) / 7) * (RV6.evA Tower.RV6.PsiS Z * (RV6.evA TAs Z + RV6.evA TBs Z)) + ((-512 : ℝ) / 21) * (RV6.qa (RV6.sig 5) Z) + ((-2031616 : ℝ) / 21) * (RV6.qa (RV6.sig 5) (2 * Z)) + ((-1119744 : ℝ) / 35) * (RV6.qa (RV6.sig 5) (3 * Z)) + ((2579890176 : ℝ) / 35) * (RV6.qa (RV6.sig 5) (6 * Z)) + ((1779712 : ℝ) / 5) * (RV6.qa (fun n => (n : ℝ) * RV6.sig 3 n) Z) + ((-59572224 : ℝ) / 5) * (RV6.qa (fun n => (n : ℝ) * RV6.sig 3 n) (2 * Z)) + (-53747712 : ℝ) * (RV6.qa (fun n => (n : ℝ) * RV6.sig 3 n) (3 * Z))

set_option maxHeartbeats 8000000 in
/-- **The integrand of `Ψ^S(1/6)`**: `PsiSint Z = Z⁴ J4 Z + Z⁶ J6 Z`. -/
theorem psiS_integrand {Z : ℝ} (hZ : 0 < Z) : PsiSint Z = Z ^ 4 * J4 Z + Z ^ 6 * J6 Z := by
  obtain ⟨k2s, k3s, k4s, k5s, k6s⟩ := kap_solved (a := (1 / 6)) (by norm_num) (by norm_num)
  obtain ⟨k2t, k3t, k4t, k5t, k6t⟩ := kap_solved (a := (1 / 3)) (by norm_num) (by norm_num)
  obtain ⟨k2h, k3h, k4h, k5h, k6h⟩ := kap_solved (a := (1 / 2)) (by norm_num) (by norm_num)
  have hW4 := W4x_eq hZ
  unfold W4x R4x at hW4
  have hW6 := W6x_eq hZ
  unfold W6x R6x at hW6
  have hh1 := Ht_1_half hZ
  have hh3 := Ht_3_half hZ
  have hh5 := Ht_5_half hZ
  have hH6 : Ht 6 (1 / 3) Z = 2 * qc 5 0 (1 / 3) Z + kap 6 (1 / 3) := Ht6_third_eq Z
  have hL2sixth := LT2sixth_eq hZ
  have hL2third := LT2third_eq hZ
  have hL2half := LT2half_eq hZ
  have hL2zero := LT2zero_eq hZ
  have hL4sixth := LF4sixth_eq hZ
  have hL4third := LF4third_eq hZ
  have hL4half := LF4half_eq hZ
  have hL4zero := LF4zero_eq hZ
  have hQ4 := Q4_axis hZ
  unfold Q4R at hQ4
  have hQ6 := Q6_axis hZ
  unfold Q6R at hQ6
  have hq21h := qc_half 2 1 hZ
  have hq21s := qc_sixth 2 1 hZ
  have hq41h := qc_half 4 1 hZ
  have hq41t := qc_third 4 1 hZ
  have hq50t := qc_third 5 0 hZ
  have c21_1 : qc 2 1 0 Z = RV6.qa (fun n => (n : ℝ) * RV6.sig 1 n) Z := qc_one_zero 1 hZ
  have c41_1 : qc 4 1 0 Z = RV6.qa (fun n => (n : ℝ) * RV6.sig 3 n) Z := qc_one_zero 3 hZ
  have c50_1 := qc_zero_sig 5 hZ
  have c21_2 : qc 2 1 0 (2 * Z) = RV6.qa (fun n => (n : ℝ) * RV6.sig 1 n) (2 * Z) := qc_one_zero 1 (by linarith : (0 : ℝ) < 2 * Z)
  have c41_2 : qc 4 1 0 (2 * Z) = RV6.qa (fun n => (n : ℝ) * RV6.sig 3 n) (2 * Z) := qc_one_zero 3 (by linarith : (0 : ℝ) < 2 * Z)
  have c50_2 := qc_zero_sig 5 (by linarith : (0 : ℝ) < 2 * Z)
  have c21_3 : qc 2 1 0 (3 * Z) = RV6.qa (fun n => (n : ℝ) * RV6.sig 1 n) (3 * Z) := qc_one_zero 1 (by linarith : (0 : ℝ) < 3 * Z)
  have c41_3 : qc 4 1 0 (3 * Z) = RV6.qa (fun n => (n : ℝ) * RV6.sig 3 n) (3 * Z) := qc_one_zero 3 (by linarith : (0 : ℝ) < 3 * Z)
  have c50_3 := qc_zero_sig 5 (by linarith : (0 : ℝ) < 3 * Z)
  have c21_6 : qc 2 1 0 (6 * Z) = RV6.qa (fun n => (n : ℝ) * RV6.sig 1 n) (6 * Z) := qc_one_zero 1 (by linarith : (0 : ℝ) < 6 * Z)
  have c41_6 : qc 4 1 0 (6 * Z) = RV6.qa (fun n => (n : ℝ) * RV6.sig 3 n) (6 * Z) := qc_one_zero 3 (by linarith : (0 : ℝ) < 6 * Z)
  have c50_6 := qc_zero_sig 5 (by linarith : (0 : ℝ) < 6 * Z)
  have kh := kap1_half
  have k63 := kap1_sixth_three
  have k3sq := kap1_third_sq
  have k02 := kap0_two
  have k04 := kap0_four
  unfold PsiSint PiF PiF0 J4 J6
  linear_combination ((1 : ℝ) * Z ^ 4) * hW4
    + ((1 : ℝ) * Z ^ 6) * hW6
    + ((-221184 : ℝ) * Z ^ 6 * (Ht 5 (1 / 3) Z) + (36864 : ℝ) * Z ^ 4 * (Ht 3 (1 / 6) Z) + (331776 : ℝ) * Z ^ 4 * (Ht 3 (1 / 3) Z)) * hh1
    + ((-73728 : ℝ) * Z ^ 6 * (Ht 3 (1 / 6) Z) + (-1069056 : ℝ) * Z ^ 6 * (Ht 3 (1 / 3) Z) + ((-17408 : ℝ) / 5) * Z ^ 6 * (Ht 3 (1 / 2) Z) + (221184 : ℝ) * Z ^ 4 * (Ht 1 (1 / 3) Z) + (221184 : ℝ) * Z ^ 4 * (Ht 1 (1 / 6) Z)) * hh3
    + ((-147456 : ℝ) * Z ^ 6 * (Ht 1 (1 / 3) Z) + (-147456 : ℝ) * Z ^ 6 * (Ht 1 (1 / 6) Z)) * hh5
    + ((9216 : ℝ) * Z ^ 6) * hH6
    + ((3072 : ℝ) * Z ^ 6 * (Ht 4 (1 / 6) Z) + (-4608 : ℝ) * Z ^ 6 * (Ht 4 (1 / 3) Z) + (7680 : ℝ) * Z ^ 6 * (Ht 4 (1 / 2) Z) + (12288 : ℝ) * Z ^ 6 * (Ht0 4 Z) + (-12288 : ℝ) * Z ^ 4 * (Ht0 2 Z) + (7680 : ℝ) * Z ^ 4 * (Ht 2 (1 / 6) Z) + (-15360 : ℝ) * Z ^ 4 * (Ht 2 (1 / 3) Z) + (3072 : ℝ) * Z ^ 4 * (Ht 2 (1 / 2) Z) + (320 : ℝ) * Z ^ 4 * (LT2sixthR Z)) * hL2sixth
    + ((-9216 : ℝ) * Z ^ 6 * (Ht 4 (1 / 6) Z) + (-4608 : ℝ) * Z ^ 6 * (Ht 4 (1 / 3) Z) + (-7680 : ℝ) * Z ^ 6 * (Ht 4 (1 / 2) Z) + (7680 : ℝ) * Z ^ 6 * (Ht0 4 Z) + (768 : ℝ) * Z ^ 4 * (Ht0 2 Z) + (-384 : ℝ) * Z ^ 4 * (Ht 2 (1 / 3) Z) + (-12288 : ℝ) * Z ^ 4 * (Ht 2 (1 / 2) Z) + (-640 : ℝ) * Z ^ 4 * (LT2sixthR Z) + (-16 : ℝ) * Z ^ 4 * (LT2thirdR Z)) * hL2third
    + ((5632 : ℝ) * Z ^ 6 * (Ht 4 (1 / 6) Z) + (-5632 : ℝ) * Z ^ 6 * (Ht 4 (1 / 3) Z) + ((-1792 : ℝ) / 15) * Z ^ 6 * (Ht 4 (1 / 2) Z) + ((-512 : ℝ) / 3) * Z ^ 6 * (Ht0 4 Z) + (128 : ℝ) * Z ^ 4 * (LT2sixthR Z) + (-512 : ℝ) * Z ^ 4 * (LT2thirdR Z)) * hL2half
    + ((512 : ℝ) * Z ^ 6 * (Ht 4 (1 / 6) Z) + (1024 : ℝ) * Z ^ 6 * (Ht 4 (1 / 3) Z) + ((1280 : ℝ) / 3) * Z ^ 6 * (Ht 4 (1 / 2) Z) + (-512 : ℝ) * Z ^ 4 * (LT2sixthR Z) + (32 : ℝ) * Z ^ 4 * (LT2thirdR Z)) * hL2zero
    + (((64 : ℝ) / 5) * Z ^ 6 * (LT2sixthR Z) + ((-192 : ℝ) / 5) * Z ^ 6 * (LT2thirdR Z) + ((352 : ℝ) / 15) * Z ^ 6 * (LT2halfR Z) + ((32 : ℝ) / 15) * Z ^ 6 * (LT2zeroR Z)) * hL4sixth
    + (((-96 : ℝ) / 5) * Z ^ 6 * (LT2sixthR Z) + ((-96 : ℝ) / 5) * Z ^ 6 * (LT2thirdR Z) + ((-352 : ℝ) / 15) * Z ^ 6 * (LT2halfR Z) + ((64 : ℝ) / 15) * Z ^ 6 * (LT2zeroR Z)) * hL4third
    + ((32 : ℝ) * Z ^ 6 * (LT2sixthR Z) + (-32 : ℝ) * Z ^ 6 * (LT2thirdR Z) + ((-112 : ℝ) / 225) * Z ^ 6 * (LT2halfR Z) + ((16 : ℝ) / 9) * Z ^ 6 * (LT2zeroR Z)) * hL4half
    + (((256 : ℝ) / 5) * Z ^ 6 * (LT2sixthR Z) + (32 : ℝ) * Z ^ 6 * (LT2thirdR Z) + ((-32 : ℝ) / 45) * Z ^ 6 * (LT2halfR Z)) * hL4zero
    + (((1 : ℝ) / 2880) * Z ^ 4) * hQ4
    + (((1 : ℝ) / 4233600) * Z ^ 6) * hQ6
    + ((221184 : ℝ) * Z ^ 4) * hq21h
    + ((-221184 : ℝ) * Z ^ 4) * hq21s
    + ((-368640 : ℝ) * Z ^ 6) * hq41h
    + ((-608256 : ℝ) * Z ^ 6) * hq41t
    + ((18432 : ℝ) * Z ^ 6) * hq50t
    + ((-331776 : ℝ) * Z ^ 4) * c21_1
    + ((672768 : ℝ) * Z ^ 6) * c41_1
    + ((-9216 : ℝ) * Z ^ 6) * c50_1
    + ((2654208 : ℝ) * Z ^ 4) * c21_2
    + ((-11796480 : ℝ) * Z ^ 6) * c41_2
    + ((2985984 : ℝ) * Z ^ 4) * c21_3
    + ((-73903104 : ℝ) * Z ^ 6) * c41_3
    + ((6718464 : ℝ) * Z ^ 6) * c50_3
    + ((-23887872 : ℝ) * Z ^ 4) * c21_6
    + ((-12288 : ℝ) * Z ^ 6 * (kap0 2) + (12288 : ℝ) * Z ^ 6 * (kap 2 (1 / 2))) * k4s
    + ((73728 : ℝ) * Z ^ 6 * (kap 3 (1 / 2)) + (24576 : ℝ) * Z ^ 6 * (kap0 2) * (kap 1 (1 / 6)) + (110592 : ℝ) * Z ^ 6 * (kap 2 (1 / 6)) * (kap 1 (1 / 6)) + (-24576 : ℝ) * Z ^ 6 * (kap 2 (1 / 2)) * (kap 1 (1 / 6)) + (55296 : ℝ) * Z ^ 6 * (kap 3 (1 / 6)) + (-110592 : ℝ) * Z ^ 6 * (kap 3 (1 / 3)) + (110592 : ℝ) * Z ^ 4 * (kap 1 (1 / 3)) + (-36864 : ℝ) * Z ^ 4 * (kap 1 (1 / 2)) + (-110592 : ℝ) * Z ^ 4 * (kap 1 (1 / 6))) * k3s
    + ((147456 : ℝ) * Z ^ 6 * (kap 3 (1 / 2)) * (kap 1 (1 / 6)) + (-24576 : ℝ) * Z ^ 6 * (kap0 2) * (kap 2 (1 / 6)) + (73728 : ℝ) * Z ^ 6 * (kap0 2) * (kap 1 (1 / 6)) * (kap 1 (1 / 6)) + (6144 : ℝ) * Z ^ 6 * (kap0 2) + (24576 : ℝ) * Z ^ 6 * (kap 2 (1 / 6)) * (kap 2 (1 / 2)) + (221184 : ℝ) * Z ^ 6 * (kap 2 (1 / 6)) * (kap 1 (1 / 6)) * (kap 1 (1 / 6)) + (-73728 : ℝ) * Z ^ 6 * (kap 2 (1 / 2)) * (kap 1 (1 / 6)) * (kap 1 (1 / 6)) + (-6144 : ℝ) * Z ^ 6 * (kap 2 (1 / 2)) + (-110592 : ℝ) * Z ^ 6 * (kap 4 (1 / 3)) + (-36864 : ℝ) * Z ^ 6 * (kap 4 (1 / 2)) + (-294912 : ℝ) * Z ^ 6 * (kap0 4) + (-221184 : ℝ) * Z ^ 6 * (kap 1 (1 / 6)) * (kap 1 (1 / 6)) * (kap 1 (1 / 6)) * (kap 1 (1 / 6)) + (-55296 : ℝ) * Z ^ 6 * (kap 1 (1 / 6)) * (kap 1 (1 / 6)) + (-221184 : ℝ) * Z ^ 6 * (kap 1 (1 / 6)) * (kap 3 (1 / 3)) + (221184 : ℝ) * Z ^ 4 * (kap 1 (1 / 3)) * (kap 1 (1 / 6)) + (-73728 : ℝ) * Z ^ 4 * (kap 1 (1 / 2)) * (kap 1 (1 / 6)) + (294912 : ℝ) * Z ^ 4 * (kap0 2) + (-184320 : ℝ) * Z ^ 4 * (kap 2 (1 / 6)) + (147456 : ℝ) * Z ^ 4 * (kap 2 (1 / 3)) + (-73728 : ℝ) * Z ^ 4 * (kap 2 (1 / 2)) + (-36864 : ℝ) * Z ^ 4 * (kap 1 (1 / 6)) * (kap 1 (1 / 6)) + (46080 : ℝ) * Z ^ 4) * k2s
    + ((9216 : ℝ) * Z ^ 6) * k6t
    + ((-18432 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) + (221184 : ℝ) * Z ^ 6 * (kap 1 (1 / 2)) + (-221184 : ℝ) * Z ^ 6 * (kap 1 (1 / 6))) * k5t
    + ((-36864 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) + (442368 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) * (kap 1 (1 / 2)) + (-442368 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) * (kap 1 (1 / 6)) + (-24576 : ℝ) * Z ^ 6 * (kap0 2) + (73728 : ℝ) * Z ^ 6 * (kap 2 (1 / 3)) + (-749568 : ℝ) * Z ^ 6 * (kap 2 (1 / 2)) + (110592 : ℝ) * Z ^ 6 * (kap 1 (1 / 6)) * (kap 1 (1 / 6)) + (27648 : ℝ) * Z ^ 6) * k4t
    + ((1069056 : ℝ) * Z ^ 6 * (kap 3 (1 / 2)) + (73728 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) + (-884736 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) * (kap 1 (1 / 2)) + (884736 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) * (kap 1 (1 / 6)) + (49152 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) * (kap0 2) + (-313344 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) * (kap 2 (1 / 3)) + (1499136 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) * (kap 2 (1 / 2)) + (-221184 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) * (kap 1 (1 / 6)) * (kap 1 (1 / 6)) + (-55296 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) + (1327104 : ℝ) * Z ^ 6 * (kap 1 (1 / 2)) * (kap 2 (1 / 3)) + (-1327104 : ℝ) * Z ^ 6 * (kap 2 (1 / 3)) * (kap 1 (1 / 6)) + (221184 : ℝ) * Z ^ 6 * (kap 1 (1 / 6)) * (kap 1 (1 / 6)) * (kap 1 (1 / 6)) + (55296 : ℝ) * Z ^ 6 * (kap 1 (1 / 6)) + (-27648 : ℝ) * Z ^ 6 * (kap 3 (1 / 3)) + (-331776 : ℝ) * Z ^ 4 * (kap 1 (1 / 2)) + (331776 : ℝ) * Z ^ 4 * (kap 1 (1 / 6))) * k3t
    + ((2138112 : ℝ) * Z ^ 6 * (kap 3 (1 / 2)) * (kap 1 (1 / 3)) + (995328 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) + (-5308416 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) * (kap 1 (1 / 2)) + (5308416 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) * (kap 1 (1 / 6)) + (147456 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) * (kap0 2) + (-847872 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) * (kap 2 (1 / 3)) + (4497408 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) * (kap 2 (1 / 2)) + (-663552 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) * (kap 1 (1 / 6)) * (kap 1 (1 / 6)) + (82944 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) + (3538944 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) * (kap 1 (1 / 2)) * (kap 2 (1 / 3)) + (-884736 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) * (kap 1 (1 / 2)) + (-3538944 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) * (kap 2 (1 / 3)) * (kap 1 (1 / 6)) + (442368 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) * (kap 1 (1 / 6)) * (kap 1 (1 / 6)) * (kap 1 (1 / 6)) + (995328 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) * (kap 1 (1 / 6)) + (-49152 : ℝ) * Z ^ 6 * (kap0 2) * (kap 2 (1 / 3)) + (12288 : ℝ) * Z ^ 6 * (kap0 2) + (147456 : ℝ) * Z ^ 6 * (kap 2 (1 / 3)) * (kap 2 (1 / 3)) + (-1499136 : ℝ) * Z ^ 6 * (kap 2 (1 / 3)) * (kap 2 (1 / 2)) + (221184 : ℝ) * Z ^ 6 * (kap 2 (1 / 3)) * (kap 1 (1 / 6)) * (kap 1 (1 / 6)) + (18432 : ℝ) * Z ^ 6 * (kap 2 (1 / 3)) + (374784 : ℝ) * Z ^ 6 * (kap 2 (1 / 2)) + (-700416 : ℝ) * Z ^ 6 * (kap 4 (1 / 2)) + (-184320 : ℝ) * Z ^ 6 * (kap0 4) + (-55296 : ℝ) * Z ^ 6 * (kap 1 (1 / 6)) * (kap 1 (1 / 6)) + (-4608 : ℝ) * Z ^ 6 + (-9216 : ℝ) * Z ^ 4 * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) + (-663552 : ℝ) * Z ^ 4 * (kap 1 (1 / 3)) * (kap 1 (1 / 2)) + (663552 : ℝ) * Z ^ 4 * (kap 1 (1 / 3)) * (kap 1 (1 / 6)) + (-18432 : ℝ) * Z ^ 4 * (kap0 2) + (9216 : ℝ) * Z ^ 4 * (kap 2 (1 / 3)) + (516096 : ℝ) * Z ^ 4 * (kap 2 (1 / 2)) + (-147456 : ℝ) * Z ^ 4 * (kap 1 (1 / 6)) * (kap 1 (1 / 6)) + (-39168 : ℝ) * Z ^ 4) * k2t
    + ((147456 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) + (147456 : ℝ) * Z ^ 6 * (kap 1 (1 / 6))) * k5h
    + ((700416 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) + (294912 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) * (kap 1 (1 / 2)) + (294912 : ℝ) * Z ^ 6 * (kap 1 (1 / 2)) * (kap 1 (1 / 6)) + (-10240 : ℝ) * Z ^ 6 * (kap0 2) + ((14336 : ℝ) / 5) * Z ^ 6 * (kap 2 (1 / 2)) + (36864 : ℝ) * Z ^ 6 * (kap 1 (1 / 6)) * (kap 1 (1 / 6)) + (184320 : ℝ) * Z ^ 6) * k4h
    + (((17408 : ℝ) / 5) * Z ^ 6 * (kap 3 (1 / 2)) + (-2138112 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) + (-1400832 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) * (kap 1 (1 / 2)) + (-589824 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) * (kap 1 (1 / 2)) * (kap 1 (1 / 2)) + (884736 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) * (kap 2 (1 / 2)) + (-534528 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) + (-589824 : ℝ) * Z ^ 6 * (kap 1 (1 / 2)) * (kap 1 (1 / 2)) * (kap 1 (1 / 6)) + (20480 : ℝ) * Z ^ 6 * (kap 1 (1 / 2)) * (kap0 2) + ((6144 : ℝ) / 5) * Z ^ 6 * (kap 1 (1 / 2)) * (kap 2 (1 / 2)) + (-73728 : ℝ) * Z ^ 6 * (kap 1 (1 / 2)) * (kap 1 (1 / 6)) * (kap 1 (1 / 6)) + (-368640 : ℝ) * Z ^ 6 * (kap 1 (1 / 2)) + (884736 : ℝ) * Z ^ 6 * (kap 2 (1 / 2)) * (kap 1 (1 / 6)) + (-147456 : ℝ) * Z ^ 6 * (kap 1 (1 / 6)) * (kap 1 (1 / 6)) * (kap 1 (1 / 6)) + (-36864 : ℝ) * Z ^ 6 * (kap 1 (1 / 6)) + (-221184 : ℝ) * Z ^ 4 * (kap 1 (1 / 3)) + (-221184 : ℝ) * Z ^ 4 * (kap 1 (1 / 6))) * k3h
    + ((-4497408 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) + (-4276224 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) * (kap 1 (1 / 2)) + (-4202496 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) * (kap 1 (1 / 2)) * (kap 1 (1 / 2)) + (1400832 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) * (kap 2 (1 / 2)) + (-1849344 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) + (-3538944 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) * (kap 1 (1 / 2)) * (kap 1 (1 / 2)) * (kap 1 (1 / 2)) + (2359296 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) * (kap 1 (1 / 2)) * (kap 2 (1 / 2)) + (-1658880 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) * (kap 1 (1 / 2)) + ((16384 : ℝ) / 5) * Z ^ 6 * (kap 1 (1 / 2)) * (kap 1 (1 / 2)) * (kap 1 (1 / 2)) * (kap 1 (1 / 2)) + (-3538944 : ℝ) * Z ^ 6 * (kap 1 (1 / 2)) * (kap 1 (1 / 2)) * (kap 1 (1 / 2)) * (kap 1 (1 / 6)) + (61440 : ℝ) * Z ^ 6 * (kap 1 (1 / 2)) * (kap 1 (1 / 2)) * (kap0 2) + ((-16384 : ℝ) / 5) * Z ^ 6 * (kap 1 (1 / 2)) * (kap 1 (1 / 2)) * (kap 2 (1 / 2)) + (-221184 : ℝ) * Z ^ 6 * (kap 1 (1 / 2)) * (kap 1 (1 / 2)) * (kap 1 (1 / 6)) * (kap 1 (1 / 6)) + ((-5518336 : ℝ) / 5) * Z ^ 6 * (kap 1 (1 / 2)) * (kap 1 (1 / 2)) + (2359296 : ℝ) * Z ^ 6 * (kap 1 (1 / 2)) * (kap 2 (1 / 2)) * (kap 1 (1 / 6)) + (-294912 : ℝ) * Z ^ 6 * (kap 1 (1 / 2)) * (kap 1 (1 / 6)) * (kap 1 (1 / 6)) * (kap 1 (1 / 6)) + (-663552 : ℝ) * Z ^ 6 * (kap 1 (1 / 2)) * (kap 1 (1 / 6)) + (-20480 : ℝ) * Z ^ 6 * (kap0 2) * (kap 2 (1 / 2)) + (5120 : ℝ) * Z ^ 6 * (kap0 2) + ((28672 : ℝ) / 5) * Z ^ 6 * (kap 2 (1 / 2)) * (kap 2 (1 / 2)) + (73728 : ℝ) * Z ^ 6 * (kap 2 (1 / 2)) * (kap 1 (1 / 6)) * (kap 1 (1 / 6)) + ((1836032 : ℝ) / 5) * Z ^ 6 * (kap 2 (1 / 2)) + (4096 : ℝ) * Z ^ 6 * (kap0 4) + (73728 : ℝ) * Z ^ 6 * (kap 1 (1 / 6)) * (kap 1 (1 / 6)) * (kap 1 (1 / 6)) * (kap 1 (1 / 6)) + (6144 : ℝ) * Z ^ 6 * (kap 1 (1 / 6)) * (kap 1 (1 / 6)) + ((-919808 : ℝ) / 5) * Z ^ 6 + (-516096 : ℝ) * Z ^ 4 * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) + (-442368 : ℝ) * Z ^ 4 * (kap 1 (1 / 3)) * (kap 1 (1 / 2)) + (-442368 : ℝ) * Z ^ 4 * (kap 1 (1 / 2)) * (kap 1 (1 / 6)) + (73728 : ℝ) * Z ^ 4 * (kap 1 (1 / 6)) * (kap 1 (1 / 6)) + (-110592 : ℝ) * Z ^ 4) * k2h
    + ((5308416 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) + (4497408 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) * (kap 1 (1 / 2)) + (4276224 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) * (kap 1 (1 / 2)) * (kap 1 (1 / 2)) + (3280896 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) + (4202496 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) * (kap 1 (1 / 2)) * (kap 1 (1 / 2)) * (kap 1 (1 / 2)) + (2899968 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) * (kap 1 (1 / 2)) + (3538944 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) * (kap 1 (1 / 2)) * (kap 1 (1 / 2)) * (kap 1 (1 / 2)) * (kap 1 (1 / 2)) + (2543616 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) * (kap 1 (1 / 2)) * (kap 1 (1 / 2)) + (635904 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) + ((-16384 : ℝ) / 5) * Z ^ 6 * (kap 1 (1 / 2)) * (kap 1 (1 / 2)) * (kap 1 (1 / 2)) * (kap 1 (1 / 2)) * (kap 1 (1 / 2)) + (3538944 : ℝ) * Z ^ 6 * (kap 1 (1 / 2)) * (kap 1 (1 / 2)) * (kap 1 (1 / 2)) * (kap 1 (1 / 2)) * (kap 1 (1 / 6)) + (-61440 : ℝ) * Z ^ 6 * (kap 1 (1 / 2)) * (kap 1 (1 / 2)) * (kap 1 (1 / 2)) * (kap0 2) + (221184 : ℝ) * Z ^ 6 * (kap 1 (1 / 2)) * (kap 1 (1 / 2)) * (kap 1 (1 / 2)) * (kap 1 (1 / 6)) * (kap 1 (1 / 6)) + (1102848 : ℝ) * Z ^ 6 * (kap 1 (1 / 2)) * (kap 1 (1 / 2)) * (kap 1 (1 / 2)) + (294912 : ℝ) * Z ^ 6 * (kap 1 (1 / 2)) * (kap 1 (1 / 2)) * (kap 1 (1 / 6)) * (kap 1 (1 / 6)) * (kap 1 (1 / 6)) + (1548288 : ℝ) * Z ^ 6 * (kap 1 (1 / 2)) * (kap 1 (1 / 2)) * (kap 1 (1 / 6)) + (-20480 : ℝ) * Z ^ 6 * (kap 1 (1 / 2)) * (kap0 2) + (-4096 : ℝ) * Z ^ 6 * (kap 1 (1 / 2)) * (kap0 4) + (-73728 : ℝ) * Z ^ 6 * (kap 1 (1 / 2)) * (kap 1 (1 / 6)) * (kap 1 (1 / 6)) * (kap 1 (1 / 6)) * (kap 1 (1 / 6)) + (49152 : ℝ) * Z ^ 6 * (kap 1 (1 / 2)) * (kap 1 (1 / 6)) * (kap 1 (1 / 6)) + ((2299392 : ℝ) / 5) * Z ^ 6 * (kap 1 (1 / 2)) + (73728 : ℝ) * Z ^ 6 * (kap 1 (1 / 6)) * (kap 1 (1 / 6)) * (kap 1 (1 / 6)) + (165888 : ℝ) * Z ^ 6 * (kap 1 (1 / 6)) + (663552 : ℝ) * Z ^ 4 * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) + (516096 : ℝ) * Z ^ 4 * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) * (kap 1 (1 / 2)) + (442368 : ℝ) * Z ^ 4 * (kap 1 (1 / 3)) * (kap 1 (1 / 2)) * (kap 1 (1 / 2)) + (276480 : ℝ) * Z ^ 4 * (kap 1 (1 / 3)) + (442368 : ℝ) * Z ^ 4 * (kap 1 (1 / 2)) * (kap 1 (1 / 2)) * (kap 1 (1 / 6)) + (-73728 : ℝ) * Z ^ 4 * (kap 1 (1 / 2)) * (kap 1 (1 / 6)) * (kap 1 (1 / 6)) + (110592 : ℝ) * Z ^ 4 * (kap 1 (1 / 2)) + (73728 : ℝ) * Z ^ 4 * (kap 1 (1 / 6)) * (kap 1 (1 / 6)) * (kap 1 (1 / 6)) + (129024 : ℝ) * Z ^ 4 * (kap 1 (1 / 6))) * kh
    + ((46448640 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) + (17252352 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) * (kap 1 (1 / 6)) + (-1990656 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) * (kap0 2) + (5529600 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) * (kap 1 (1 / 6)) * (kap 1 (1 / 6)) + (-165888 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) + (-663552 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) * (kap0 2) * (kap 1 (1 / 6)) + (1990656 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) * (kap 1 (1 / 6)) * (kap 1 (1 / 6)) * (kap 1 (1 / 6)) + (718848 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) * (kap 1 (1 / 6)) + (-221184 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) * (kap0 2) * (kap 1 (1 / 6)) * (kap 1 (1 / 6)) + (-73728 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) * (kap0 2) + (884736 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) * (kap0 4) + (663552 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) * (kap 1 (1 / 6)) * (kap 1 (1 / 6)) * (kap 1 (1 / 6)) * (kap 1 (1 / 6)) + (165888 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) * (kap 1 (1 / 6)) * (kap 1 (1 / 6)) + (-170496 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) + (-73728 : ℝ) * Z ^ 6 * (kap0 2) * (kap 1 (1 / 6)) * (kap 1 (1 / 6)) * (kap 1 (1 / 6)) + (-24576 : ℝ) * Z ^ 6 * (kap0 2) * (kap 1 (1 / 6)) + (294912 : ℝ) * Z ^ 6 * (kap0 4) * (kap 1 (1 / 6)) + (221184 : ℝ) * Z ^ 6 * (kap 1 (1 / 6)) * (kap 1 (1 / 6)) * (kap 1 (1 / 6)) * (kap 1 (1 / 6)) * (kap 1 (1 / 6)) + (92160 : ℝ) * Z ^ 6 * (kap 1 (1 / 6)) * (kap 1 (1 / 6)) * (kap 1 (1 / 6)) + (26112 : ℝ) * Z ^ 6 * (kap 1 (1 / 6)) + (-1216512 : ℝ) * Z ^ 4 * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) + (-184320 : ℝ) * Z ^ 4 * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) * (kap 1 (1 / 6)) + (-884736 : ℝ) * Z ^ 4 * (kap 1 (1 / 3)) * (kap0 2) + (-110592 : ℝ) * Z ^ 4 * (kap 1 (1 / 3)) * (kap 1 (1 / 6)) * (kap 1 (1 / 6)) + (-276480 : ℝ) * Z ^ 4 * (kap 1 (1 / 3)) + (-294912 : ℝ) * Z ^ 4 * (kap0 2) * (kap 1 (1 / 6)) + (36864 : ℝ) * Z ^ 4 * (kap 1 (1 / 6)) * (kap 1 (1 / 6)) * (kap 1 (1 / 6)) + (-18432 : ℝ) * Z ^ 4 * (kap 1 (1 / 6))) * k63
    + ((138350592 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) + (-6119424 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) * (kap0 2) + (11824128 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) + (-780288 : ℝ) * Z ^ 6 * (kap0 2) + (2838528 : ℝ) * Z ^ 6 * (kap0 4) + (920064 : ℝ) * Z ^ 6 + (-3640320 : ℝ) * Z ^ 4 * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) + (-2635776 : ℝ) * Z ^ 4 * (kap0 2) + (-962304 : ℝ) * Z ^ 4) * k3sq
    + ((-70912 : ℝ) * Z ^ 6 + (-288768 : ℝ) * Z ^ 4) * k02
    + ((355328 : ℝ) * Z ^ 6) * k04

end Tower.C6
