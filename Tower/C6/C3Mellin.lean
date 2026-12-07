import Mathlib
import Tower.C6.C3Integrand
import Tower.C6.BoundD7
import Tower.C6.MstarLevel1
import Tower.C6.RhoClosed

/-!
# The Gram rung, C3 step 6: the Mellin transforms; `Ψ̃_H(1/6)` in closed form

Written by `tools/gen_c3mellin.py`.  `Ψ^S(1/6) = ∫₀^∞ PsiSint` (**`psiS_sixth_integral`**, the 52 terms are integrable), and
`PsiSint = Z⁴ J4 + Z⁶ J6` (`psiS_integrand`).  The atoms of `J4`, `J6` have explicit Mellin transforms: by the change of variables
`Z ↦ dZ` and `mellin_qc` at `x = 0`, `∫ Z^n Σ σ_k(m) e^{-2πmdZ} = d^{-(n+1)} n!/(2π)^{n+1} ζ(n+1) ζ(n+1-k)` (**`mellin_qaS`**) and
`∫ Z^n Σ m σ_k(m) e^{-2πmdZ} = d^{-(n+1)} n!/(2π)^{n+1} ζ(n) ζ(n-k)` (**`mellin_qaN`**); these integrands are integrable because their
integrals are positive (`integral_undef`).  On the axis `Ψ^W (T_A + T_B) = Σ c66(n) e^{-2πnZ}` (`evA_f66`), whose transform is `Λ7`
(**`mellin_f66`**).  Hence **`psiH_sixth`** (C3):
`Ψ̃_H(1/6) = (27648/(7π²)) Λ(f,7) - (19688/105) ζ(3)/π³ + 48 ζ(5)/π⁵ - (436/7) ζ(7)/π⁷`.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

/-! ## Linearity on `(0, ∞)` -/

theorem integrableOn_cmul {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0)) (c : ℝ) :
    IntegrableOn (fun Z => c * g Z) (Ioi 0) :=
  Integrable.const_mul hg c

theorem integrableOn_add_cmul {f g : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) (hg : IntegrableOn g (Ioi 0)) (c : ℝ) :
    IntegrableOn (fun Z => f Z + c * g Z) (Ioi 0) :=
  Integrable.add hf (Integrable.const_mul hg c)

theorem integral_cmul_Ioi (g : ℝ → ℝ) (c : ℝ) :
    ∫ Z in Ioi (0 : ℝ), c * g Z = c * ∫ Z in Ioi (0 : ℝ), g Z :=
  integral_const_mul c _

theorem integral_add_cmul {f g : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) (hg : IntegrableOn g (Ioi 0)) (c : ℝ) :
    ∫ Z in Ioi (0 : ℝ), (f Z + c * g Z) = (∫ Z in Ioi (0 : ℝ), f Z) + c * ∫ Z in Ioi (0 : ℝ), g Z := by
  rw [integral_add hf (Integrable.const_mul hg c), integral_const_mul]

theorem zr_pos {s : ℕ} (hs : 2 ≤ s) : 0 < zr s := by
  unfold zr
  exact Summable.tsum_pos (summable_one_div_succ_pow hs) (fun m => by positivity) 0 (by positivity)

/-! ## The Mellin transforms of the atoms -/

/-- `∫ Z^n qc_{a,b}(0, dZ) = d^{-(n+1)} n!/(2π)^{n+1} ζ(n+1-b) ζ(n+1-a)`. -/
theorem mellin_qc0_dil (a b n : ℕ) (ha : a + 2 ≤ n + 1) (hb : b + 2 ≤ n + 1) {d : ℝ} (hd : 0 < d) :
    ∫ Z in Ioi (0 : ℝ), Z ^ n * qc a b 0 (d * Z)
      = (d ^ (n + 1))⁻¹ * ((n.factorial : ℝ) / (2 * π) ^ (n + 1) * zr (n + 1 - b) * zr (n + 1 - a)) := by
  have h := integral_comp_mul_left_Ioi (fun u => u ^ n * qc a b 0 u) 0 hd
  simp only [mul_zero, smul_eq_mul] at h
  rw [mellin_qc a b n ha hb 0, fC_zero] at h
  have e : ∫ Z in Ioi (0 : ℝ), (d * Z) ^ n * qc a b 0 (d * Z)
      = d ^ n * ∫ Z in Ioi (0 : ℝ), Z ^ n * qc a b 0 (d * Z) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun Z _ => ?_)
    ring
  rw [e] at h
  have hdn : d ^ n ≠ 0 := pow_ne_zero n hd.ne'
  have h2 : ∫ Z in Ioi (0 : ℝ), Z ^ n * qc a b 0 (d * Z)
      = (d ^ n)⁻¹ * (d⁻¹ * ((n.factorial : ℝ) / (2 * π) ^ (n + 1) * zr (n + 1 - b) * zr (n + 1 - a))) := by
    rw [← h, ← mul_assoc, inv_mul_cancel₀ hdn, one_mul]
  rw [h2, pow_succ d n, mul_inv]
  ring

/-- The integrand of `mellin_qc0_dil` is integrable: its integral is positive. -/
theorem integrableOn_qc0_dil (a b n : ℕ) (ha : a + 2 ≤ n + 1) (hb : b + 2 ≤ n + 1) {d : ℝ} (hd : 0 < d) :
    IntegrableOn (fun Z => Z ^ n * qc a b 0 (d * Z)) (Ioi 0) := by
  by_contra hni
  have h0 : ∫ Z in Ioi (0 : ℝ), Z ^ n * qc a b 0 (d * Z) = 0 := integral_undef hni
  rw [mellin_qc0_dil a b n ha hb hd] at h0
  have p1 := zr_pos (s := n + 1 - b) (by omega)
  have p2 := zr_pos (s := n + 1 - a) (by omega)
  have p3 : (0 : ℝ) < (d ^ (n + 1))⁻¹ := inv_pos.mpr (pow_pos hd _)
  have p4 : (0 : ℝ) < (n.factorial : ℝ) / (2 * π) ^ (n + 1) :=
    div_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)) (pow_pos (by positivity) _)
  have p5 := mul_pos p3 (mul_pos (mul_pos p4 p1) p2)
  linarith

/-- **`∫ Z^n Σ σ_k(m) e^{-2πmdZ} = d^{-(n+1)} n!/(2π)^{n+1} ζ(n+1) ζ(n+1-k)`.** -/
theorem mellin_qaS (k n : ℕ) (hk : k + 2 ≤ n + 1) {d : ℝ} (hd : 0 < d) :
    ∫ Z in Ioi (0 : ℝ), Z ^ n * RV6.qa (RV6.sig k) (d * Z)
      = (d ^ (n + 1))⁻¹ * ((n.factorial : ℝ) / (2 * π) ^ (n + 1) * zr (n + 1 - 0) * zr (n + 1 - k)) := by
  have e : ∫ Z in Ioi (0 : ℝ), Z ^ n * RV6.qa (RV6.sig k) (d * Z) = ∫ Z in Ioi (0 : ℝ), Z ^ n * qc k 0 0 (d * Z) :=
    setIntegral_congr_fun measurableSet_Ioi (fun Z hZ => by simp only [qc_zero_sig k (mul_pos hd (mem_Ioi.mp hZ))])
  rw [e, mellin_qc0_dil k 0 n hk (by omega) hd]

theorem integrableOn_qaS (k n : ℕ) (hk : k + 2 ≤ n + 1) {d : ℝ} (hd : 0 < d) :
    IntegrableOn (fun Z => Z ^ n * RV6.qa (RV6.sig k) (d * Z)) (Ioi 0) := by
  refine IntegrableOn.congr_fun (integrableOn_qc0_dil k 0 n hk (by omega) hd) (fun Z hZ => ?_) measurableSet_Ioi
  simp only [qc_zero_sig k (mul_pos hd (mem_Ioi.mp hZ))]

/-- **`∫ Z^n Σ m σ_k(m) e^{-2πmdZ} = d^{-(n+1)} n!/(2π)^{n+1} ζ(n) ζ(n-k)`.** -/
theorem mellin_qaN (k n : ℕ) (hk : k + 3 ≤ n + 1) (hn : 2 ≤ n) {d : ℝ} (hd : 0 < d) :
    ∫ Z in Ioi (0 : ℝ), Z ^ n * RV6.qa (fun m => (m : ℝ) * RV6.sig k m) (d * Z)
      = (d ^ (n + 1))⁻¹ * ((n.factorial : ℝ) / (2 * π) ^ (n + 1) * zr (n + 1 - 1) * zr (n + 1 - (k + 1))) := by
  have e : ∫ Z in Ioi (0 : ℝ), Z ^ n * RV6.qa (fun m => (m : ℝ) * RV6.sig k m) (d * Z)
      = ∫ Z in Ioi (0 : ℝ), Z ^ n * qc (k + 1) 1 0 (d * Z) :=
    setIntegral_congr_fun measurableSet_Ioi (fun Z hZ => by simp only [qc_one_zero k (mul_pos hd (mem_Ioi.mp hZ))])
  rw [e, mellin_qc0_dil (k + 1) 1 n (by omega) (by omega) hd]

theorem integrableOn_qaN (k n : ℕ) (hk : k + 3 ≤ n + 1) (hn : 2 ≤ n) {d : ℝ} (hd : 0 < d) :
    IntegrableOn (fun Z => Z ^ n * RV6.qa (fun m => (m : ℝ) * RV6.sig k m) (d * Z)) (Ioi 0) := by
  refine IntegrableOn.congr_fun (integrableOn_qc0_dil (k + 1) 1 n (by omega) (by omega) hd) (fun Z hZ => ?_)
    measurableSet_Ioi
  simp only [qc_one_zero k (mul_pos hd (mem_Ioi.mp hZ))]

/-- On the axis `Ψ^W (T_A + T_B) = Σ c66(n) e^{-2πnZ}`. -/
theorem evA_f66 {Z : ℝ} (hZ : 0 < Z) :
    RV6.evA Tower.RV6.PsiS Z * (RV6.evA TAs Z + RV6.evA TBs Z) = RV6.qa c66 Z := by
  rw [← RV6.evA_add absS_TAs absS_TBs hZ, ← RV6.evA_mul absS_PsiS (RV6.absS_add absS_TAs absS_TBs) hZ]
  unfold RV6.evA
  congr 1
  funext n
  unfold RV6.cfS
  rw [coeff_PsiS_pq, c66_eq_conv]

theorem integrableOn_f66 :
    IntegrableOn (fun Z => Z ^ 6 * (RV6.evA Tower.RV6.PsiS Z * (RV6.evA TAs Z + RV6.evA TBs Z))) (Ioi 0) := by
  obtain ⟨B, K, -, -, hb⟩ := polyBdd_c66
  have h := RV6.integrable_qa_pow hb c66_zero 6 summable_c66
  refine IntegrableOn.congr_fun h (fun Z hZ => ?_) measurableSet_Ioi
  simp only [evA_f66 (mem_Ioi.mp hZ)]
  ring

/-- **`∫ Z⁶ Ψ^W (T_A + T_B) = Λ(f, 7)`.** -/
theorem mellin_f66 :
    ∫ Z in Ioi (0 : ℝ), Z ^ 6 * (RV6.evA Tower.RV6.PsiS Z * (RV6.evA TAs Z + RV6.evA TBs Z)) = Lambda7 := by
  unfold Lambda7
  refine setIntegral_congr_fun measurableSet_Ioi (fun Z hZ => ?_)
  simp only [evA_f66 (mem_Ioi.mp hZ)]
  ring

/-! ## `Ψ^S(1/6)` as an integral -/

set_option maxHeartbeats 4000000 in
/-- **`Ψ^S(1/6) = ∫₀^∞ PsiSint`.** -/
theorem psiS_sixth_integral : PsiS (1 / 6) = ∫ Z in Ioi (0 : ℝ), PsiSint Z := by
  have hF1 : IntegrableOn (PiF 1 3 (1 / 6) (1 / 6) 4) (Ioi 0) :=
    integrableOn_PiF 0 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hF2 : IntegrableOn (PiF 1 3 (1 / 6) (1 / 3) 4) (Ioi 0) :=
    integrableOn_PiF 0 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hF3 : IntegrableOn (PiF 1 3 (1 / 6) (1 / 2) 4) (Ioi 0) :=
    integrableOn_PiF 0 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hF4 : IntegrableOn (PiF 1 3 (1 / 3) (1 / 6) 4) (Ioi 0) :=
    integrableOn_PiF 0 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hF5 : IntegrableOn (PiF 1 3 (1 / 3) (1 / 2) 4) (Ioi 0) :=
    integrableOn_PiF 0 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hF6 : IntegrableOn (PiF 1 3 (1 / 2) (1 / 6) 4) (Ioi 0) :=
    integrableOn_PiF 0 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hF7 : IntegrableOn (PiF 1 3 (1 / 2) (1 / 3) 4) (Ioi 0) :=
    integrableOn_PiF 0 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hF8 : IntegrableOn (PiF0 2 2 (1 / 6) 4) (Ioi 0) :=
    integrableOn_PiF0 1 1 4 (by norm_num) (by norm_num) (by norm_num)
  have hF9 : IntegrableOn (PiF0 2 2 (1 / 3) 4) (Ioi 0) :=
    integrableOn_PiF0 1 1 4 (by norm_num) (by norm_num) (by norm_num)
  have hF10 : IntegrableOn (PiF 2 2 (1 / 6) (1 / 6) 4) (Ioi 0) :=
    integrableOn_PiF 1 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hF11 : IntegrableOn (PiF 2 2 (1 / 6) (1 / 3) 4) (Ioi 0) :=
    integrableOn_PiF 1 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hF12 : IntegrableOn (PiF 2 2 (1 / 6) (1 / 2) 4) (Ioi 0) :=
    integrableOn_PiF 1 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hF13 : IntegrableOn (PiF 2 2 (1 / 3) (1 / 3) 4) (Ioi 0) :=
    integrableOn_PiF 1 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hF14 : IntegrableOn (PiF 2 2 (1 / 3) (1 / 2) 4) (Ioi 0) :=
    integrableOn_PiF 1 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hF15 : IntegrableOn (PiF 1 5 (1 / 6) (1 / 3) 6) (Ioi 0) :=
    integrableOn_PiF 0 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hF16 : IntegrableOn (PiF 1 5 (1 / 6) (1 / 2) 6) (Ioi 0) :=
    integrableOn_PiF 0 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hF17 : IntegrableOn (PiF 1 5 (1 / 3) (1 / 2) 6) (Ioi 0) :=
    integrableOn_PiF 0 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hF18 : IntegrableOn (PiF 1 5 (1 / 2) (1 / 3) 6) (Ioi 0) :=
    integrableOn_PiF 0 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hF19 : IntegrableOn (PiF0 2 4 (1 / 6) 6) (Ioi 0) :=
    integrableOn_PiF0 1 3 6 (by norm_num) (by norm_num) (by norm_num)
  have hF20 : IntegrableOn (PiF0 2 4 (1 / 3) 6) (Ioi 0) :=
    integrableOn_PiF0 1 3 6 (by norm_num) (by norm_num) (by norm_num)
  have hF21 : IntegrableOn (PiF0 2 4 (1 / 2) 6) (Ioi 0) :=
    integrableOn_PiF0 1 3 6 (by norm_num) (by norm_num) (by norm_num)
  have hF22 : IntegrableOn (PiF0 4 2 (1 / 6) 6) (Ioi 0) :=
    integrableOn_PiF0 3 1 6 (by norm_num) (by norm_num) (by norm_num)
  have hF23 : IntegrableOn (PiF 2 4 (1 / 6) (1 / 3) 6) (Ioi 0) :=
    integrableOn_PiF 1 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hF24 : IntegrableOn (PiF 2 4 (1 / 6) (1 / 2) 6) (Ioi 0) :=
    integrableOn_PiF 1 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hF25 : IntegrableOn (PiF0 4 2 (1 / 3) 6) (Ioi 0) :=
    integrableOn_PiF0 3 1 6 (by norm_num) (by norm_num) (by norm_num)
  have hF26 : IntegrableOn (PiF 2 4 (1 / 3) (1 / 2) 6) (Ioi 0) :=
    integrableOn_PiF 1 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hF27 : IntegrableOn (PiF0 4 2 (1 / 2) 6) (Ioi 0) :=
    integrableOn_PiF0 3 1 6 (by norm_num) (by norm_num) (by norm_num)
  have hF28 : IntegrableOn (PiF 2 4 (1 / 2) (1 / 6) 6) (Ioi 0) :=
    integrableOn_PiF 1 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hF29 : IntegrableOn (PiF 2 4 (1 / 2) (1 / 3) 6) (Ioi 0) :=
    integrableOn_PiF 1 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hF30 : IntegrableOn (PiF 2 4 (1 / 2) (1 / 2) 6) (Ioi 0) :=
    integrableOn_PiF 1 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hF31 : IntegrableOn (PiF 3 3 (1 / 6) (1 / 6) 6) (Ioi 0) :=
    integrableOn_PiF 2 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hF32 : IntegrableOn (PiF 3 3 (1 / 6) (1 / 3) 6) (Ioi 0) :=
    integrableOn_PiF 2 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hF33 : IntegrableOn (PiF 3 3 (1 / 6) (1 / 2) 6) (Ioi 0) :=
    integrableOn_PiF 2 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hF34 : IntegrableOn (PiF 3 3 (1 / 3) (1 / 3) 6) (Ioi 0) :=
    integrableOn_PiF 2 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hF35 : IntegrableOn (PiF 3 3 (1 / 3) (1 / 2) 6) (Ioi 0) :=
    integrableOn_PiF 2 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hF36 : IntegrableOn (PiF 3 3 (1 / 2) (1 / 2) 6) (Ioi 0) :=
    integrableOn_PiF 2 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have T1 := integrableOn_cmul hF1 (110592 : ℝ)
  have T2 := integrableOn_add_cmul T1 hF2 (-331776 : ℝ)
  have T3 := integrableOn_add_cmul T2 hF3 (221184 : ℝ)
  have T4 := integrableOn_add_cmul T3 hF4 (-110592 : ℝ)
  have T5 := integrableOn_add_cmul T4 hF5 (221184 : ℝ)
  have T6 := integrableOn_add_cmul T5 hF6 (36864 : ℝ)
  have T7 := integrableOn_add_cmul T6 hF7 (331776 : ℝ)
  have T8 := integrableOn_add_cmul T7 hF8 (-294912 : ℝ)
  have T9 := integrableOn_add_cmul T8 hF9 (18432 : ℝ)
  have T10 := integrableOn_add_cmul T9 hF10 (184320 : ℝ)
  have T11 := integrableOn_add_cmul T10 hF11 (-147456 : ℝ)
  have T12 := integrableOn_add_cmul T11 hF12 (73728 : ℝ)
  have T13 := integrableOn_add_cmul T12 hF13 (-9216 : ℝ)
  have T14 := integrableOn_add_cmul T13 hF14 (-516096 : ℝ)
  have T15 := integrableOn_add_cmul T14 hF15 (221184 : ℝ)
  have T16 := integrableOn_add_cmul T15 hF16 (-147456 : ℝ)
  have T17 := integrableOn_add_cmul T16 hF17 (-147456 : ℝ)
  have T18 := integrableOn_add_cmul T17 hF18 (-221184 : ℝ)
  have T19 := integrableOn_add_cmul T18 hF19 (12288 : ℝ)
  have T20 := integrableOn_add_cmul T19 hF20 (24576 : ℝ)
  have T21 := integrableOn_add_cmul T20 hF21 (10240 : ℝ)
  have T22 := integrableOn_add_cmul T21 hF22 (294912 : ℝ)
  have T23 := integrableOn_add_cmul T22 hF23 (110592 : ℝ)
  have T24 := integrableOn_add_cmul T23 hF24 (36864 : ℝ)
  have T25 := integrableOn_add_cmul T24 hF25 (184320 : ℝ)
  have T26 := integrableOn_add_cmul T25 hF26 (700416 : ℝ)
  have T27 := integrableOn_add_cmul T26 hF27 (-4096 : ℝ)
  have T28 := integrableOn_add_cmul T27 hF28 (-12288 : ℝ)
  have T29 := integrableOn_add_cmul T28 hF29 (749568 : ℝ)
  have T30 := integrableOn_add_cmul T29 hF30 ((-14336 : ℝ) / 5)
  have T31 := integrableOn_add_cmul T30 hF31 (-55296 : ℝ)
  have T32 := integrableOn_add_cmul T31 hF32 (110592 : ℝ)
  have T33 := integrableOn_add_cmul T32 hF33 (-73728 : ℝ)
  have T34 := integrableOn_add_cmul T33 hF34 (-27648 : ℝ)
  have T35 := integrableOn_add_cmul T34 hF35 (-1069056 : ℝ)
  have e : ∫ Z in Ioi (0 : ℝ), PsiSint Z = (110592 : ℝ) * (∫ Z in Ioi (0 : ℝ), PiF 1 3 (1 / 6) (1 / 6) 4 Z) + (-331776 : ℝ) * (∫ Z in Ioi (0 : ℝ), PiF 1 3 (1 / 6) (1 / 3) 4 Z) + (221184 : ℝ) * (∫ Z in Ioi (0 : ℝ), PiF 1 3 (1 / 6) (1 / 2) 4 Z) + (-110592 : ℝ) * (∫ Z in Ioi (0 : ℝ), PiF 1 3 (1 / 3) (1 / 6) 4 Z) + (221184 : ℝ) * (∫ Z in Ioi (0 : ℝ), PiF 1 3 (1 / 3) (1 / 2) 4 Z) + (36864 : ℝ) * (∫ Z in Ioi (0 : ℝ), PiF 1 3 (1 / 2) (1 / 6) 4 Z) + (331776 : ℝ) * (∫ Z in Ioi (0 : ℝ), PiF 1 3 (1 / 2) (1 / 3) 4 Z) + (-294912 : ℝ) * (∫ Z in Ioi (0 : ℝ), PiF0 2 2 (1 / 6) 4 Z) + (18432 : ℝ) * (∫ Z in Ioi (0 : ℝ), PiF0 2 2 (1 / 3) 4 Z) + (184320 : ℝ) * (∫ Z in Ioi (0 : ℝ), PiF 2 2 (1 / 6) (1 / 6) 4 Z) + (-147456 : ℝ) * (∫ Z in Ioi (0 : ℝ), PiF 2 2 (1 / 6) (1 / 3) 4 Z) + (73728 : ℝ) * (∫ Z in Ioi (0 : ℝ), PiF 2 2 (1 / 6) (1 / 2) 4 Z) + (-9216 : ℝ) * (∫ Z in Ioi (0 : ℝ), PiF 2 2 (1 / 3) (1 / 3) 4 Z) + (-516096 : ℝ) * (∫ Z in Ioi (0 : ℝ), PiF 2 2 (1 / 3) (1 / 2) 4 Z) + (221184 : ℝ) * (∫ Z in Ioi (0 : ℝ), PiF 1 5 (1 / 6) (1 / 3) 6 Z) + (-147456 : ℝ) * (∫ Z in Ioi (0 : ℝ), PiF 1 5 (1 / 6) (1 / 2) 6 Z) + (-147456 : ℝ) * (∫ Z in Ioi (0 : ℝ), PiF 1 5 (1 / 3) (1 / 2) 6 Z) + (-221184 : ℝ) * (∫ Z in Ioi (0 : ℝ), PiF 1 5 (1 / 2) (1 / 3) 6 Z) + (12288 : ℝ) * (∫ Z in Ioi (0 : ℝ), PiF0 2 4 (1 / 6) 6 Z) + (24576 : ℝ) * (∫ Z in Ioi (0 : ℝ), PiF0 2 4 (1 / 3) 6 Z) + (10240 : ℝ) * (∫ Z in Ioi (0 : ℝ), PiF0 2 4 (1 / 2) 6 Z) + (294912 : ℝ) * (∫ Z in Ioi (0 : ℝ), PiF0 4 2 (1 / 6) 6 Z) + (110592 : ℝ) * (∫ Z in Ioi (0 : ℝ), PiF 2 4 (1 / 6) (1 / 3) 6 Z) + (36864 : ℝ) * (∫ Z in Ioi (0 : ℝ), PiF 2 4 (1 / 6) (1 / 2) 6 Z) + (184320 : ℝ) * (∫ Z in Ioi (0 : ℝ), PiF0 4 2 (1 / 3) 6 Z) + (700416 : ℝ) * (∫ Z in Ioi (0 : ℝ), PiF 2 4 (1 / 3) (1 / 2) 6 Z) + (-4096 : ℝ) * (∫ Z in Ioi (0 : ℝ), PiF0 4 2 (1 / 2) 6 Z) + (-12288 : ℝ) * (∫ Z in Ioi (0 : ℝ), PiF 2 4 (1 / 2) (1 / 6) 6 Z) + (749568 : ℝ) * (∫ Z in Ioi (0 : ℝ), PiF 2 4 (1 / 2) (1 / 3) 6 Z) + ((-14336 : ℝ) / 5) * (∫ Z in Ioi (0 : ℝ), PiF 2 4 (1 / 2) (1 / 2) 6 Z) + (-55296 : ℝ) * (∫ Z in Ioi (0 : ℝ), PiF 3 3 (1 / 6) (1 / 6) 6 Z) + (110592 : ℝ) * (∫ Z in Ioi (0 : ℝ), PiF 3 3 (1 / 6) (1 / 3) 6 Z) + (-73728 : ℝ) * (∫ Z in Ioi (0 : ℝ), PiF 3 3 (1 / 6) (1 / 2) 6 Z) + (-27648 : ℝ) * (∫ Z in Ioi (0 : ℝ), PiF 3 3 (1 / 3) (1 / 3) 6 Z) + (-1069056 : ℝ) * (∫ Z in Ioi (0 : ℝ), PiF 3 3 (1 / 3) (1 / 2) 6 Z) + ((-17408 : ℝ) / 5) * (∫ Z in Ioi (0 : ℝ), PiF 3 3 (1 / 2) (1 / 2) 6 Z) := by
    unfold PsiSint
    rw [integral_add_cmul T35 hF36 ((-17408 : ℝ) / 5),
      integral_add_cmul T34 hF35 (-1069056 : ℝ),
      integral_add_cmul T33 hF34 (-27648 : ℝ),
      integral_add_cmul T32 hF33 (-73728 : ℝ),
      integral_add_cmul T31 hF32 (110592 : ℝ),
      integral_add_cmul T30 hF31 (-55296 : ℝ),
      integral_add_cmul T29 hF30 ((-14336 : ℝ) / 5),
      integral_add_cmul T28 hF29 (749568 : ℝ),
      integral_add_cmul T27 hF28 (-12288 : ℝ),
      integral_add_cmul T26 hF27 (-4096 : ℝ),
      integral_add_cmul T25 hF26 (700416 : ℝ),
      integral_add_cmul T24 hF25 (184320 : ℝ),
      integral_add_cmul T23 hF24 (36864 : ℝ),
      integral_add_cmul T22 hF23 (110592 : ℝ),
      integral_add_cmul T21 hF22 (294912 : ℝ),
      integral_add_cmul T20 hF21 (10240 : ℝ),
      integral_add_cmul T19 hF20 (24576 : ℝ),
      integral_add_cmul T18 hF19 (12288 : ℝ),
      integral_add_cmul T17 hF18 (-221184 : ℝ),
      integral_add_cmul T16 hF17 (-147456 : ℝ),
      integral_add_cmul T15 hF16 (-147456 : ℝ),
      integral_add_cmul T14 hF15 (221184 : ℝ),
      integral_add_cmul T13 hF14 (-516096 : ℝ),
      integral_add_cmul T12 hF13 (-9216 : ℝ),
      integral_add_cmul T11 hF12 (73728 : ℝ),
      integral_add_cmul T10 hF11 (-147456 : ℝ),
      integral_add_cmul T9 hF10 (184320 : ℝ),
      integral_add_cmul T8 hF9 (18432 : ℝ),
      integral_add_cmul T7 hF8 (-294912 : ℝ),
      integral_add_cmul T6 hF7 (331776 : ℝ),
      integral_add_cmul T5 hF6 (36864 : ℝ),
      integral_add_cmul T4 hF5 (221184 : ℝ),
      integral_add_cmul T3 hF4 (-110592 : ℝ),
      integral_add_cmul T2 hF3 (221184 : ℝ),
      integral_add_cmul T1 hF2 (-331776 : ℝ),
      integral_cmul_Ioi (PiF 1 3 (1 / 6) (1 / 6) 4) (110592 : ℝ)]
  rw [e]
  unfold PsiS PiT PiT0
  simp only [show (1 : ℝ) * (1 / 6) = 1 / 6 by norm_num, show (2 : ℝ) * (1 / 6) = 1 / 3 by norm_num,
    show (3 : ℝ) * (1 / 6) = 1 / 2 by norm_num]

/-! ## The transforms of the atoms -/

theorem melS_3_4_1 :
    ∫ Z in Ioi (0 : ℝ), Z ^ 4 * RV6.qa (RV6.sig 3) (1 * Z) = ((3 : ℝ) / 4) / π ^ 5 * zr 5 * zr 2 := by
  have hf : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [mellin_qaS 3 4 (by norm_num) (by norm_num : (0 : ℝ) < 1), hf, show (4 + 1 - 0 : ℕ) = 5 from rfl, show (4 + 1 - 3 : ℕ) = 2 from rfl]
  first
    | ring1
    | (field_simp; ring1)

theorem melN_1_4_1 :
    ∫ Z in Ioi (0 : ℝ), Z ^ 4 * RV6.qa (fun m => (m : ℝ) * RV6.sig 1 m) (1 * Z) = ((3 : ℝ) / 4) / π ^ 5 * zr 4 * zr 3 := by
  have hf : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [mellin_qaN 1 4 (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 1), hf, show (4 + 1 - 1 : ℕ) = 4 from rfl, show (4 + 1 - (1 + 1) : ℕ) = 3 from rfl]
  first
    | ring1
    | (field_simp; ring1)

theorem melS_3_4_2 :
    ∫ Z in Ioi (0 : ℝ), Z ^ 4 * RV6.qa (RV6.sig 3) (2 * Z) = ((3 : ℝ) / 128) / π ^ 5 * zr 5 * zr 2 := by
  have hf : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [mellin_qaS 3 4 (by norm_num) (by norm_num : (0 : ℝ) < 2), hf, show (4 + 1 - 0 : ℕ) = 5 from rfl, show (4 + 1 - 3 : ℕ) = 2 from rfl]
  first
    | ring1
    | (field_simp; ring1)

theorem melN_1_4_2 :
    ∫ Z in Ioi (0 : ℝ), Z ^ 4 * RV6.qa (fun m => (m : ℝ) * RV6.sig 1 m) (2 * Z) = ((3 : ℝ) / 128) / π ^ 5 * zr 4 * zr 3 := by
  have hf : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [mellin_qaN 1 4 (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 2), hf, show (4 + 1 - 1 : ℕ) = 4 from rfl, show (4 + 1 - (1 + 1) : ℕ) = 3 from rfl]
  first
    | ring1
    | (field_simp; ring1)

theorem melS_3_4_3 :
    ∫ Z in Ioi (0 : ℝ), Z ^ 4 * RV6.qa (RV6.sig 3) (3 * Z) = ((1 : ℝ) / 324) / π ^ 5 * zr 5 * zr 2 := by
  have hf : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [mellin_qaS 3 4 (by norm_num) (by norm_num : (0 : ℝ) < 3), hf, show (4 + 1 - 0 : ℕ) = 5 from rfl, show (4 + 1 - 3 : ℕ) = 2 from rfl]
  first
    | ring1
    | (field_simp; ring1)

theorem melN_1_4_3 :
    ∫ Z in Ioi (0 : ℝ), Z ^ 4 * RV6.qa (fun m => (m : ℝ) * RV6.sig 1 m) (3 * Z) = ((1 : ℝ) / 324) / π ^ 5 * zr 4 * zr 3 := by
  have hf : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [mellin_qaN 1 4 (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 3), hf, show (4 + 1 - 1 : ℕ) = 4 from rfl, show (4 + 1 - (1 + 1) : ℕ) = 3 from rfl]
  first
    | ring1
    | (field_simp; ring1)

theorem melS_3_4_6 :
    ∫ Z in Ioi (0 : ℝ), Z ^ 4 * RV6.qa (RV6.sig 3) (6 * Z) = ((1 : ℝ) / 10368) / π ^ 5 * zr 5 * zr 2 := by
  have hf : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [mellin_qaS 3 4 (by norm_num) (by norm_num : (0 : ℝ) < 6), hf, show (4 + 1 - 0 : ℕ) = 5 from rfl, show (4 + 1 - 3 : ℕ) = 2 from rfl]
  first
    | ring1
    | (field_simp; ring1)

theorem melS_5_6_1 :
    ∫ Z in Ioi (0 : ℝ), Z ^ 6 * RV6.qa (RV6.sig 5) (1 * Z) = ((45 : ℝ) / 8) / π ^ 7 * zr 7 * zr 2 := by
  have hf : ((Nat.factorial 6 : ℕ) : ℝ) = 720 := by norm_num [Nat.factorial]
  rw [mellin_qaS 5 6 (by norm_num) (by norm_num : (0 : ℝ) < 1), hf, show (6 + 1 - 0 : ℕ) = 7 from rfl, show (6 + 1 - 5 : ℕ) = 2 from rfl]
  first
    | ring1
    | (field_simp; ring1)

theorem melN_3_6_1 :
    ∫ Z in Ioi (0 : ℝ), Z ^ 6 * RV6.qa (fun m => (m : ℝ) * RV6.sig 3 m) (1 * Z) = ((45 : ℝ) / 8) / π ^ 7 * zr 6 * zr 3 := by
  have hf : ((Nat.factorial 6 : ℕ) : ℝ) = 720 := by norm_num [Nat.factorial]
  rw [mellin_qaN 3 6 (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 1), hf, show (6 + 1 - 1 : ℕ) = 6 from rfl, show (6 + 1 - (3 + 1) : ℕ) = 3 from rfl]
  first
    | ring1
    | (field_simp; ring1)

theorem melS_5_6_2 :
    ∫ Z in Ioi (0 : ℝ), Z ^ 6 * RV6.qa (RV6.sig 5) (2 * Z) = ((45 : ℝ) / 1024) / π ^ 7 * zr 7 * zr 2 := by
  have hf : ((Nat.factorial 6 : ℕ) : ℝ) = 720 := by norm_num [Nat.factorial]
  rw [mellin_qaS 5 6 (by norm_num) (by norm_num : (0 : ℝ) < 2), hf, show (6 + 1 - 0 : ℕ) = 7 from rfl, show (6 + 1 - 5 : ℕ) = 2 from rfl]
  first
    | ring1
    | (field_simp; ring1)

theorem melN_3_6_2 :
    ∫ Z in Ioi (0 : ℝ), Z ^ 6 * RV6.qa (fun m => (m : ℝ) * RV6.sig 3 m) (2 * Z) = ((45 : ℝ) / 1024) / π ^ 7 * zr 6 * zr 3 := by
  have hf : ((Nat.factorial 6 : ℕ) : ℝ) = 720 := by norm_num [Nat.factorial]
  rw [mellin_qaN 3 6 (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 2), hf, show (6 + 1 - 1 : ℕ) = 6 from rfl, show (6 + 1 - (3 + 1) : ℕ) = 3 from rfl]
  first
    | ring1
    | (field_simp; ring1)

theorem melS_5_6_3 :
    ∫ Z in Ioi (0 : ℝ), Z ^ 6 * RV6.qa (RV6.sig 5) (3 * Z) = ((5 : ℝ) / 1944) / π ^ 7 * zr 7 * zr 2 := by
  have hf : ((Nat.factorial 6 : ℕ) : ℝ) = 720 := by norm_num [Nat.factorial]
  rw [mellin_qaS 5 6 (by norm_num) (by norm_num : (0 : ℝ) < 3), hf, show (6 + 1 - 0 : ℕ) = 7 from rfl, show (6 + 1 - 5 : ℕ) = 2 from rfl]
  first
    | ring1
    | (field_simp; ring1)

theorem melN_3_6_3 :
    ∫ Z in Ioi (0 : ℝ), Z ^ 6 * RV6.qa (fun m => (m : ℝ) * RV6.sig 3 m) (3 * Z) = ((5 : ℝ) / 1944) / π ^ 7 * zr 6 * zr 3 := by
  have hf : ((Nat.factorial 6 : ℕ) : ℝ) = 720 := by norm_num [Nat.factorial]
  rw [mellin_qaN 3 6 (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 3), hf, show (6 + 1 - 1 : ℕ) = 6 from rfl, show (6 + 1 - (3 + 1) : ℕ) = 3 from rfl]
  first
    | ring1
    | (field_simp; ring1)

theorem melS_5_6_6 :
    ∫ Z in Ioi (0 : ℝ), Z ^ 6 * RV6.qa (RV6.sig 5) (6 * Z) = ((5 : ℝ) / 248832) / π ^ 7 * zr 7 * zr 2 := by
  have hf : ((Nat.factorial 6 : ℕ) : ℝ) = 720 := by norm_num [Nat.factorial]
  rw [mellin_qaS 5 6 (by norm_num) (by norm_num : (0 : ℝ) < 6), hf, show (6 + 1 - 0 : ℕ) = 7 from rfl, show (6 + 1 - 5 : ℕ) = 2 from rfl]
  first
    | ring1
    | (field_simp; ring1)

/-! ## `Ψ̃_H(1/6)` -/

set_option maxHeartbeats 4000000 in
/-- `Ψ^S(1/6)` through the transforms of the atoms. -/
theorem psiS_sixth_eq : PsiS (1 / 6) = (7680 : ℝ) * (((3 : ℝ) / 4) / π ^ 5 * zr 5 * zr 2) + (-497664 : ℝ) * (((3 : ℝ) / 4) / π ^ 5 * zr 4 * zr 3) + (-98304 : ℝ) * (((3 : ℝ) / 128) / π ^ 5 * zr 5 * zr 2) + (3538944 : ℝ) * (((3 : ℝ) / 128) / π ^ 5 * zr 4 * zr 3) + (-622080 : ℝ) * (((1 : ℝ) / 324) / π ^ 5 * zr 5 * zr 2) + (8957952 : ℝ) * (((1 : ℝ) / 324) / π ^ 5 * zr 4 * zr 3) + (7962624 : ℝ) * (((1 : ℝ) / 10368) / π ^ 5 * zr 5 * zr 2) + ((221184 : ℝ) / 7) * Lambda7 + ((-512 : ℝ) / 21) * (((45 : ℝ) / 8) / π ^ 7 * zr 7 * zr 2) + ((1779712 : ℝ) / 5) * (((45 : ℝ) / 8) / π ^ 7 * zr 6 * zr 3) + ((-2031616 : ℝ) / 21) * (((45 : ℝ) / 1024) / π ^ 7 * zr 7 * zr 2) + ((-59572224 : ℝ) / 5) * (((45 : ℝ) / 1024) / π ^ 7 * zr 6 * zr 3) + ((-1119744 : ℝ) / 35) * (((5 : ℝ) / 1944) / π ^ 7 * zr 7 * zr 2) + (-53747712 : ℝ) * (((5 : ℝ) / 1944) / π ^ 7 * zr 6 * zr 3) + ((2579890176 : ℝ) / 35) * (((5 : ℝ) / 248832) / π ^ 7 * zr 7 * zr 2) := by
  have hJ : ∫ Z in Ioi (0 : ℝ), PsiSint Z = ∫ Z in Ioi (0 : ℝ), ((7680 : ℝ) * (Z ^ 4 * RV6.qa (RV6.sig 3) (1 * Z)) + (-497664 : ℝ) * (Z ^ 4 * RV6.qa (fun m => (m : ℝ) * RV6.sig 1 m) (1 * Z)) + (-98304 : ℝ) * (Z ^ 4 * RV6.qa (RV6.sig 3) (2 * Z)) + (3538944 : ℝ) * (Z ^ 4 * RV6.qa (fun m => (m : ℝ) * RV6.sig 1 m) (2 * Z)) + (-622080 : ℝ) * (Z ^ 4 * RV6.qa (RV6.sig 3) (3 * Z)) + (8957952 : ℝ) * (Z ^ 4 * RV6.qa (fun m => (m : ℝ) * RV6.sig 1 m) (3 * Z)) + (7962624 : ℝ) * (Z ^ 4 * RV6.qa (RV6.sig 3) (6 * Z)) + ((221184 : ℝ) / 7) * (Z ^ 6 * (RV6.evA Tower.RV6.PsiS Z * (RV6.evA TAs Z + RV6.evA TBs Z))) + ((-512 : ℝ) / 21) * (Z ^ 6 * RV6.qa (RV6.sig 5) (1 * Z)) + ((1779712 : ℝ) / 5) * (Z ^ 6 * RV6.qa (fun m => (m : ℝ) * RV6.sig 3 m) (1 * Z)) + ((-2031616 : ℝ) / 21) * (Z ^ 6 * RV6.qa (RV6.sig 5) (2 * Z)) + ((-59572224 : ℝ) / 5) * (Z ^ 6 * RV6.qa (fun m => (m : ℝ) * RV6.sig 3 m) (2 * Z)) + ((-1119744 : ℝ) / 35) * (Z ^ 6 * RV6.qa (RV6.sig 5) (3 * Z)) + (-53747712 : ℝ) * (Z ^ 6 * RV6.qa (fun m => (m : ℝ) * RV6.sig 3 m) (3 * Z)) + ((2579890176 : ℝ) / 35) * (Z ^ 6 * RV6.qa (RV6.sig 5) (6 * Z))) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun Z hZ => ?_)
    simp only [psiS_integrand (mem_Ioi.mp hZ), J4, J6, one_mul]
    ring
  have g1 := integrableOn_qaS 3 4 (by norm_num) (by norm_num : (0 : ℝ) < 1)
  have g2 := integrableOn_qaN 1 4 (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 1)
  have g3 := integrableOn_qaS 3 4 (by norm_num) (by norm_num : (0 : ℝ) < 2)
  have g4 := integrableOn_qaN 1 4 (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 2)
  have g5 := integrableOn_qaS 3 4 (by norm_num) (by norm_num : (0 : ℝ) < 3)
  have g6 := integrableOn_qaN 1 4 (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 3)
  have g7 := integrableOn_qaS 3 4 (by norm_num) (by norm_num : (0 : ℝ) < 6)
  have g8 := integrableOn_f66
  have g9 := integrableOn_qaS 5 6 (by norm_num) (by norm_num : (0 : ℝ) < 1)
  have g10 := integrableOn_qaN 3 6 (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 1)
  have g11 := integrableOn_qaS 5 6 (by norm_num) (by norm_num : (0 : ℝ) < 2)
  have g12 := integrableOn_qaN 3 6 (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 2)
  have g13 := integrableOn_qaS 5 6 (by norm_num) (by norm_num : (0 : ℝ) < 3)
  have g14 := integrableOn_qaN 3 6 (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 3)
  have g15 := integrableOn_qaS 5 6 (by norm_num) (by norm_num : (0 : ℝ) < 6)
  have U1 := integrableOn_cmul g1 (7680 : ℝ)
  have U2 := integrableOn_add_cmul U1 g2 (-497664 : ℝ)
  have U3 := integrableOn_add_cmul U2 g3 (-98304 : ℝ)
  have U4 := integrableOn_add_cmul U3 g4 (3538944 : ℝ)
  have U5 := integrableOn_add_cmul U4 g5 (-622080 : ℝ)
  have U6 := integrableOn_add_cmul U5 g6 (8957952 : ℝ)
  have U7 := integrableOn_add_cmul U6 g7 (7962624 : ℝ)
  have U8 := integrableOn_add_cmul U7 g8 ((221184 : ℝ) / 7)
  have U9 := integrableOn_add_cmul U8 g9 ((-512 : ℝ) / 21)
  have U10 := integrableOn_add_cmul U9 g10 ((1779712 : ℝ) / 5)
  have U11 := integrableOn_add_cmul U10 g11 ((-2031616 : ℝ) / 21)
  have U12 := integrableOn_add_cmul U11 g12 ((-59572224 : ℝ) / 5)
  have U13 := integrableOn_add_cmul U12 g13 ((-1119744 : ℝ) / 35)
  have U14 := integrableOn_add_cmul U13 g14 (-53747712 : ℝ)
  rw [psiS_sixth_integral, hJ, integral_add_cmul U14 g15 ((2579890176 : ℝ) / 35),
    integral_add_cmul U13 g14 (-53747712 : ℝ),
    integral_add_cmul U12 g13 ((-1119744 : ℝ) / 35),
    integral_add_cmul U11 g12 ((-59572224 : ℝ) / 5),
    integral_add_cmul U10 g11 ((-2031616 : ℝ) / 21),
    integral_add_cmul U9 g10 ((1779712 : ℝ) / 5),
    integral_add_cmul U8 g9 ((-512 : ℝ) / 21),
    integral_add_cmul U7 g8 ((221184 : ℝ) / 7),
    integral_add_cmul U6 g7 (7962624 : ℝ),
    integral_add_cmul U5 g6 (8957952 : ℝ),
    integral_add_cmul U4 g5 (-622080 : ℝ),
    integral_add_cmul U3 g4 (3538944 : ℝ),
    integral_add_cmul U2 g3 (-98304 : ℝ),
    integral_add_cmul U1 g2 (-497664 : ℝ),
    integral_cmul_Ioi (fun Z => Z ^ 4 * RV6.qa (RV6.sig 3) (1 * Z)) (7680 : ℝ)]
  try beta_reduce
  rw [melS_3_4_1, melN_1_4_1, melS_3_4_2, melN_1_4_2, melS_3_4_3, melN_1_4_3, melS_3_4_6, mellin_f66, melS_5_6_1, melN_3_6_1, melS_5_6_2, melN_3_6_2, melS_5_6_3, melN_3_6_3, melS_5_6_6]

set_option maxHeartbeats 1000000 in
/-- **C3**: `Ψ̃_H(1/6) = (27648/(7π²)) Λ(f,7) - (19688/105) ζ(3)/π³ + 48 ζ(5)/π⁵ - (436/7) ζ(7)/π⁷`. -/
theorem psiH_sixth : PsiH (1 / 6) = 27648 / (7 * π ^ 2) * Lambda7 - 19688 / 105 * zr 3 / π ^ 3 + 48 * zr 5 / π ^ 5
    - 436 / 7 * zr 7 / π ^ 7 := by
  have hπ : π ≠ 0 := Real.pi_ne_zero
  unfold PsiH
  rw [psiS_sixth_eq, zr_two, zr_four, zr_six]
  field_simp
  ring

end Tower.C6
