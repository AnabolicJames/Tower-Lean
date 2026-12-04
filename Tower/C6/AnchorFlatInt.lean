import Mathlib
import Tower.C6.AnchorFlat
import Tower.C6.C3Mellin
import Tower.C6.AnchorPsiLim

/-!
# The anchor, Ψ-side constant step 3: `∫ AFlat` and the `Pq` part at `s = 0`

Written by `tools/gen_anchorflatint.py`.  `H_K(1, Z) = H_K(0, Z)` (**`Hq_one`**), so the soft points of `APqS 0` are level-1 points; an odd
letter there vanishes (**`Pq_odd_zero`**).  **`aflat_integral`**: `∫ AFlat` is the sum of the `PiT`, `PiT0`, `PiT00` of the kept terms;
**`aflat_value`**: its closed form from `aflat_integrand` and the Mellin transforms of `C3Mellin`; **`apqs_zero_eq`**:
`4·APqS 0 = ∫ AFlat - Σ 2c(κ̂M + κ̂M)` by the splits `PiT_split_gen`, `PiT0_split_gen`, `PiT00_split_gen`.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

theorem Hq_one (K : ℕ) (Z : ℝ) : Hq K 1 Z = Hq K 0 Z := by
  unfold Hq
  split_ifs
  · have h := qc_one_sub (K - 1) 0 0 Z
    rw [sub_zero] at h
    exact h
  · have h := qs_one_sub (K - 1) 0 0 Z
    rw [sub_zero, qs_zero] at h
    rw [h, qs_zero, neg_zero]

theorem Pq_one_right (A B : ℕ) (x : ℝ) (n : ℕ) : Pq A B x 1 n = Pq A B x 0 n := by
  unfold Pq
  simp only [Hq_one]

theorem Pq_one_left (A B : ℕ) (y : ℝ) (n : ℕ) : Pq A B 1 y n = Pq A B 0 y n := by
  unfold Pq
  simp only [Hq_one]

theorem Pq_swap (A B : ℕ) (x y : ℝ) (n : ℕ) : Pq A B x y n = Pq B A y x n := by
  unfold Pq
  refine setIntegral_congr_fun measurableSet_Ioi (fun Z _ => ?_)
  ring

theorem Pq_odd_zero (A B : ℕ) (hB : ¬ Even B) (x : ℝ) (n : ℕ) : Pq A B x 0 n = 0 := by
  unfold Pq
  have e : ∀ Z : ℝ, Z ^ n * (Hq A x Z * Hq B 0 Z) = 0 := fun Z => by
    rw [Hq_of_odd hB, qs_zero, mul_zero, mul_zero]
  simp only [e, integral_zero]

/-- `Z^n (H̃⁰_A H̃⁰_B - κ⁰_A κ⁰_B)`. -/
noncomputable def PiF00 (A B n : ℕ) (Z : ℝ) : ℝ := Z ^ n * (Ht0 A Z * Ht0 B Z - kap0 A * kap0 B)

noncomputable def PiT00 (A B n : ℕ) : ℝ := ∫ Z in Ioi (0 : ℝ), PiF00 A B n Z

theorem PiF00_split (A B n : ℕ) (Z : ℝ) :
    PiF00 A B n Z = 4 * (Z ^ n * (Hq A 0 Z * Hq B 0 Z)) + 2 * kap0 A * (Z ^ n * Hq B 0 Z)
      + 2 * kap0 B * (Z ^ n * Hq A 0 Z) := by
  unfold PiF00 Ht0
  ring

theorem integrableOn_PiF00 (i j n : ℕ) (hA : Even (i + 1)) (hB : Even (j + 1)) (hn : i + j + 2 ≤ n) (hA2 : i + 2 ≤ n)
    (hB2 : j + 2 ≤ n) : IntegrableOn (PiF00 (i + 1) (j + 1) n) (Ioi 0) := by
  have hP : IntegrableOn (fun Z => 4 * (Z ^ n * (Hq (i + 1) 0 Z * Hq (j + 1) 0 Z))) (Ioi 0) :=
    (integrableOn_Pq_all i j n hn 0 0).const_mul 4
  have h1 : IntegrableOn (fun Z => 2 * kap0 (i + 1) * (Z ^ n * Hq (j + 1) 0 Z)) (Ioi 0) :=
    (integrableOn_powHq0 hB (by omega) (by omega : j + 1 + 1 ≤ n)).const_mul _
  have h2 : IntegrableOn (fun Z => 2 * kap0 (j + 1) * (Z ^ n * Hq (i + 1) 0 Z)) (Ioi 0) :=
    (integrableOn_powHq0 hA (by omega) (by omega : i + 1 + 1 ≤ n)).const_mul _
  have h : IntegrableOn (fun Z => 4 * (Z ^ n * (Hq (i + 1) 0 Z * Hq (j + 1) 0 Z)) + 2 * kap0 (i + 1) * (Z ^ n * Hq (j + 1) 0 Z)
      + 2 * kap0 (j + 1) * (Z ^ n * Hq (i + 1) 0 Z)) (Ioi 0) := (hP.add h1).add h2
  refine IntegrableOn.congr_fun h (fun Z _ => ?_) measurableSet_Ioi
  rw [PiF00_split]

theorem PiT00_split (i j n : ℕ) (hA : Even (i + 1)) (hB : Even (j + 1)) (hn : i + j + 2 ≤ n) (hA2 : i + 2 ≤ n)
    (hB2 : j + 2 ≤ n) :
    PiT00 (i + 1) (j + 1) n = 4 * Pq (i + 1) (j + 1) 0 0 n + 2 * kap0 (i + 1) * MK (j + 1) 0 n
      + 2 * kap0 (j + 1) * MK (i + 1) 0 n := by
  have hP4 : IntegrableOn (fun Z => 4 * (Z ^ n * (Hq (i + 1) 0 Z * Hq (j + 1) 0 Z))) (Ioi 0) :=
    (integrableOn_Pq_all i j n hn 0 0).const_mul 4
  have h1 : IntegrableOn (fun Z => 2 * kap0 (i + 1) * (Z ^ n * Hq (j + 1) 0 Z)) (Ioi 0) :=
    (integrableOn_powHq0 hB (by omega) (by omega : j + 1 + 1 ≤ n)).const_mul _
  have h2 : IntegrableOn (fun Z => 2 * kap0 (j + 1) * (Z ^ n * Hq (i + 1) 0 Z)) (Ioi 0) :=
    (integrableOn_powHq0 hA (by omega) (by omega : i + 1 + 1 ≤ n)).const_mul _
  have hPB : IntegrableOn (fun Z => 4 * (Z ^ n * (Hq (i + 1) 0 Z * Hq (j + 1) 0 Z))
      + 2 * kap0 (i + 1) * (Z ^ n * Hq (j + 1) 0 Z)) (Ioi 0) := hP4.add h1
  have e : PiT00 (i + 1) (j + 1) n = ∫ Z in Ioi (0 : ℝ), (4 * (Z ^ n * (Hq (i + 1) 0 Z * Hq (j + 1) 0 Z))
      + 2 * kap0 (i + 1) * (Z ^ n * Hq (j + 1) 0 Z) + 2 * kap0 (j + 1) * (Z ^ n * Hq (i + 1) 0 Z)) :=
    setIntegral_congr_fun measurableSet_Ioi (fun Z _ => PiF00_split _ _ _ Z)
  rw [e, integral_add hPB h2, integral_add hP4 h1, integral_const_mul, integral_const_mul, integral_const_mul]
  rfl

theorem PiT00_split_gen (A B n : ℕ) (hA : Even A) (hB : Even B) (hA1 : 1 ≤ A) (hB1 : 1 ≤ B) (hn : A + B ≤ n)
    (hA2 : A + 1 ≤ n) (hB2 : B + 1 ≤ n) :
    PiT00 A B n = 4 * Pq A B 0 0 n + 2 * kap0 A * MK B 0 n + 2 * kap0 B * MK A 0 n := by
  obtain ⟨i, rfl⟩ : ∃ i, A = i + 1 := ⟨A - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, B = j + 1 := ⟨B - 1, by omega⟩
  exact PiT00_split i j n hA hB (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
/-- **`∫ AFlat` as the sum of the `PiT`, `PiT0`, `PiT00` of the kept terms.** -/
theorem aflat_integral : ∫ Z in Ioi (0 : ℝ), AFlat Z = (110592 : ℝ) * PiT 1 3 (1 / 3) (1 / 3) 4 + (-331776 : ℝ) * PiT 1 3 (1 / 3) (2 / 3) 4 + (-110592 : ℝ) * PiT 1 3 (2 / 3) (1 / 3) 4 + (-294912 : ℝ) * PiT0 2 2 (1 / 3) 4 + (18432 : ℝ) * PiT0 2 2 (2 / 3) 4 + (184320 : ℝ) * PiT 2 2 (1 / 3) (1 / 3) 4 + (-147456 : ℝ) * PiT 2 2 (1 / 3) (2 / 3) 4 + (73728 : ℝ) * PiT0 2 2 (1 / 3) 4 + (-9216 : ℝ) * PiT 2 2 (2 / 3) (2 / 3) 4 + (-516096 : ℝ) * PiT0 2 2 (2 / 3) 4 + (221184 : ℝ) * PiT 1 5 (1 / 3) (2 / 3) 6 + (12288 : ℝ) * PiT0 2 4 (1 / 3) 6 + (24576 : ℝ) * PiT0 2 4 (2 / 3) 6 + (10240 : ℝ) * PiT00 2 4 6 + (294912 : ℝ) * PiT0 4 2 (1 / 3) 6 + (110592 : ℝ) * PiT 2 4 (1 / 3) (2 / 3) 6 + (36864 : ℝ) * PiT0 4 2 (1 / 3) 6 + (184320 : ℝ) * PiT0 4 2 (2 / 3) 6 + (700416 : ℝ) * PiT0 4 2 (2 / 3) 6 + (-4096 : ℝ) * PiT00 4 2 6 + (-12288 : ℝ) * PiT0 2 4 (1 / 3) 6 + (749568 : ℝ) * PiT0 2 4 (2 / 3) 6 + ((-14336 : ℝ) / 5) * PiT00 2 4 6 + (-55296 : ℝ) * PiT 3 3 (1 / 3) (1 / 3) 6 + (110592 : ℝ) * PiT 3 3 (1 / 3) (2 / 3) 6 + (-27648 : ℝ) * PiT 3 3 (2 / 3) (2 / 3) 6 := by
  have hF1 : IntegrableOn (PiF 1 3 (1 / 3) (1 / 3) 4) (Ioi 0) :=
    integrableOn_PiF 0 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hF2 : IntegrableOn (PiF 1 3 (1 / 3) (2 / 3) 4) (Ioi 0) :=
    integrableOn_PiF 0 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hF3 : IntegrableOn (PiF 1 3 (2 / 3) (1 / 3) 4) (Ioi 0) :=
    integrableOn_PiF 0 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hF4 : IntegrableOn (PiF0 2 2 (1 / 3) 4) (Ioi 0) :=
    integrableOn_PiF0 1 1 4 (by norm_num) (by norm_num) (by norm_num)
  have hF5 : IntegrableOn (PiF0 2 2 (2 / 3) 4) (Ioi 0) :=
    integrableOn_PiF0 1 1 4 (by norm_num) (by norm_num) (by norm_num)
  have hF6 : IntegrableOn (PiF 2 2 (1 / 3) (1 / 3) 4) (Ioi 0) :=
    integrableOn_PiF 1 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hF7 : IntegrableOn (PiF 2 2 (1 / 3) (2 / 3) 4) (Ioi 0) :=
    integrableOn_PiF 1 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hF8 : IntegrableOn (PiF0 2 2 (1 / 3) 4) (Ioi 0) :=
    integrableOn_PiF0 1 1 4 (by norm_num) (by norm_num) (by norm_num)
  have hF9 : IntegrableOn (PiF 2 2 (2 / 3) (2 / 3) 4) (Ioi 0) :=
    integrableOn_PiF 1 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hF10 : IntegrableOn (PiF0 2 2 (2 / 3) 4) (Ioi 0) :=
    integrableOn_PiF0 1 1 4 (by norm_num) (by norm_num) (by norm_num)
  have hF11 : IntegrableOn (PiF 1 5 (1 / 3) (2 / 3) 6) (Ioi 0) :=
    integrableOn_PiF 0 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hF12 : IntegrableOn (PiF0 2 4 (1 / 3) 6) (Ioi 0) :=
    integrableOn_PiF0 1 3 6 (by norm_num) (by norm_num) (by norm_num)
  have hF13 : IntegrableOn (PiF0 2 4 (2 / 3) 6) (Ioi 0) :=
    integrableOn_PiF0 1 3 6 (by norm_num) (by norm_num) (by norm_num)
  have hF14 : IntegrableOn (fun Z => Z ^ 6 * (Ht0 2 Z * Ht0 4 Z - kap0 2 * kap0 4)) (Ioi 0) :=
    integrableOn_PiF00 1 3 6 (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
  have hF15 : IntegrableOn (PiF0 4 2 (1 / 3) 6) (Ioi 0) :=
    integrableOn_PiF0 3 1 6 (by norm_num) (by norm_num) (by norm_num)
  have hF16 : IntegrableOn (PiF 2 4 (1 / 3) (2 / 3) 6) (Ioi 0) :=
    integrableOn_PiF 1 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hF17 : IntegrableOn (PiF0 4 2 (1 / 3) 6) (Ioi 0) :=
    integrableOn_PiF0 3 1 6 (by norm_num) (by norm_num) (by norm_num)
  have hF18 : IntegrableOn (PiF0 4 2 (2 / 3) 6) (Ioi 0) :=
    integrableOn_PiF0 3 1 6 (by norm_num) (by norm_num) (by norm_num)
  have hF19 : IntegrableOn (PiF0 4 2 (2 / 3) 6) (Ioi 0) :=
    integrableOn_PiF0 3 1 6 (by norm_num) (by norm_num) (by norm_num)
  have hF20 : IntegrableOn (fun Z => Z ^ 6 * (Ht0 4 Z * Ht0 2 Z - kap0 4 * kap0 2)) (Ioi 0) :=
    integrableOn_PiF00 3 1 6 (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
  have hF21 : IntegrableOn (PiF0 2 4 (1 / 3) 6) (Ioi 0) :=
    integrableOn_PiF0 1 3 6 (by norm_num) (by norm_num) (by norm_num)
  have hF22 : IntegrableOn (PiF0 2 4 (2 / 3) 6) (Ioi 0) :=
    integrableOn_PiF0 1 3 6 (by norm_num) (by norm_num) (by norm_num)
  have hF23 : IntegrableOn (fun Z => Z ^ 6 * (Ht0 2 Z * Ht0 4 Z - kap0 2 * kap0 4)) (Ioi 0) :=
    integrableOn_PiF00 1 3 6 (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
  have hF24 : IntegrableOn (PiF 3 3 (1 / 3) (1 / 3) 6) (Ioi 0) :=
    integrableOn_PiF 2 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hF25 : IntegrableOn (PiF 3 3 (1 / 3) (2 / 3) 6) (Ioi 0) :=
    integrableOn_PiF 2 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hF26 : IntegrableOn (PiF 3 3 (2 / 3) (2 / 3) 6) (Ioi 0) :=
    integrableOn_PiF 2 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have T1 := integrableOn_cmul hF1 (110592 : ℝ)
  have T2 := integrableOn_add_cmul T1 hF2 (-331776 : ℝ)
  have T3 := integrableOn_add_cmul T2 hF3 (-110592 : ℝ)
  have T4 := integrableOn_add_cmul T3 hF4 (-294912 : ℝ)
  have T5 := integrableOn_add_cmul T4 hF5 (18432 : ℝ)
  have T6 := integrableOn_add_cmul T5 hF6 (184320 : ℝ)
  have T7 := integrableOn_add_cmul T6 hF7 (-147456 : ℝ)
  have T8 := integrableOn_add_cmul T7 hF8 (73728 : ℝ)
  have T9 := integrableOn_add_cmul T8 hF9 (-9216 : ℝ)
  have T10 := integrableOn_add_cmul T9 hF10 (-516096 : ℝ)
  have T11 := integrableOn_add_cmul T10 hF11 (221184 : ℝ)
  have T12 := integrableOn_add_cmul T11 hF12 (12288 : ℝ)
  have T13 := integrableOn_add_cmul T12 hF13 (24576 : ℝ)
  have T14 := integrableOn_add_cmul T13 hF14 (10240 : ℝ)
  have T15 := integrableOn_add_cmul T14 hF15 (294912 : ℝ)
  have T16 := integrableOn_add_cmul T15 hF16 (110592 : ℝ)
  have T17 := integrableOn_add_cmul T16 hF17 (36864 : ℝ)
  have T18 := integrableOn_add_cmul T17 hF18 (184320 : ℝ)
  have T19 := integrableOn_add_cmul T18 hF19 (700416 : ℝ)
  have T20 := integrableOn_add_cmul T19 hF20 (-4096 : ℝ)
  have T21 := integrableOn_add_cmul T20 hF21 (-12288 : ℝ)
  have T22 := integrableOn_add_cmul T21 hF22 (749568 : ℝ)
  have T23 := integrableOn_add_cmul T22 hF23 ((-14336 : ℝ) / 5)
  have T24 := integrableOn_add_cmul T23 hF24 (-55296 : ℝ)
  have T25 := integrableOn_add_cmul T24 hF25 (110592 : ℝ)
  unfold AFlat
  rw [integral_add_cmul T25 hF26 (-27648 : ℝ),
    integral_add_cmul T24 hF25 (110592 : ℝ),
    integral_add_cmul T23 hF24 (-55296 : ℝ),
    integral_add_cmul T22 hF23 ((-14336 : ℝ) / 5),
    integral_add_cmul T21 hF22 (749568 : ℝ),
    integral_add_cmul T20 hF21 (-12288 : ℝ),
    integral_add_cmul T19 hF20 (-4096 : ℝ),
    integral_add_cmul T18 hF19 (700416 : ℝ),
    integral_add_cmul T17 hF18 (184320 : ℝ),
    integral_add_cmul T16 hF17 (36864 : ℝ),
    integral_add_cmul T15 hF16 (110592 : ℝ),
    integral_add_cmul T14 hF15 (294912 : ℝ),
    integral_add_cmul T13 hF14 (10240 : ℝ),
    integral_add_cmul T12 hF13 (24576 : ℝ),
    integral_add_cmul T11 hF12 (12288 : ℝ),
    integral_add_cmul T10 hF11 (221184 : ℝ),
    integral_add_cmul T9 hF10 (-516096 : ℝ),
    integral_add_cmul T8 hF9 (-9216 : ℝ),
    integral_add_cmul T7 hF8 (73728 : ℝ),
    integral_add_cmul T6 hF7 (-147456 : ℝ),
    integral_add_cmul T5 hF6 (184320 : ℝ),
    integral_add_cmul T4 hF5 (18432 : ℝ),
    integral_add_cmul T3 hF4 (-294912 : ℝ),
    integral_add_cmul T2 hF3 (-110592 : ℝ),
    integral_add_cmul T1 hF2 (-331776 : ℝ),
    integral_cmul_Ioi (PiF 1 3 (1 / 3) (1 / 3) 4) (110592 : ℝ)]
  unfold PiT PiT0 PiT00 PiF00
  try rfl

set_option maxHeartbeats 4000000 in
/-- **`∫ AFlat` in closed form.** -/
theorem aflat_value : ∫ Z in Ioi (0 : ℝ), AFlat Z = (142848 : ℝ) * (((3 : ℝ) / 4) / π ^ 5 * zr 5 * zr 2) + (387072 : ℝ) * (((3 : ℝ) / 4) / π ^ 5 * zr 4 * zr 3) + (-11570688 : ℝ) * (((1 : ℝ) / 324) / π ^ 5 * zr 5 * zr 2) + (8957952 : ℝ) * (((1 : ℝ) / 324) / π ^ 5 * zr 4 * zr 3) + ((-1376768 : ℝ) / 25) * (((45 : ℝ) / 8) / π ^ 7 * zr 7 * zr 2) + ((-1943552 : ℝ) / 5) * (((45 : ℝ) / 8) / π ^ 7 * zr 6 * zr 3) + ((204913152 : ℝ) / 5) * (((5 : ℝ) / 1944) / π ^ 7 * zr 7 * zr 2) + (-53747712 : ℝ) * (((5 : ℝ) / 1944) / π ^ 7 * zr 6 * zr 3) := by
  have hJ : ∫ Z in Ioi (0 : ℝ), AFlat Z = ∫ Z in Ioi (0 : ℝ), ((142848 : ℝ) * (Z ^ 4 * RV6.qa (RV6.sig 3) (1 * Z)) + (387072 : ℝ) * (Z ^ 4 * RV6.qa (fun m => (m : ℝ) * RV6.sig 1 m) (1 * Z)) + (-11570688 : ℝ) * (Z ^ 4 * RV6.qa (RV6.sig 3) (3 * Z)) + (8957952 : ℝ) * (Z ^ 4 * RV6.qa (fun m => (m : ℝ) * RV6.sig 1 m) (3 * Z)) + ((-1376768 : ℝ) / 25) * (Z ^ 6 * RV6.qa (RV6.sig 5) (1 * Z)) + ((-1943552 : ℝ) / 5) * (Z ^ 6 * RV6.qa (fun m => (m : ℝ) * RV6.sig 3 m) (1 * Z)) + ((204913152 : ℝ) / 5) * (Z ^ 6 * RV6.qa (RV6.sig 5) (3 * Z)) + (-53747712 : ℝ) * (Z ^ 6 * RV6.qa (fun m => (m : ℝ) * RV6.sig 3 m) (3 * Z))) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun Z hZ => ?_)
    simp only [aflat_integrand (mem_Ioi.mp hZ), JA4, JA6, one_mul]
    ring
  have g1 := integrableOn_qaS 3 4 (by norm_num) (by norm_num : (0 : ℝ) < 1)
  have g2 := integrableOn_qaN 1 4 (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 1)
  have g3 := integrableOn_qaS 3 4 (by norm_num) (by norm_num : (0 : ℝ) < 3)
  have g4 := integrableOn_qaN 1 4 (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 3)
  have g5 := integrableOn_qaS 5 6 (by norm_num) (by norm_num : (0 : ℝ) < 1)
  have g6 := integrableOn_qaN 3 6 (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 1)
  have g7 := integrableOn_qaS 5 6 (by norm_num) (by norm_num : (0 : ℝ) < 3)
  have g8 := integrableOn_qaN 3 6 (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 3)
  have U1 := integrableOn_cmul g1 (142848 : ℝ)
  have U2 := integrableOn_add_cmul U1 g2 (387072 : ℝ)
  have U3 := integrableOn_add_cmul U2 g3 (-11570688 : ℝ)
  have U4 := integrableOn_add_cmul U3 g4 (8957952 : ℝ)
  have U5 := integrableOn_add_cmul U4 g5 ((-1376768 : ℝ) / 25)
  have U6 := integrableOn_add_cmul U5 g6 ((-1943552 : ℝ) / 5)
  have U7 := integrableOn_add_cmul U6 g7 ((204913152 : ℝ) / 5)
  rw [hJ, integral_add_cmul U7 g8 (-53747712 : ℝ),
    integral_add_cmul U6 g7 ((204913152 : ℝ) / 5),
    integral_add_cmul U5 g6 ((-1943552 : ℝ) / 5),
    integral_add_cmul U4 g5 ((-1376768 : ℝ) / 25),
    integral_add_cmul U3 g4 (8957952 : ℝ),
    integral_add_cmul U2 g3 (-11570688 : ℝ),
    integral_add_cmul U1 g2 (387072 : ℝ),
    integral_cmul_Ioi (fun Z => Z ^ 4 * RV6.qa (RV6.sig 3) (1 * Z)) (142848 : ℝ)]
  try beta_reduce
  rw [melS_3_4_1, melN_1_4_1, melS_3_4_3, melN_1_4_3, melS_5_6_1, melN_3_6_1, melS_5_6_3, melN_3_6_3]

set_option maxHeartbeats 4000000 in
/-- **The `Pq` part at `s = 0`**: `4·APqS 0 = ∫ AFlat - Σ 2c(κ̂M + κ̂M)`. -/
theorem apqs_zero_eq : 4 * APqS 0 = (∫ Z in Ioi (0 : ℝ), AFlat Z) - ((110592 : ℝ) * (2 * kap 1 (1 / 3) * MK 3 (1 / 3) 4 + 2 * kap 3 (1 / 3) * MK 1 (1 / 3) 4) + (-331776 : ℝ) * (2 * kap 1 (1 / 3) * MK 3 (2 / 3) 4 + 2 * kap 3 (2 / 3) * MK 1 (1 / 3) 4) + (-110592 : ℝ) * (2 * kap 1 (2 / 3) * MK 3 (1 / 3) 4 + 2 * kap 3 (1 / 3) * MK 1 (2 / 3) 4) + (-294912 : ℝ) * (2 * kap0 2 * MK 2 (1 / 3) 4 + 2 * kap 2 (1 / 3) * MK 2 0 4) + (18432 : ℝ) * (2 * kap0 2 * MK 2 (2 / 3) 4 + 2 * kap 2 (2 / 3) * MK 2 0 4) + (184320 : ℝ) * (2 * kap 2 (1 / 3) * MK 2 (1 / 3) 4 + 2 * kap 2 (1 / 3) * MK 2 (1 / 3) 4) + (-147456 : ℝ) * (2 * kap 2 (1 / 3) * MK 2 (2 / 3) 4 + 2 * kap 2 (2 / 3) * MK 2 (1 / 3) 4) + (73728 : ℝ) * (2 * kap0 2 * MK 2 (1 / 3) 4 + 2 * kap 2 (1 / 3) * MK 2 0 4) + (-9216 : ℝ) * (2 * kap 2 (2 / 3) * MK 2 (2 / 3) 4 + 2 * kap 2 (2 / 3) * MK 2 (2 / 3) 4) + (-516096 : ℝ) * (2 * kap0 2 * MK 2 (2 / 3) 4 + 2 * kap 2 (2 / 3) * MK 2 0 4) + (221184 : ℝ) * (2 * kap 1 (1 / 3) * MK 5 (2 / 3) 6 + 2 * kap 5 (2 / 3) * MK 1 (1 / 3) 6) + (12288 : ℝ) * (2 * kap0 2 * MK 4 (1 / 3) 6 + 2 * kap 4 (1 / 3) * MK 2 0 6) + (24576 : ℝ) * (2 * kap0 2 * MK 4 (2 / 3) 6 + 2 * kap 4 (2 / 3) * MK 2 0 6) + (10240 : ℝ) * (2 * kap0 2 * MK 4 0 6 + 2 * kap0 4 * MK 2 0 6) + (294912 : ℝ) * (2 * kap0 4 * MK 2 (1 / 3) 6 + 2 * kap 2 (1 / 3) * MK 4 0 6) + (110592 : ℝ) * (2 * kap 2 (1 / 3) * MK 4 (2 / 3) 6 + 2 * kap 4 (2 / 3) * MK 2 (1 / 3) 6) + (36864 : ℝ) * (2 * kap0 4 * MK 2 (1 / 3) 6 + 2 * kap 2 (1 / 3) * MK 4 0 6) + (184320 : ℝ) * (2 * kap0 4 * MK 2 (2 / 3) 6 + 2 * kap 2 (2 / 3) * MK 4 0 6) + (700416 : ℝ) * (2 * kap0 4 * MK 2 (2 / 3) 6 + 2 * kap 2 (2 / 3) * MK 4 0 6) + (-4096 : ℝ) * (2 * kap0 4 * MK 2 0 6 + 2 * kap0 2 * MK 4 0 6) + (-12288 : ℝ) * (2 * kap0 2 * MK 4 (1 / 3) 6 + 2 * kap 4 (1 / 3) * MK 2 0 6) + (749568 : ℝ) * (2 * kap0 2 * MK 4 (2 / 3) 6 + 2 * kap 4 (2 / 3) * MK 2 0 6) + ((-14336 : ℝ) / 5) * (2 * kap0 2 * MK 4 0 6 + 2 * kap0 4 * MK 2 0 6) + (-55296 : ℝ) * (2 * kap 3 (1 / 3) * MK 3 (1 / 3) 6 + 2 * kap 3 (1 / 3) * MK 3 (1 / 3) 6) + (110592 : ℝ) * (2 * kap 3 (1 / 3) * MK 3 (2 / 3) 6 + 2 * kap 3 (2 / 3) * MK 3 (1 / 3) 6) + (-27648 : ℝ) * (2 * kap 3 (2 / 3) * MK 3 (2 / 3) 6 + 2 * kap 3 (2 / 3) * MK 3 (2 / 3) 6)) := by
  rw [aflat_integral]
  unfold APqS
  simp only [show (1 : ℝ) * (1 / 3 - 0) = 1 / 3 by norm_num, show (2 : ℝ) * (1 / 3 - 0) = 2 / 3 by norm_num,
    show (1 : ℝ) - 3 * 0 = 1 by norm_num, Pq_one_right, Pq_one_left]
  rw [PiT_split_gen 1 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)]
  rw [PiT_split_gen 1 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num : (2 / 3 : ℝ) < 1)]
  rw [PiT_split_gen 1 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num : (2 / 3 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)]
  rw [PiT0_split_gen 2 2 4 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)]
  rw [PiT0_split_gen 2 2 4 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num : (2 / 3 : ℝ) < 1)]
  rw [PiT_split_gen 2 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)]
  rw [PiT_split_gen 2 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num : (2 / 3 : ℝ) < 1)]
  rw [PiT_split_gen 2 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num : (2 / 3 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num : (2 / 3 : ℝ) < 1)]
  rw [PiT_split_gen 1 5 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num : (2 / 3 : ℝ) < 1)]
  rw [PiT0_split_gen 2 4 6 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)]
  rw [PiT0_split_gen 2 4 6 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num : (2 / 3 : ℝ) < 1)]
  rw [PiT00_split_gen 2 4 6 (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  rw [PiT0_split_gen 4 2 6 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)]
  rw [PiT_split_gen 2 4 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num : (2 / 3 : ℝ) < 1)]
  rw [PiT0_split_gen 4 2 6 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num : (2 / 3 : ℝ) < 1)]
  rw [PiT00_split_gen 4 2 6 (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  rw [PiT_split_gen 3 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)]
  rw [PiT_split_gen 3 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num : (2 / 3 : ℝ) < 1)]
  rw [PiT_split_gen 3 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num : (2 / 3 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num : (2 / 3 : ℝ) < 1)]
  rw [Pq_swap 2 2 (1 / 3) 0 4]
  rw [Pq_swap 2 2 (2 / 3) 0 4]
  rw [Pq_swap 2 4 (1 / 3) 0 6]
  rw [Pq_swap 2 4 (2 / 3) 0 6]
  rw [Pq_odd_zero 1 3 (by decide) (1 / 3) 4]
  rw [Pq_odd_zero 1 3 (by decide) (2 / 3) 4]
  rw [Pq_swap 1 3 0 (1 / 3) 4, Pq_odd_zero 3 1 (by decide) (1 / 3) 4]
  rw [Pq_swap 1 3 0 (2 / 3) 4, Pq_odd_zero 3 1 (by decide) (2 / 3) 4]
  rw [Pq_odd_zero 1 5 (by decide) (1 / 3) 6]
  rw [Pq_odd_zero 1 5 (by decide) (2 / 3) 6]
  rw [Pq_swap 1 5 0 (2 / 3) 6, Pq_odd_zero 5 1 (by decide) (2 / 3) 6]
  rw [Pq_odd_zero 3 3 (by decide) (1 / 3) 6]
  rw [Pq_odd_zero 3 3 (by decide) (2 / 3) 6]
  rw [Pq_odd_zero 3 3 (by decide) 0 6]
  ring

end Tower.C6
