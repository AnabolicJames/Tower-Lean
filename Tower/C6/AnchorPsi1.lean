import Mathlib
import Tower.C6.C3Mellin

/-!
# The anchor, Ψ-side step 1: `Π̃ = 4 Pq + 2 κ M + 2 κ M`

At `t = 1/3 - s` the letters of `Ψ^S` at `3t` are soft.  Every term of `Ψ^S` is a `PiT A B x y n` (or `PiT0`) with `n = A + B`, and
splitting each completed letter `H̃_K = 2 H_K + κ_K` gives

`PiT A B x y n = 4 Pq A B x y n + 2 κ_A(x) MK B y n + 2 κ_B(y) MK A x n`  (**`PiT_split`**, `PiT0_split` with `κ⁰` at level 1),

where `Pq A B x y n = ∫₀^∞ Z^n H_A(x, Z) H_B(y, Z) dZ` and `MK K x n = ∫₀^∞ Z^n H_K(x, Z) dZ = n!/(2π)^{n+1} ζ(n+1) T_{n+2-K}(x)`
(**`MK_even`**, **`MK_odd`**; `T = fC` for even `K`, `fS` for odd `K`).  The `κ M` part is explicit; `Pq` stays bounded as a point tends
to `1` (next wave).
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

/-- `Pq A B x y n = ∫₀^∞ Z^n H_A(x, Z) H_B(y, Z) dZ`. -/
noncomputable def Pq (A B : ℕ) (x y : ℝ) (n : ℕ) : ℝ := ∫ Z in Ioi (0 : ℝ), Z ^ n * (Hq A x Z * Hq B y Z)

/-- `MK K x n = ∫₀^∞ Z^n H_K(x, Z) dZ`. -/
noncomputable def MK (K : ℕ) (x : ℝ) (n : ℕ) : ℝ := ∫ Z in Ioi (0 : ℝ), Z ^ n * Hq K x Z

theorem PiF_split (A B : ℕ) (x y : ℝ) (n : ℕ) (Z : ℝ) :
    PiF A B x y n Z = 4 * (Z ^ n * (Hq A x Z * Hq B y Z)) + 2 * kap A x * (Z ^ n * Hq B y Z)
      + 2 * kap B y * (Z ^ n * Hq A x Z) := by
  unfold PiF Ht
  ring

theorem PiF0_split (A B : ℕ) (y : ℝ) (n : ℕ) (Z : ℝ) :
    PiF0 A B y n Z = 4 * (Z ^ n * (Hq A 0 Z * Hq B y Z)) + 2 * kap0 A * (Z ^ n * Hq B y Z)
      + 2 * kap B y * (Z ^ n * Hq A 0 Z) := by
  unfold PiF0 Ht0 Ht
  ring

theorem integrableOn_Pq (i j m : ℕ) {x y : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) (hy1 : y < 1) :
    IntegrableOn (fun Z => Z ^ (m + 2) * (Hq (i + 1) x Z * Hq (j + 1) y Z)) (Ioi 0) := by
  have h1 := integrableOn_PiF i j m hx0 hx1 hy0 hy1
  have h2 := integrableOn_powHq j (m + 2) (by omega) hy0 hy1
  have h3 := integrableOn_powHq i (m + 2) (by omega) hx0 hx1
  have h4 := Integrable.const_mul (Integrable.sub (Integrable.sub h1 (Integrable.const_mul h2 (2 * kap (i + 1) x)))
    (Integrable.const_mul h3 (2 * kap (j + 1) y))) (1 / 4)
  refine IntegrableOn.congr_fun h4 (fun Z _ => ?_) measurableSet_Ioi
  simp only [Pi.sub_apply, PiF_split]
  ring

/-- `Z^n H_K(0, Z)` is integrable for even `K` and `K + 1 ≤ n`. -/
theorem integrableOn_powHq0 {K : ℕ} (hK : Even K) (hK1 : 1 ≤ K) {n : ℕ} (hn : K + 1 ≤ n) :
    IntegrableOn (fun Z => Z ^ n * Hq K 0 Z) (Ioi 0) := by
  have h := integrableOn_qc0_dil (K - 1) 0 n (by omega) (by omega) one_pos
  refine IntegrableOn.congr_fun h (fun Z _ => ?_) measurableSet_Ioi
  simp only [one_mul, Hq_of_even hK]

theorem integrableOn_Pq0 (i j n : ℕ) (hi : Even (i + 1)) (hn : i + 3 ≤ n) {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    IntegrableOn (fun Z => Z ^ n * (Hq (i + 1) 0 Z * Hq (j + 1) y Z)) (Ioi 0) := by
  have h1 := integrableOn_PiF0 i j n hn hy0 hy1
  have h2 := integrableOn_powHq j n (by omega) hy0 hy1
  have h3 := integrableOn_powHq0 hi (by omega) (by omega : i + 1 + 1 ≤ n)
  have h4 := Integrable.const_mul (Integrable.sub (Integrable.sub h1 (Integrable.const_mul h2 (2 * kap0 (i + 1))))
    (Integrable.const_mul h3 (2 * kap (j + 1) y))) (1 / 4)
  refine IntegrableOn.congr_fun h4 (fun Z _ => ?_) measurableSet_Ioi
  simp only [Pi.sub_apply, PiF0_split]
  ring

/-- **`Π̃ = 4 Pq + 2 κ_A(x) M_B(y) + 2 κ_B(y) M_A(x)`.** -/
theorem PiT_split (i j m : ℕ) {x y : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) (hy1 : y < 1) :
    PiT (i + 1) (j + 1) x y (m + 2) = 4 * Pq (i + 1) (j + 1) x y (m + 2)
      + 2 * kap (i + 1) x * MK (j + 1) y (m + 2) + 2 * kap (j + 1) y * MK (i + 1) x (m + 2) := by
  have hP := integrableOn_Pq i j m hx0 hx1 hy0 hy1
  have hB := integrableOn_powHq j (m + 2) (by omega) hy0 hy1
  have hA := integrableOn_powHq i (m + 2) (by omega) hx0 hx1
  have e : PiT (i + 1) (j + 1) x y (m + 2) = ∫ Z in Ioi (0 : ℝ), (4 * (Z ^ (m + 2) * (Hq (i + 1) x Z * Hq (j + 1) y Z))
      + 2 * kap (i + 1) x * (Z ^ (m + 2) * Hq (j + 1) y Z) + 2 * kap (j + 1) y * (Z ^ (m + 2) * Hq (i + 1) x Z)) :=
    setIntegral_congr_fun measurableSet_Ioi (fun Z _ => PiF_split _ _ _ _ _ Z)
  have hP4 : IntegrableOn (fun Z => 4 * (Z ^ (m + 2) * (Hq (i + 1) x Z * Hq (j + 1) y Z))) (Ioi 0) := hP.const_mul 4
  have hB2 : IntegrableOn (fun Z => 2 * kap (i + 1) x * (Z ^ (m + 2) * Hq (j + 1) y Z)) (Ioi 0) := hB.const_mul _
  have hA2 : IntegrableOn (fun Z => 2 * kap (j + 1) y * (Z ^ (m + 2) * Hq (i + 1) x Z)) (Ioi 0) := hA.const_mul _
  have hPB : IntegrableOn (fun Z => 4 * (Z ^ (m + 2) * (Hq (i + 1) x Z * Hq (j + 1) y Z))
      + 2 * kap (i + 1) x * (Z ^ (m + 2) * Hq (j + 1) y Z)) (Ioi 0) := hP4.add hB2
  rw [e, integral_add hPB hA2, integral_add hP4 hB2, integral_const_mul, integral_const_mul, integral_const_mul]
  rfl

/-- **`Π̃₀ = 4 Pq(0, y) + 2 κ⁰_A M_B(y) + 2 κ_B(y) M_A(0)`.** -/
theorem PiT0_split (i j n : ℕ) (hi : Even (i + 1)) (hn : i + 3 ≤ n) {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    PiT0 (i + 1) (j + 1) y n = 4 * Pq (i + 1) (j + 1) 0 y n
      + 2 * kap0 (i + 1) * MK (j + 1) y n + 2 * kap (j + 1) y * MK (i + 1) 0 n := by
  have hP := integrableOn_Pq0 i j n hi hn hy0 hy1
  have hB := integrableOn_powHq j n (by omega) hy0 hy1
  have hA := integrableOn_powHq0 hi (by omega) (by omega : i + 1 + 1 ≤ n)
  have e : PiT0 (i + 1) (j + 1) y n = ∫ Z in Ioi (0 : ℝ), (4 * (Z ^ n * (Hq (i + 1) 0 Z * Hq (j + 1) y Z))
      + 2 * kap0 (i + 1) * (Z ^ n * Hq (j + 1) y Z) + 2 * kap (j + 1) y * (Z ^ n * Hq (i + 1) 0 Z)) :=
    setIntegral_congr_fun measurableSet_Ioi (fun Z _ => PiF0_split _ _ _ _ Z)
  have hP4 : IntegrableOn (fun Z => 4 * (Z ^ n * (Hq (i + 1) 0 Z * Hq (j + 1) y Z))) (Ioi 0) := hP.const_mul 4
  have hB2 : IntegrableOn (fun Z => 2 * kap0 (i + 1) * (Z ^ n * Hq (j + 1) y Z)) (Ioi 0) := hB.const_mul _
  have hA2 : IntegrableOn (fun Z => 2 * kap (j + 1) y * (Z ^ n * Hq (i + 1) 0 Z)) (Ioi 0) := hA.const_mul _
  have hPB : IntegrableOn (fun Z => 4 * (Z ^ n * (Hq (i + 1) 0 Z * Hq (j + 1) y Z))
      + 2 * kap0 (i + 1) * (Z ^ n * Hq (j + 1) y Z)) (Ioi 0) := hP4.add hB2
  rw [e, integral_add hPB hA2, integral_add hP4 hB2, integral_const_mul, integral_const_mul, integral_const_mul]
  rfl

/-- **`M_K(x) = n!/(2π)^{n+1} ζ(n+1) fC(n+2-K, x)`** for even `K`. -/
theorem MK_even {K : ℕ} (hK : Even K) (hK1 : 1 ≤ K) {n : ℕ} (hn : K + 1 ≤ n) (x : ℝ) :
    MK K x n = (n.factorial : ℝ) / (2 * π) ^ (n + 1) * zr (n + 1) * fC (n + 2 - K) x := by
  have h := mellin_qc (K - 1) 0 n (by omega) (by omega) x
  have e1 : n + 1 - 0 = n + 1 := rfl
  have e2 : n + 1 - (K - 1) = n + 2 - K := by omega
  rw [e1, e2] at h
  rw [← h]
  unfold MK
  refine setIntegral_congr_fun measurableSet_Ioi (fun Z _ => ?_)
  simp only [Hq_of_even hK]

/-- **`M_K(x) = n!/(2π)^{n+1} ζ(n+1) fS(n+2-K, x)`** for odd `K`. -/
theorem MK_odd {K : ℕ} (hK : ¬ Even K) (hK1 : 1 ≤ K) {n : ℕ} (hn : K + 1 ≤ n) (x : ℝ) :
    MK K x n = (n.factorial : ℝ) / (2 * π) ^ (n + 1) * zr (n + 1) * fS (n + 2 - K) x := by
  have h := mellin_qs (K - 1) 0 n (by omega) (by omega) x
  have e1 : n + 1 - 0 = n + 1 := rfl
  have e2 : n + 1 - (K - 1) = n + 2 - K := by omega
  rw [e1, e2] at h
  rw [← h]
  unfold MK
  refine setIntegral_congr_fun measurableSet_Ioi (fun Z _ => ?_)
  simp only [Hq, if_neg hK]

end Tower.C6
