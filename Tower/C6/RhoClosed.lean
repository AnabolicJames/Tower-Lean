import Mathlib
import Tower.C6.WordClosed

/-!
# The Gram rung, step 16 (part 2): the single-letter part and `ρ̃` in closed form

With `sw_closed_i` (`WordClosed.lean`), the single-letter part `Single = Σ e_i sw_i` of `f_L'` (`WordSplit.lean`) is a combination of
the correction terms and the `T3` terms.  The `fS(2, t)` and `fS(2, 2t)` parts cancel, word 1 (`-(1/2π) ∫ Z H_1(3t)`, `IH_1_1`) cancels
the `T3` part of word 2, and the rest is `-(8064/35) fS(2, 3t)/π²` plus the two log-type Mellin integrals
`Mlg2 x = ∫ Z H_2(x, Z)` and `Mlg4 x = ∫ Z³ H_4(x, Z)` (**`Single_closed`**).  With the Fay columns (`Ifay3_eq`, `Ifay5_eq`, `zr_six`):

  **`rhoT_closed`**: on `(0, 1/3)`,
  `ρ̃(t) = (13824/(5π)) (3t - 1/2) Mlg2(3t) + (27648/π) (3t - 1) Mlg4(3t) + (50688/35) fS(2, 2t)/π² + (42624/35) fS(2, 3t)/π²`.

(`Mlg2 x = ζ(2)/(2π)² (-log(2 sin πx))` and `Mlg4 = Mlg2/10`; these are the next step.)
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

/-- `ζ(6) = π⁶/945`. -/
theorem zr_six : zr 6 = π ^ 6 / 945 := by
  have hb6 : (bernoulli 6 : ℝ) = 1 / 42 := by
    have h := bernoulli_six_div
    rw [div_eq_iff (by norm_num)] at h
    rw [h]
    norm_num
  have h := hasSum_zeta_nat (k := 3) (by norm_num)
  have f6 : ((6 : ℕ).factorial : ℝ) = 720 := by norm_num [Nat.factorial]
  have hv : (-1 : ℝ) ^ (3 + 1) * (2 : ℝ) ^ (2 * 3 - 1) * π ^ (2 * 3) * (bernoulli (2 * 3) : ℝ) / ((2 * 3).factorial : ℝ)
      = π ^ 6 / 945 := by
    rw [show (2 * 3 : ℕ) = 6 from rfl, show (6 - 1 : ℕ) = 5 from rfl, hb6, f6]
    ring1
  have e1 : ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (2 * 3) = π ^ 6 / 945 := h.tsum_eq.trans hv
  have e : ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (2 * 3)
      = (1 : ℝ) / ((0 : ℕ) : ℝ) ^ (2 * 3) + ∑' n : ℕ, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ (2 * 3) :=
    h.summable.tsum_eq_zero_add
  have h0 : (1 : ℝ) / ((0 : ℕ) : ℝ) ^ (2 * 3) = 0 := by simp
  rw [e1, h0, zero_add] at e
  push_cast at e
  unfold zr
  exact e.symm

/-- `∫₀^∞ Z H_1(x, Z) dZ = fS(2, x)/24`. -/
theorem IH_1_1 {x : ℝ} : ∫ Z in Ioi (0 : ℝ), Z ^ 1 * Hq 1 x Z = fS 2 x / 24 := by
  rw [mellin_Hq_odd (L := 1) (n := 1) (k := 2) (by decide) (by norm_num) (by norm_num) (by norm_num),
    show (1 + 1 : ℕ) = 2 from rfl, zr_two]
  have hf : ((Nat.factorial 1 : ℕ) : ℝ) = 1 := by norm_num [Nat.factorial]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [hf]
  first | (field_simp; done) | (field_simp; ring1)

/-- The log-type Mellin integral `∫₀^∞ Z H_2(x, Z) dZ`. -/
noncomputable def Mlg2 (x : ℝ) : ℝ := ∫ Z in Ioi (0 : ℝ), Z ^ 1 * Hq 2 x Z

/-- The log-type Mellin integral `∫₀^∞ Z³ H_4(x, Z) dZ`. -/
noncomputable def Mlg4 (x : ℝ) : ℝ := ∫ Z in Ioi (0 : ℝ), Z ^ 3 * Hq 4 x Z

theorem bernoulli_two_real : (bernoulli 2 : ℝ) = 1 / 6 := by
  have h := bernoulli_two_div
  rw [div_eq_iff (by norm_num)] at h
  rw [h]
  norm_num

theorem bernoulli_four_real : (bernoulli 4 : ℝ) = -1 / 30 := by
  have h := bernoulli_four_div
  rw [div_eq_iff (by norm_num)] at h
  rw [h]
  norm_num

theorem bernoulli_six_real : (bernoulli 6 : ℝ) = 1 / 42 := by
  have h := bernoulli_six_div
  rw [div_eq_iff (by norm_num)] at h
  rw [h]
  norm_num

set_option maxHeartbeats 1600000 in
/-- **The single-letter part in closed form** on `(0, 1/3)`. -/
theorem Single_closed {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    Single t = 13824 / (5 * π) * (3 * t - 1 / 2) * Mlg2 (3 * t) + 27648 / π * (3 * t - 1) * Mlg4 (3 * t)
      - 8064 / 35 * fS 2 (3 * t) / π ^ 2 := by
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have h1 := IH_1_1 (x := 3 * t)
  unfold Single
  rw [sw_closed_1 ht0 ht1, sw_closed_2 ht0 ht1, sw_closed_3 ht0 ht1, sw_closed_4 ht0 ht1, sw_closed_5 ht0 ht1, sw_closed_6 ht0 ht1, sw_closed_7 ht0 ht1, sw_closed_8 ht0 ht1, sw_closed_9 ht0 ht1, sw_closed_10 ht0 ht1, sw_closed_11 ht0 ht1, sw_closed_12 ht0 ht1, sw_closed_13 ht0 ht1, sw_closed_14 ht0 ht1, sw_closed_15 ht0 ht1, sw_closed_16 ht0 ht1, sw_closed_17 ht0 ht1, sw_closed_18 ht0 ht1, sw_closed_19 ht0 ht1, sw_closed_20 ht0 ht1, sw_closed_21 ht0 ht1, sw_closed_22 ht0 ht1, sw_closed_23 ht0 ht1, sw_closed_24 ht0 ht1, sw_closed_25 ht0 ht1, sw_closed_26 ht0 ht1, sw_closed_27 ht0 ht1, sw_closed_28 ht0 ht1, sw_closed_29 ht0 ht1, sw_closed_30 ht0 ht1, sw_closed_31 ht0 ht1, sw_closed_32 ht0 ht1, sw_closed_33 ht0 ht1, sw_closed_34 ht0 ht1, sw_closed_35 ht0 ht1, sw_closed_36 ht0 ht1, sw_closed_37 ht0 ht1]
  unfold Rw1 Rw2 Rw3 Rw4 Rw5 Rw6 Rw7 Rw8 Rw9 Rw10 Rw11 Rw12 Rw13 Rw14 Rw15 Rw16 Rw17 Rw18 Rw19 Rw20 Rw21 Rw22 Rw23 Rw24 Rw25 Rw26 Rw27 Rw28 Rw29 Rw30 Rw31 Rw32 Rw33 Rw34 Rw35 Rw36 Rw37 Mlg2 Mlg4
  rw [h1, bernoulli_two_real, bernoulli_four_real, bernoulli_six_real]
  push_cast
  first | ring1 | (field_simp; ring1)

set_option maxHeartbeats 1600000 in
/-- **`ρ̃` in closed form** on `(0, 1/3)`. -/
theorem rhoT_closed {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    rhoT t = 13824 / (5 * π) * (3 * t - 1 / 2) * Mlg2 (3 * t) + 27648 / π * (3 * t - 1) * Mlg4 (3 * t)
      + 50688 / 35 * fS 2 (2 * t) / π ^ 2 + 42624 / 35 * fS 2 (3 * t) / π ^ 2 := by
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have f4 : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
  have f6 : ((6 : ℕ).factorial : ℝ) = 720 := by norm_num [Nat.factorial]
  unfold rhoT
  rw [Single_closed ht0 ht1, Ifay3_eq, Ifay5_eq, zr_four, zr_six, f4, f6]
  first | (field_simp; done) | (field_simp; ring1) | ring1

end Tower.C6
