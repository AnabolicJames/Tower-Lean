import Mathlib
import Tower.C6.C3Ring
import Tower.C6.LetterSixZero
import Tower.RV6.AxisEv

/-!
# The Gram rung, C3 step 5a: the ring identities of `C3Ring.lean` on the axis

Written by `tools/gen_c3axis.py`.  The value of a power series at `q = e^{-2πy}` (`evA` of `AxisEv.lean`) is defined when the
coefficients are absolutely summable against `e^{-2πny}` (`AbsS`), so evaluation is carried as the relation **`Ev y F a`**:
`AbsS F ∧ evA F y = a`, closed under sums, products and constant multiples (`Ev.add`, `Ev.mul`, `Ev.sub`, `Ev.cmul`, `Ev.of_cmul`).

The atoms: `E₂(q^d) = 1 - 24 Σ σ₁(n) e^{-2πndy}`, `E₄(q^d)`, and `E₆(q^d) = 1 - 504 Σ σ₅(n) e^{-2πndy}` (**`wE_eq`**: the coefficients of
`E₆ = E₂E₄ - 3θE₄` are `-504 σ₅`, from Mathlib's `q`-expansion of `E₆` and the uniqueness of `q`-series, so `vE = 1 - 504 S5`); `θE₂(q^d)`,
`θE₄(q^d)` through `θ(F(X^d)) = d (θF)(X^d)`; and `Ψ^W`, `T_A`, `T_B` (absolutely convergent by `PsiS_Gamf`, `TAs_e2`, `TBs_e2`).
For each series expression the generator writes the series, its real mirror and the proof of `Ev` from one expression tree.
The results are **`Q4_axis`** and **`Q6_axis`**: the identities `Q4_eq`, `Q6_eq` as identities of real numbers, for every `y > 0`.
-/

namespace Tower.C6

open Real Tower.RV6

/-! ## Evaluation as a relation -/

/-- `F` converges absolutely on the axis and its value at `q = e^{-2πy}` is `a`. -/
abbrev Ev (y : ℝ) (F : PowerSeries ℝ) (a : ℝ) : Prop := AbsS F ∧ evA F y = a

theorem Ev.add {y : ℝ} (hy : 0 < y) {F G : PowerSeries ℝ} {a b : ℝ} (hF : Ev y F a) (hG : Ev y G b) :
    Ev y (F + G) (a + b) :=
  ⟨absS_add hF.1 hG.1, by rw [evA_add hF.1 hG.1 hy, hF.2, hG.2]⟩

theorem Ev.mul {y : ℝ} (hy : 0 < y) {F G : PowerSeries ℝ} {a b : ℝ} (hF : Ev y F a) (hG : Ev y G b) :
    Ev y (F * G) (a * b) :=
  ⟨absS_mul hF.1 hG.1, by rw [evA_mul hF.1 hG.1 hy, hF.2, hG.2]⟩

theorem Ev.cmul {y : ℝ} (r : ℝ) {c : PowerSeries ℝ} (hc : PowerSeries.C r = c) {F : PowerSeries ℝ} {a : ℝ}
    (hF : Ev y F a) : Ev y (c * F) (r * a) := by
  subst hc
  exact ⟨absS_C_mul r hF.1, by rw [evA_C_mul, hF.2]⟩

theorem Ev.sub {y : ℝ} (hy : 0 < y) {F G : PowerSeries ℝ} {a b : ℝ} (hF : Ev y F a) (hG : Ev y G b) :
    Ev y (F - G) (a - b) := by
  have h := Ev.add hy hF (Ev.cmul (-1) rfl hG)
  have e1 : F + PowerSeries.C (-1 : ℝ) * G = F - G := by
    rw [map_neg, map_one]
    ring
  have e2 : a + -1 * b = a - b := by ring
  rw [e1, e2] at h
  exact h

theorem Ev.of_cmul {y : ℝ} {k : ℝ} (hk : k ≠ 0) {F G : PowerSeries ℝ} {b : ℝ} (h : PowerSeries.C k * F = G)
    (hG : Ev y G b) : Ev y F (k⁻¹ * b) := by
  have e : F = PowerSeries.C k⁻¹ * G := by
    rw [← h, ← mul_assoc, ← map_mul PowerSeries.C, inv_mul_cancel₀ hk, map_one PowerSeries.C, one_mul]
  rw [e]
  exact Ev.cmul k⁻¹ rfl hG

theorem Ev.expand {F : PowerSeries ℝ} {B : ℝ} {K : ℕ} (hB : 0 ≤ B) (hF : ∀ n : ℕ, |cfS F n| ≤ B * (n : ℝ) ^ K)
    (d : ℕ) (hd : d ≠ 0) (y : ℝ) : Ev y (PowerSeries.expand d hd F) (evA F ((d : ℝ) * y)) :=
  ⟨absS_expand hB hF d hd, evA_expand F d hd y⟩

theorem cfS_one_apply (n : ℕ) : cfS (1 : PowerSeries ℝ) n = if n = 0 then 1 else 0 := by
  unfold cfS
  rw [PowerSeries.coeff_one]

theorem ev_one (y : ℝ) : Ev y 1 1 := by
  refine ⟨fun z _ => ?_, ?_⟩
  · refine (hasSum_single 0 (fun n hn => ?_)).summable
    simp [cfS_one_apply, hn]
  · unfold evA RV6.qa
    rw [tsum_eq_single 0 (fun n hn => by simp [cfS_one_apply, hn])]
    simp [cfS_one_apply]

/-! ## The coefficients of `E₆` -/

theorem qa_wE_axis {y : ℝ} (hy : 0 < y) : RV6.qa wE y = -504 * RV6.qa (RV6.sig 5) y := by
  obtain ⟨z, hz, -⟩ := axis_point hy
  have h1 := E6_axis hy z hz
  have h2 := E6ax_axis z hz
  have h3 : E6im y = E6ax y := Complex.ofReal_injective (h1.symm.trans h2)
  rw [E6im_eq_qa hy] at h3
  unfold E6ax at h3
  rw [← RV6.qa_eq_shift (RV6.sig_zero 5) (RV6.summable_qa (RV6.sig_abs_le 5) hy)] at h3
  linarith

/-- **The coefficients of `E₆ - 1` are `-504 σ₅`.** -/
theorem wE_eq (n : ℕ) : wE n = -504 * RV6.sig 5 n := by
  have hP : PolyBdd (fun n => wE n + 504 * RV6.sig 5 n) :=
    polyBdd_add polyBdd_wE (polyBdd_const_mul 504 (polyBdd_sig 5))
  have hq : ∀ y : ℝ, 0 < y → RV6.qa (fun n => wE n + 504 * RV6.sig 5 n) y = 0 := by
    intro y hy
    have h1 := qa_add (polyBdd_summable polyBdd_wE hy) (polyBdd_summable (polyBdd_const_mul 504 (polyBdd_sig 5)) hy)
    have h2 := qa_const_mul 504 (RV6.sig 5) y
    rw [h1, h2, qa_wE_axis hy]
    ring
  have h : wE n + 504 * RV6.sig 5 n = 0 := polyBdd_unique hP hq n
  linarith

/-- `Σ σ₅(n) Xⁿ`. -/
noncomputable def S5 : PowerSeries ℝ := PowerSeries.mk (RV6.sig 5)

theorem WE_eq_S5 : WE = PowerSeries.C (-504 : ℝ) * S5 := by
  ext n
  rw [PowerSeries.coeff_C_mul]
  unfold WE S5
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, wE_eq]

/-- **`E₆ = 1 - 504 Σ σ₅(n) Xⁿ`.** -/
theorem vE_eq_S5 : vE = 1 + PowerSeries.C (-504 : ℝ) * S5 := by
  rw [vE_eq, WE_eq_S5]

/-! ## The atoms -/

theorem nsigk_abs_le (k n : ℕ) : |(n : ℝ) * RV6.sig k n| ≤ 1 * (n : ℝ) ^ (k + 2) := by
  have h := RV6.sig_abs_le k n
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [abs_mul, abs_of_nonneg hn]
  calc (n : ℝ) * |RV6.sig k n| ≤ n * (1 * (n : ℝ) ^ (k + 1)) := mul_le_mul_of_nonneg_left h hn
    _ = 1 * (n : ℝ) ^ (k + 2) := by ring

theorem cfS_S5 (n : ℕ) : cfS S5 n = RV6.sig 5 n := by
  unfold cfS S5
  rw [PowerSeries.coeff_mk]

theorem cfS_tS1 (n : ℕ) : cfS (theta S1) n = (n : ℝ) * RV6.sig 1 n := by
  unfold cfS
  rw [coeff_theta, coeff_S1]

theorem cfS_tS3 (n : ℕ) : cfS (theta S3) n = (n : ℝ) * RV6.sig 3 n := by
  unfold cfS
  rw [coeff_theta, coeff_S3]

theorem S5_cfS_le (n : ℕ) : |cfS S5 n| ≤ 1 * (n : ℝ) ^ (5 + 1) := by
  rw [cfS_S5]
  exact RV6.sig_abs_le 5 n

theorem tS1_cfS_le (n : ℕ) : |cfS (theta S1) n| ≤ 1 * (n : ℝ) ^ (1 + 2) := by
  rw [cfS_tS1]
  exact nsigk_abs_le 1 n

theorem tS3_cfS_le (n : ℕ) : |cfS (theta S3) n| ≤ 1 * (n : ℝ) ^ (3 + 2) := by
  rw [cfS_tS3]
  exact nsigk_abs_le 3 n

theorem evA_S5 (y : ℝ) : evA S5 y = RV6.qa (RV6.sig 5) y := by
  unfold evA
  congr 1
  funext n
  exact cfS_S5 n

theorem evA_tS1 (y : ℝ) : evA (theta S1) y = RV6.qa (fun n => (n : ℝ) * RV6.sig 1 n) y := by
  unfold evA
  congr 1
  funext n
  exact cfS_tS1 n

theorem evA_tS3 (y : ℝ) : evA (theta S3) y = RV6.qa (fun n => (n : ℝ) * RV6.sig 3 n) y := by
  unfold evA
  congr 1
  funext n
  exact cfS_tS3 n

theorem theta_xE_C : theta xE = PowerSeries.C (-24 : ℝ) * theta S1 := by
  unfold xE
  rw [theta_sub, theta_one, theta_mul, theta_ofNat]
  simp only [map_neg, map_ofNat]
  ring

theorem theta_uE_C : theta uE = PowerSeries.C (240 : ℝ) * theta S3 := by
  unfold uE
  rw [theta_add, theta_one, theta_mul, theta_ofNat]
  simp only [map_ofNat]
  ring

theorem ev_e2_1 {y : ℝ} (hy : 0 < y) : Ev y e2_1 (1 - 24 * RV6.qa (RV6.sig 1) y) := by
  rw [e2_1_eq]
  exact Ev.sub hy (ev_one y) (Ev.cmul 24 (by simp only [map_ofNat]) ⟨absS_S1, evA_S1 y⟩)

theorem ev_e2_2 {y : ℝ} (hy : 0 < y) : Ev y e2_2 (1 - 24 * RV6.qa (RV6.sig 1) (2 * y)) := by
  rw [e2_2_eq]
  exact Ev.sub hy (ev_one y) (Ev.cmul 24 (by simp only [map_ofNat]) ⟨absS_M2, evA_M2 y⟩)

theorem ev_e2_3 {y : ℝ} (hy : 0 < y) : Ev y e2_3 (1 - 24 * RV6.qa (RV6.sig 1) (3 * y)) := by
  rw [e2_3_eq]
  exact Ev.sub hy (ev_one y) (Ev.cmul 24 (by simp only [map_ofNat]) ⟨absS_M3, evA_M3 y⟩)

theorem ev_e2_6 {y : ℝ} (hy : 0 < y) : Ev y e2_6 (1 - 24 * RV6.qa (RV6.sig 1) (6 * y)) := by
  rw [e2_6_eq]
  exact Ev.sub hy (ev_one y) (Ev.cmul 24 (by simp only [map_ofNat]) ⟨absS_M6, evA_M6 y⟩)

theorem ev_e4_1 {y : ℝ} (hy : 0 < y) : Ev y e4_1 (1 + 240 * RV6.qa (RV6.sig 3) y) := by
  rw [e4_1_eq]
  exact Ev.add hy (ev_one y) (Ev.cmul 240 (by simp only [map_ofNat]) ⟨absS_S3, evA_S3 y⟩)

theorem ev_e4_2 {y : ℝ} (hy : 0 < y) : Ev y e4_2 (1 + 240 * RV6.qa (RV6.sig 3) (2 * y)) := by
  rw [e4_2_eq]
  exact Ev.add hy (ev_one y) (Ev.cmul 240 (by simp only [map_ofNat]) ⟨absS_N2, evA_N2 y⟩)

theorem ev_e4_3 {y : ℝ} (hy : 0 < y) : Ev y e4_3 (1 + 240 * RV6.qa (RV6.sig 3) (3 * y)) := by
  rw [e4_3_eq]
  exact Ev.add hy (ev_one y) (Ev.cmul 240 (by simp only [map_ofNat]) ⟨absS_N3, evA_N3 y⟩)

theorem ev_e4_6 {y : ℝ} (hy : 0 < y) : Ev y e4_6 (1 + 240 * RV6.qa (RV6.sig 3) (6 * y)) := by
  rw [e4_6_eq]
  exact Ev.add hy (ev_one y) (Ev.cmul 240 (by simp only [map_ofNat]) ⟨absS_N6, evA_N6 y⟩)

theorem e6_1_eq' : e6_1 = 1 + PowerSeries.C (-504 : ℝ) * S5 := vE_eq_S5

theorem ev_e6_1 {y : ℝ} (hy : 0 < y) : Ev y e6_1 (1 + (-504) * RV6.qa (RV6.sig 5) y) := by
  rw [e6_1_eq']
  exact Ev.add hy (ev_one y) (Ev.cmul (-504) rfl ⟨absS_of_le S5_cfS_le, evA_S5 y⟩)

theorem e6_2_eq' : e6_2 = 1 + PowerSeries.C (-504 : ℝ) * PowerSeries.expand 2 two_ne S5 := by
  unfold e6_2
  rw [vE_eq_S5]
  simp only [map_add, map_one, map_mul, PowerSeries.expand_C]

theorem ev_e6_2 {y : ℝ} (hy : 0 < y) : Ev y e6_2 (1 + (-504) * RV6.qa (RV6.sig 5) (2 * y)) := by
  have h := Ev.expand zero_le_one S5_cfS_le 2 two_ne y
  rw [Nat.cast_ofNat, evA_S5] at h
  rw [e6_2_eq']
  exact Ev.add hy (ev_one y) (Ev.cmul (-504) rfl h)

theorem e6_3_eq' : e6_3 = 1 + PowerSeries.C (-504 : ℝ) * PowerSeries.expand 3 three_ne S5 := by
  unfold e6_3
  rw [vE_eq_S5]
  simp only [map_add, map_one, map_mul, PowerSeries.expand_C]

theorem ev_e6_3 {y : ℝ} (hy : 0 < y) : Ev y e6_3 (1 + (-504) * RV6.qa (RV6.sig 5) (3 * y)) := by
  have h := Ev.expand zero_le_one S5_cfS_le 3 three_ne y
  rw [Nat.cast_ofNat, evA_S5] at h
  rw [e6_3_eq']
  exact Ev.add hy (ev_one y) (Ev.cmul (-504) rfl h)

theorem e6_6_eq' : e6_6 = 1 + PowerSeries.C (-504 : ℝ) * PowerSeries.expand 6 six_ne S5 := by
  unfold e6_6
  rw [vE_eq_S5]
  simp only [map_add, map_one, map_mul, PowerSeries.expand_C]

theorem ev_e6_6 {y : ℝ} (hy : 0 < y) : Ev y e6_6 (1 + (-504) * RV6.qa (RV6.sig 5) (6 * y)) := by
  have h := Ev.expand zero_le_one S5_cfS_le 6 six_ne y
  rw [Nat.cast_ofNat, evA_S5] at h
  rw [e6_6_eq']
  exact Ev.add hy (ev_one y) (Ev.cmul (-504) rfl h)

theorem theta_e2_1 : theta e2_1 = PowerSeries.C (-24 : ℝ) * theta S1 := theta_xE_C

theorem ev_th2_1 {y : ℝ} (hy : 0 < y) : Ev y (theta e2_1) ((-24) * RV6.qa (fun n => (n : ℝ) * RV6.sig 1 n) y) := by
  rw [theta_e2_1]
  exact Ev.cmul (-24) rfl ⟨absS_of_le tS1_cfS_le, evA_tS1 y⟩

theorem theta_e2_2 : theta e2_2 = PowerSeries.C (-48 : ℝ) * PowerSeries.expand 2 two_ne (theta S1) := by
  unfold e2_2
  rw [theta_expand, theta_xE_C, map_mul, PowerSeries.expand_C]
  simp only [map_neg, map_ofNat, Nat.cast_ofNat]
  ring

theorem ev_th2_2 {y : ℝ} (hy : 0 < y) : Ev y (theta e2_2) ((-48) * RV6.qa (fun n => (n : ℝ) * RV6.sig 1 n) (2 * y)) := by
  have h := Ev.expand zero_le_one tS1_cfS_le 2 two_ne y
  rw [Nat.cast_ofNat, evA_tS1] at h
  rw [theta_e2_2]
  exact Ev.cmul (-48) rfl h

theorem theta_e2_3 : theta e2_3 = PowerSeries.C (-72 : ℝ) * PowerSeries.expand 3 three_ne (theta S1) := by
  unfold e2_3
  rw [theta_expand, theta_xE_C, map_mul, PowerSeries.expand_C]
  simp only [map_neg, map_ofNat, Nat.cast_ofNat]
  ring

theorem ev_th2_3 {y : ℝ} (hy : 0 < y) : Ev y (theta e2_3) ((-72) * RV6.qa (fun n => (n : ℝ) * RV6.sig 1 n) (3 * y)) := by
  have h := Ev.expand zero_le_one tS1_cfS_le 3 three_ne y
  rw [Nat.cast_ofNat, evA_tS1] at h
  rw [theta_e2_3]
  exact Ev.cmul (-72) rfl h

theorem theta_e2_6 : theta e2_6 = PowerSeries.C (-144 : ℝ) * PowerSeries.expand 6 six_ne (theta S1) := by
  unfold e2_6
  rw [theta_expand, theta_xE_C, map_mul, PowerSeries.expand_C]
  simp only [map_neg, map_ofNat, Nat.cast_ofNat]
  ring

theorem ev_th2_6 {y : ℝ} (hy : 0 < y) : Ev y (theta e2_6) ((-144) * RV6.qa (fun n => (n : ℝ) * RV6.sig 1 n) (6 * y)) := by
  have h := Ev.expand zero_le_one tS1_cfS_le 6 six_ne y
  rw [Nat.cast_ofNat, evA_tS1] at h
  rw [theta_e2_6]
  exact Ev.cmul (-144) rfl h

theorem theta_e4_1 : theta e4_1 = PowerSeries.C (240 : ℝ) * theta S3 := theta_uE_C

theorem ev_th4_1 {y : ℝ} (hy : 0 < y) : Ev y (theta e4_1) ((240) * RV6.qa (fun n => (n : ℝ) * RV6.sig 3 n) y) := by
  rw [theta_e4_1]
  exact Ev.cmul (240) rfl ⟨absS_of_le tS3_cfS_le, evA_tS3 y⟩

theorem theta_e4_2 : theta e4_2 = PowerSeries.C (480 : ℝ) * PowerSeries.expand 2 two_ne (theta S3) := by
  unfold e4_2
  rw [theta_expand, theta_uE_C, map_mul, PowerSeries.expand_C]
  simp only [map_neg, map_ofNat, Nat.cast_ofNat]
  ring

theorem ev_th4_2 {y : ℝ} (hy : 0 < y) : Ev y (theta e4_2) ((480) * RV6.qa (fun n => (n : ℝ) * RV6.sig 3 n) (2 * y)) := by
  have h := Ev.expand zero_le_one tS3_cfS_le 2 two_ne y
  rw [Nat.cast_ofNat, evA_tS3] at h
  rw [theta_e4_2]
  exact Ev.cmul (480) rfl h

theorem theta_e4_3 : theta e4_3 = PowerSeries.C (720 : ℝ) * PowerSeries.expand 3 three_ne (theta S3) := by
  unfold e4_3
  rw [theta_expand, theta_uE_C, map_mul, PowerSeries.expand_C]
  simp only [map_neg, map_ofNat, Nat.cast_ofNat]
  ring

theorem ev_th4_3 {y : ℝ} (hy : 0 < y) : Ev y (theta e4_3) ((720) * RV6.qa (fun n => (n : ℝ) * RV6.sig 3 n) (3 * y)) := by
  have h := Ev.expand zero_le_one tS3_cfS_le 3 three_ne y
  rw [Nat.cast_ofNat, evA_tS3] at h
  rw [theta_e4_3]
  exact Ev.cmul (720) rfl h

theorem theta_e4_6 : theta e4_6 = PowerSeries.C (1440 : ℝ) * PowerSeries.expand 6 six_ne (theta S3) := by
  unfold e4_6
  rw [theta_expand, theta_uE_C, map_mul, PowerSeries.expand_C]
  simp only [map_neg, map_ofNat, Nat.cast_ofNat]
  ring

theorem ev_th4_6 {y : ℝ} (hy : 0 < y) : Ev y (theta e4_6) ((1440) * RV6.qa (fun n => (n : ℝ) * RV6.sig 3 n) (6 * y)) := by
  have h := Ev.expand zero_le_one tS3_cfS_le 6 six_ne y
  rw [Nat.cast_ofNat, evA_tS3] at h
  rw [theta_e4_6]
  exact Ev.cmul (1440) rfl h

/-! ## `Ψ^W`, `T_A`, `T_B` -/

theorem ev_Gamf {y : ℝ} (hy : 0 < y) :
    Ev y (Gamf e2_1 e2_2 e2_3 e2_6 e4_1 e4_2 e4_3 e4_6 e6_1 e6_2 e6_3 e6_6)
      ((-25 : ℝ) * ((1 - 24 * RV6.qa (RV6.sig 1) y) * (1 - 24 * RV6.qa (RV6.sig 1) y)) + (100 : ℝ) * ((1 - 24 * RV6.qa (RV6.sig 1) y) * (1 - 24 * RV6.qa (RV6.sig 1) (2 * y))) + (1350 : ℝ) * ((1 - 24 * RV6.qa (RV6.sig 1) y) * (1 - 24 * RV6.qa (RV6.sig 1) (3 * y))) + (-2700 : ℝ) * ((1 - 24 * RV6.qa (RV6.sig 1) y) * (1 - 24 * RV6.qa (RV6.sig 1) (6 * y))) + (-100 : ℝ) * ((1 - 24 * RV6.qa (RV6.sig 1) (2 * y)) * (1 - 24 * RV6.qa (RV6.sig 1) (2 * y))) + (-2700 : ℝ) * ((1 - 24 * RV6.qa (RV6.sig 1) (2 * y)) * (1 - 24 * RV6.qa (RV6.sig 1) (3 * y))) + (5400 : ℝ) * ((1 - 24 * RV6.qa (RV6.sig 1) (2 * y)) * (1 - 24 * RV6.qa (RV6.sig 1) (6 * y))) + (-18225 : ℝ) * ((1 - 24 * RV6.qa (RV6.sig 1) (3 * y)) * (1 - 24 * RV6.qa (RV6.sig 1) (3 * y))) + (72900 : ℝ) * ((1 - 24 * RV6.qa (RV6.sig 1) (3 * y)) * (1 - 24 * RV6.qa (RV6.sig 1) (6 * y))) + (-72900 : ℝ) * ((1 - 24 * RV6.qa (RV6.sig 1) (6 * y)) * (1 - 24 * RV6.qa (RV6.sig 1) (6 * y))) + (-22 : ℝ) * (1 + 240 * RV6.qa (RV6.sig 3) y) + (-88 : ℝ) * (1 + 240 * RV6.qa (RV6.sig 3) (2 * y)) + (3402 : ℝ) * (1 + 240 * RV6.qa (RV6.sig 3) (3 * y)) + (13608 : ℝ) * (1 + 240 * RV6.qa (RV6.sig 3) (6 * y))) := by
  unfold Gamf
  exact (Ev.add hy (Ev.add hy (Ev.add hy (Ev.add hy (Ev.add hy (Ev.add hy (Ev.add hy (Ev.add hy (Ev.add hy (Ev.add hy (Ev.add hy (Ev.add hy (Ev.add hy (Ev.cmul (-25) (by simp only [map_neg, map_one, map_ofNat]) (Ev.mul hy (ev_e2_1 hy) (ev_e2_1 hy))) (Ev.cmul (100) (by simp only [map_neg, map_one, map_ofNat]) (Ev.mul hy (ev_e2_1 hy) (ev_e2_2 hy)))) (Ev.cmul (1350) (by simp only [map_neg, map_one, map_ofNat]) (Ev.mul hy (ev_e2_1 hy) (ev_e2_3 hy)))) (Ev.cmul (-2700) (by simp only [map_neg, map_one, map_ofNat]) (Ev.mul hy (ev_e2_1 hy) (ev_e2_6 hy)))) (Ev.cmul (-100) (by simp only [map_neg, map_one, map_ofNat]) (Ev.mul hy (ev_e2_2 hy) (ev_e2_2 hy)))) (Ev.cmul (-2700) (by simp only [map_neg, map_one, map_ofNat]) (Ev.mul hy (ev_e2_2 hy) (ev_e2_3 hy)))) (Ev.cmul (5400) (by simp only [map_neg, map_one, map_ofNat]) (Ev.mul hy (ev_e2_2 hy) (ev_e2_6 hy)))) (Ev.cmul (-18225) (by simp only [map_neg, map_one, map_ofNat]) (Ev.mul hy (ev_e2_3 hy) (ev_e2_3 hy)))) (Ev.cmul (72900) (by simp only [map_neg, map_one, map_ofNat]) (Ev.mul hy (ev_e2_3 hy) (ev_e2_6 hy)))) (Ev.cmul (-72900) (by simp only [map_neg, map_one, map_ofNat]) (Ev.mul hy (ev_e2_6 hy) (ev_e2_6 hy)))) (Ev.cmul (-22) (by simp only [map_neg, map_one, map_ofNat]) (ev_e4_1 hy))) (Ev.cmul (-88) (by simp only [map_neg, map_one, map_ofNat]) (ev_e4_2 hy))) (Ev.cmul (3402) (by simp only [map_neg, map_one, map_ofNat]) (ev_e4_3 hy))) (Ev.cmul (13608) (by simp only [map_neg, map_one, map_ofNat]) (ev_e4_6 hy)))

theorem absS_PsiS : AbsS Tower.RV6.PsiS :=
  (Ev.of_cmul (k := 25920) (F := Tower.RV6.PsiS) (by norm_num) (by simp only [map_ofNat]; exact PsiS_Gamf)
    (ev_Gamf one_pos)).1

theorem ev_neg_e2_1 {y : ℝ} (hy : 0 < y) : Ev y (-e2_1) ((-1) * (1 - 24 * RV6.qa (RV6.sig 1) y)) := by
  rw [show -e2_1 = PowerSeries.C (-1 : ℝ) * e2_1 by rw [map_neg, map_one]; ring]
  exact Ev.cmul (-1) rfl (ev_e2_1 hy)

theorem absS_TAs : AbsS TAs := by
  have hy : (0 : ℝ) < 1 := one_pos
  have hG : Ev 1 (-5 * e2_1 + 2 * e2_2 - 3 * e2_3 + 30 * e2_6) _ := (Ev.add hy (Ev.sub hy (Ev.add hy (Ev.cmul (-5) (by simp only [map_neg, map_one, map_ofNat]) (ev_e2_1 hy)) (Ev.cmul (2) (by simp only [map_neg, map_one, map_ofNat]) (ev_e2_2 hy))) (Ev.cmul (3) (by simp only [map_neg, map_one, map_ofNat]) (ev_e2_3 hy))) (Ev.cmul (30) (by simp only [map_neg, map_one, map_ofNat]) (ev_e2_6 hy)))
  exact (Ev.of_cmul (k := 24) (F := TAs) (by norm_num) (by simp only [map_ofNat]; exact TAs_e2) hG).1

theorem absS_TBs : AbsS TBs := by
  have hy : (0 : ℝ) < 1 := one_pos
  have hn := ev_neg_e2_1 hy
  have hG : Ev 1 (-e2_1 + 10 * e2_2 - 15 * e2_3 + 6 * e2_6) _ := (Ev.add hy (Ev.sub hy (Ev.add hy hn (Ev.cmul (10) (by simp only [map_neg, map_one, map_ofNat]) (ev_e2_2 hy))) (Ev.cmul (15) (by simp only [map_neg, map_one, map_ofNat]) (ev_e2_3 hy))) (Ev.cmul (6) (by simp only [map_neg, map_one, map_ofNat]) (ev_e2_6 hy)))
  exact (Ev.of_cmul (k := 24) (F := TBs) (by norm_num) (by simp only [map_ofNat]; exact TBs_e2) hG).1

theorem ev_PsiS {y : ℝ} (hy : 0 < y) : Ev y Tower.RV6.PsiS (evA Tower.RV6.PsiS y) := ⟨absS_PsiS, rfl⟩

theorem ev_TAs {y : ℝ} (hy : 0 < y) : Ev y TAs (evA TAs y) := ⟨absS_TAs, rfl⟩

theorem ev_TBs {y : ℝ} (hy : 0 < y) : Ev y TBs (evA TBs y) := ⟨absS_TBs, rfl⟩

/-! ## The letters, `Q4`, `Q6` -/

/-- `LT2zero` at `q = e^{-2πy}`. -/
noncomputable def LT2zeroR (y : ℝ) : ℝ :=
  (-2 : ℝ) * (1 - 24 * RV6.qa (RV6.sig 1) y)

theorem ev_LT2zero {y : ℝ} (hy : 0 < y) : Ev y LT2zero (LT2zeroR y) := by
  unfold LT2zero LT2zeroR
  exact (Ev.cmul (-2) (by simp only [map_neg, map_one, map_ofNat]) (ev_e2_1 hy))

/-- `LT2half` at `q = e^{-2πy}`. -/
noncomputable def LT2halfR (y : ℝ) : ℝ :=
  (2 : ℝ) * (1 - 24 * RV6.qa (RV6.sig 1) y) + (-8 : ℝ) * (1 - 24 * RV6.qa (RV6.sig 1) (2 * y))

theorem ev_LT2half {y : ℝ} (hy : 0 < y) : Ev y LT2half (LT2halfR y) := by
  unfold LT2half LT2halfR
  exact (Ev.add hy (Ev.cmul (2) (by simp only [map_neg, map_one, map_ofNat]) (ev_e2_1 hy)) (Ev.cmul (-8) (by simp only [map_neg, map_one, map_ofNat]) (ev_e2_2 hy)))

/-- `LT2third` at `q = e^{-2πy}`. -/
noncomputable def LT2thirdR (y : ℝ) : ℝ :=
  (1 : ℝ) * (1 - 24 * RV6.qa (RV6.sig 1) y) + (-9 : ℝ) * (1 - 24 * RV6.qa (RV6.sig 1) (3 * y))

theorem ev_LT2third {y : ℝ} (hy : 0 < y) : Ev y LT2third (LT2thirdR y) := by
  unfold LT2third LT2thirdR
  exact (Ev.add hy (Ev.cmul (1) (by simp only [map_neg, map_one, map_ofNat]) (ev_e2_1 hy)) (Ev.cmul (-9) (by simp only [map_neg, map_one, map_ofNat]) (ev_e2_3 hy)))

/-- `LT2sixth` at `q = e^{-2πy}`. -/
noncomputable def LT2sixthR (y : ℝ) : ℝ :=
  (-1 : ℝ) * (1 - 24 * RV6.qa (RV6.sig 1) y) + (4 : ℝ) * (1 - 24 * RV6.qa (RV6.sig 1) (2 * y)) + (9 : ℝ) * (1 - 24 * RV6.qa (RV6.sig 1) (3 * y)) + (-36 : ℝ) * (1 - 24 * RV6.qa (RV6.sig 1) (6 * y))

theorem ev_LT2sixth {y : ℝ} (hy : 0 < y) : Ev y LT2sixth (LT2sixthR y) := by
  unfold LT2sixth LT2sixthR
  exact (Ev.add hy (Ev.add hy (Ev.add hy (Ev.cmul (-1) (by simp only [map_neg, map_one, map_ofNat]) (ev_e2_1 hy)) (Ev.cmul (4) (by simp only [map_neg, map_one, map_ofNat]) (ev_e2_2 hy))) (Ev.cmul (9) (by simp only [map_neg, map_one, map_ofNat]) (ev_e2_3 hy))) (Ev.cmul (-36) (by simp only [map_neg, map_one, map_ofNat]) (ev_e2_6 hy)))

/-- `LF4zero` at `q = e^{-2πy}`. -/
noncomputable def LF4zeroR (y : ℝ) : ℝ :=
  (2 : ℝ) * (1 + 240 * RV6.qa (RV6.sig 3) y)

theorem ev_LF4zero {y : ℝ} (hy : 0 < y) : Ev y LF4zero (LF4zeroR y) := by
  unfold LF4zero LF4zeroR
  exact (Ev.cmul (2) (by simp only [map_neg, map_one, map_ofNat]) (ev_e4_1 hy))

/-- `LF4half` at `q = e^{-2πy}`. -/
noncomputable def LF4halfR (y : ℝ) : ℝ :=
  (-2 : ℝ) * (1 + 240 * RV6.qa (RV6.sig 3) y) + (32 : ℝ) * (1 + 240 * RV6.qa (RV6.sig 3) (2 * y))

theorem ev_LF4half {y : ℝ} (hy : 0 < y) : Ev y LF4half (LF4halfR y) := by
  unfold LF4half LF4halfR
  exact (Ev.add hy (Ev.cmul (-2) (by simp only [map_neg, map_one, map_ofNat]) (ev_e4_1 hy)) (Ev.cmul (32) (by simp only [map_neg, map_one, map_ofNat]) (ev_e4_2 hy)))

/-- `LF4third` at `q = e^{-2πy}`. -/
noncomputable def LF4thirdR (y : ℝ) : ℝ :=
  (-1 : ℝ) * (1 + 240 * RV6.qa (RV6.sig 3) y) + (81 : ℝ) * (1 + 240 * RV6.qa (RV6.sig 3) (3 * y))

theorem ev_LF4third {y : ℝ} (hy : 0 < y) : Ev y LF4third (LF4thirdR y) := by
  unfold LF4third LF4thirdR
  exact (Ev.add hy (Ev.cmul (-1) (by simp only [map_neg, map_one, map_ofNat]) (ev_e4_1 hy)) (Ev.cmul (81) (by simp only [map_neg, map_one, map_ofNat]) (ev_e4_3 hy)))

/-- `LF4sixth` at `q = e^{-2πy}`. -/
noncomputable def LF4sixthR (y : ℝ) : ℝ :=
  (1 : ℝ) * (1 + 240 * RV6.qa (RV6.sig 3) y) + (-16 : ℝ) * (1 + 240 * RV6.qa (RV6.sig 3) (2 * y)) + (-81 : ℝ) * (1 + 240 * RV6.qa (RV6.sig 3) (3 * y)) + (1296 : ℝ) * (1 + 240 * RV6.qa (RV6.sig 3) (6 * y))

theorem ev_LF4sixth {y : ℝ} (hy : 0 < y) : Ev y LF4sixth (LF4sixthR y) := by
  unfold LF4sixth LF4sixthR
  exact (Ev.add hy (Ev.add hy (Ev.add hy (Ev.cmul (1) (by simp only [map_neg, map_one, map_ofNat]) (ev_e4_1 hy)) (Ev.cmul (-16) (by simp only [map_neg, map_one, map_ofNat]) (ev_e4_2 hy))) (Ev.cmul (-81) (by simp only [map_neg, map_one, map_ofNat]) (ev_e4_3 hy))) (Ev.cmul (1296) (by simp only [map_neg, map_one, map_ofNat]) (ev_e4_6 hy)))

/-- `Q4` at `q = e^{-2πy}`. -/
noncomputable def Q4R (y : ℝ) : ℝ :=
  (-294912 : ℝ) * (LT2zeroR y * LT2sixthR y) + (18432 : ℝ) * (LT2zeroR y * LT2thirdR y) + (184320 : ℝ) * (LT2sixthR y * LT2sixthR y) + (-368640 : ℝ) * (LT2sixthR y * LT2thirdR y) + (73728 : ℝ) * (LT2sixthR y * LT2halfR y) + (-9216 : ℝ) * (LT2thirdR y * LT2thirdR y) + (-294912 : ℝ) * (LT2thirdR y * LT2halfR y)

theorem ev_Q4 {y : ℝ} (hy : 0 < y) : Ev y Q4 (Q4R y) := by
  unfold Q4 Q4R
  exact (Ev.add hy (Ev.add hy (Ev.add hy (Ev.add hy (Ev.add hy (Ev.add hy (Ev.cmul (-294912) (by simp only [map_neg, map_one, map_ofNat]) (Ev.mul hy (ev_LT2zero hy) (ev_LT2sixth hy))) (Ev.cmul (18432) (by simp only [map_neg, map_one, map_ofNat]) (Ev.mul hy (ev_LT2zero hy) (ev_LT2third hy)))) (Ev.cmul (184320) (by simp only [map_neg, map_one, map_ofNat]) (Ev.mul hy (ev_LT2sixth hy) (ev_LT2sixth hy)))) (Ev.cmul (-368640) (by simp only [map_neg, map_one, map_ofNat]) (Ev.mul hy (ev_LT2sixth hy) (ev_LT2third hy)))) (Ev.cmul (73728) (by simp only [map_neg, map_one, map_ofNat]) (Ev.mul hy (ev_LT2sixth hy) (ev_LT2half hy)))) (Ev.cmul (-9216) (by simp only [map_neg, map_one, map_ofNat]) (Ev.mul hy (ev_LT2third hy) (ev_LT2third hy)))) (Ev.cmul (-294912) (by simp only [map_neg, map_one, map_ofNat]) (Ev.mul hy (ev_LT2third hy) (ev_LT2half hy))))

set_option maxHeartbeats 1000000 in
/-- **`Q4_eq` on the axis.** -/
theorem Q4_axis {y : ℝ} (hy : 0 < y) :
    5 * Q4R y = (92160 : ℝ) * (1 + 240 * RV6.qa (RV6.sig 3) y) + (-1179648 : ℝ) * (1 + 240 * RV6.qa (RV6.sig 3) (2 * y)) + (-7464960 : ℝ) * (1 + 240 * RV6.qa (RV6.sig 3) (3 * y)) + (95551488 : ℝ) * (1 + 240 * RV6.qa (RV6.sig 3) (6 * y)) + (19906560 : ℝ) * ((-24) * RV6.qa (fun n => (n : ℝ) * RV6.sig 1 n) y) + (-53084160 : ℝ) * ((-48) * RV6.qa (fun n => (n : ℝ) * RV6.sig 1 n) (2 * y)) + (-238878720 : ℝ) * ((-72) * RV6.qa (fun n => (n : ℝ) * RV6.sig 1 n) (3 * y)) + (-477757440 : ℝ) * ((-144) * RV6.qa (fun n => (n : ℝ) * RV6.sig 1 n) (6 * y)) := by
  have h1 : Ev y ((5 : PowerSeries ℝ) * Q4) (5 * Q4R y) := Ev.cmul 5 (by simp only [map_ofNat]) (ev_Q4 hy)
  have h2 : Ev y ((92160 : PowerSeries ℝ) * e4_1 + (-1179648 : PowerSeries ℝ) * e4_2 + (-7464960 : PowerSeries ℝ) * e4_3 + (95551488 : PowerSeries ℝ) * e4_6 + (19906560 : PowerSeries ℝ) * theta e2_1 + (-53084160 : PowerSeries ℝ) * theta e2_2 + (-238878720 : PowerSeries ℝ) * theta e2_3 + (-477757440 : PowerSeries ℝ) * theta e2_6) ((92160 : ℝ) * (1 + 240 * RV6.qa (RV6.sig 3) y) + (-1179648 : ℝ) * (1 + 240 * RV6.qa (RV6.sig 3) (2 * y)) + (-7464960 : ℝ) * (1 + 240 * RV6.qa (RV6.sig 3) (3 * y)) + (95551488 : ℝ) * (1 + 240 * RV6.qa (RV6.sig 3) (6 * y)) + (19906560 : ℝ) * ((-24) * RV6.qa (fun n => (n : ℝ) * RV6.sig 1 n) y) + (-53084160 : ℝ) * ((-48) * RV6.qa (fun n => (n : ℝ) * RV6.sig 1 n) (2 * y)) + (-238878720 : ℝ) * ((-72) * RV6.qa (fun n => (n : ℝ) * RV6.sig 1 n) (3 * y)) + (-477757440 : ℝ) * ((-144) * RV6.qa (fun n => (n : ℝ) * RV6.sig 1 n) (6 * y))) :=
    (Ev.add hy (Ev.add hy (Ev.add hy (Ev.add hy (Ev.add hy (Ev.add hy (Ev.add hy (Ev.cmul (92160) (by simp only [map_neg, map_one, map_ofNat]) (ev_e4_1 hy)) (Ev.cmul (-1179648) (by simp only [map_neg, map_one, map_ofNat]) (ev_e4_2 hy))) (Ev.cmul (-7464960) (by simp only [map_neg, map_one, map_ofNat]) (ev_e4_3 hy))) (Ev.cmul (95551488) (by simp only [map_neg, map_one, map_ofNat]) (ev_e4_6 hy))) (Ev.cmul (19906560) (by simp only [map_neg, map_one, map_ofNat]) (ev_th2_1 hy))) (Ev.cmul (-53084160) (by simp only [map_neg, map_one, map_ofNat]) (ev_th2_2 hy))) (Ev.cmul (-238878720) (by simp only [map_neg, map_one, map_ofNat]) (ev_th2_3 hy))) (Ev.cmul (-477757440) (by simp only [map_neg, map_one, map_ofNat]) (ev_th2_6 hy)))
  rw [Q4_eq] at h1
  exact h1.2.symm.trans h2.2

/-- `Q6` at `q = e^{-2πy}`. -/
noncomputable def Q6R (y : ℝ) : ℝ :=
  (61440 : ℝ) * (LT2zeroR y * LF4sixthR y) + (122880 : ℝ) * (LT2zeroR y * LF4thirdR y) + (51200 : ℝ) * (LT2zeroR y * LF4halfR y) + (1474560 : ℝ) * (LT2sixthR y * LF4zeroR y) + (921600 : ℝ) * (LT2thirdR y * LF4zeroR y) + (-20480 : ℝ) * (LT2halfR y * LF4zeroR y) + (-552960 : ℝ) * (LT2sixthR y * LF4thirdR y) + (921600 : ℝ) * (LT2sixthR y * LF4halfR y) + (-921600 : ℝ) * (LT2thirdR y * LF4halfR y) + (675840 : ℝ) * (LT2halfR y * LF4sixthR y) + (-675840 : ℝ) * (LT2halfR y * LF4thirdR y) + (-14336 : ℝ) * (LT2halfR y * LF4halfR y) + (-1105920 : ℝ) * (LT2thirdR y * LF4sixthR y) + (-552960 : ℝ) * (LT2thirdR y * LF4thirdR y) + (368640 : ℝ) * (LT2sixthR y * LF4sixthR y)

theorem ev_Q6 {y : ℝ} (hy : 0 < y) : Ev y Q6 (Q6R y) := by
  unfold Q6 Q6R
  exact (Ev.add hy (Ev.add hy (Ev.add hy (Ev.add hy (Ev.add hy (Ev.add hy (Ev.add hy (Ev.add hy (Ev.add hy (Ev.add hy (Ev.add hy (Ev.add hy (Ev.add hy (Ev.add hy (Ev.cmul (61440) (by simp only [map_neg, map_one, map_ofNat]) (Ev.mul hy (ev_LT2zero hy) (ev_LF4sixth hy))) (Ev.cmul (122880) (by simp only [map_neg, map_one, map_ofNat]) (Ev.mul hy (ev_LT2zero hy) (ev_LF4third hy)))) (Ev.cmul (51200) (by simp only [map_neg, map_one, map_ofNat]) (Ev.mul hy (ev_LT2zero hy) (ev_LF4half hy)))) (Ev.cmul (1474560) (by simp only [map_neg, map_one, map_ofNat]) (Ev.mul hy (ev_LT2sixth hy) (ev_LF4zero hy)))) (Ev.cmul (921600) (by simp only [map_neg, map_one, map_ofNat]) (Ev.mul hy (ev_LT2third hy) (ev_LF4zero hy)))) (Ev.cmul (-20480) (by simp only [map_neg, map_one, map_ofNat]) (Ev.mul hy (ev_LT2half hy) (ev_LF4zero hy)))) (Ev.cmul (-552960) (by simp only [map_neg, map_one, map_ofNat]) (Ev.mul hy (ev_LT2sixth hy) (ev_LF4third hy)))) (Ev.cmul (921600) (by simp only [map_neg, map_one, map_ofNat]) (Ev.mul hy (ev_LT2sixth hy) (ev_LF4half hy)))) (Ev.cmul (-921600) (by simp only [map_neg, map_one, map_ofNat]) (Ev.mul hy (ev_LT2third hy) (ev_LF4half hy)))) (Ev.cmul (675840) (by simp only [map_neg, map_one, map_ofNat]) (Ev.mul hy (ev_LT2half hy) (ev_LF4sixth hy)))) (Ev.cmul (-675840) (by simp only [map_neg, map_one, map_ofNat]) (Ev.mul hy (ev_LT2half hy) (ev_LF4third hy)))) (Ev.cmul (-14336) (by simp only [map_neg, map_one, map_ofNat]) (Ev.mul hy (ev_LT2half hy) (ev_LF4half hy)))) (Ev.cmul (-1105920) (by simp only [map_neg, map_one, map_ofNat]) (Ev.mul hy (ev_LT2third hy) (ev_LF4sixth hy)))) (Ev.cmul (-552960) (by simp only [map_neg, map_one, map_ofNat]) (Ev.mul hy (ev_LT2third hy) (ev_LF4third hy)))) (Ev.cmul (368640) (by simp only [map_neg, map_one, map_ofNat]) (Ev.mul hy (ev_LT2sixth hy) (ev_LF4sixth hy))))

set_option maxHeartbeats 1000000 in
/-- **`Q6_eq` on the axis.** -/
theorem Q6_axis {y : ℝ} (hy : 0 < y) :
    147 * Q6R y = (133772083200 : ℝ) * evA Tower.RV6.PsiS y * (evA TAs y + evA TBs y) + (-77209600 : ℝ) * (1 + (-504) * RV6.qa (RV6.sig 5) y) + (812646400 : ℝ) * (1 + (-504) * RV6.qa (RV6.sig 5) (2 * y)) + (56703836160 : ℝ) * (1 + (-504) * RV6.qa (RV6.sig 5) (3 * y)) + (-619173642240 : ℝ) * (1 + (-504) * RV6.qa (RV6.sig 5) (6 * y)) + (-5588803584 : ℝ) * ((240) * RV6.qa (fun n => (n : ℝ) * RV6.sig 3 n) y) + (-1040449536 : ℝ) * ((480) * RV6.qa (fun n => (n : ℝ) * RV6.sig 3 n) (2 * y)) + (118513704960 : ℝ) * ((720) * RV6.qa (fun n => (n : ℝ) * RV6.sig 3 n) (3 * y)) := by
  have h1 : Ev y ((147 : PowerSeries ℝ) * Q6) (147 * Q6R y) := Ev.cmul 147 (by simp only [map_ofNat]) (ev_Q6 hy)
  have h2 : Ev y ((133772083200 : PowerSeries ℝ) * Tower.RV6.PsiS * (TAs + TBs) + (-77209600 : PowerSeries ℝ) * e6_1 + (812646400 : PowerSeries ℝ) * e6_2 + (56703836160 : PowerSeries ℝ) * e6_3 + (-619173642240 : PowerSeries ℝ) * e6_6 + (-5588803584 : PowerSeries ℝ) * theta e4_1 + (-1040449536 : PowerSeries ℝ) * theta e4_2 + (118513704960 : PowerSeries ℝ) * theta e4_3) ((133772083200 : ℝ) * evA Tower.RV6.PsiS y * (evA TAs y + evA TBs y) + (-77209600 : ℝ) * (1 + (-504) * RV6.qa (RV6.sig 5) y) + (812646400 : ℝ) * (1 + (-504) * RV6.qa (RV6.sig 5) (2 * y)) + (56703836160 : ℝ) * (1 + (-504) * RV6.qa (RV6.sig 5) (3 * y)) + (-619173642240 : ℝ) * (1 + (-504) * RV6.qa (RV6.sig 5) (6 * y)) + (-5588803584 : ℝ) * ((240) * RV6.qa (fun n => (n : ℝ) * RV6.sig 3 n) y) + (-1040449536 : ℝ) * ((480) * RV6.qa (fun n => (n : ℝ) * RV6.sig 3 n) (2 * y)) + (118513704960 : ℝ) * ((720) * RV6.qa (fun n => (n : ℝ) * RV6.sig 3 n) (3 * y))) :=
    (Ev.add hy (Ev.add hy (Ev.add hy (Ev.add hy (Ev.add hy (Ev.add hy (Ev.add hy (Ev.mul hy (Ev.cmul (133772083200) (by simp only [map_neg, map_one, map_ofNat]) (ev_PsiS hy)) (Ev.add hy (ev_TAs hy) (ev_TBs hy))) (Ev.cmul (-77209600) (by simp only [map_neg, map_one, map_ofNat]) (ev_e6_1 hy))) (Ev.cmul (812646400) (by simp only [map_neg, map_one, map_ofNat]) (ev_e6_2 hy))) (Ev.cmul (56703836160) (by simp only [map_neg, map_one, map_ofNat]) (ev_e6_3 hy))) (Ev.cmul (-619173642240) (by simp only [map_neg, map_one, map_ofNat]) (ev_e6_6 hy))) (Ev.cmul (-5588803584) (by simp only [map_neg, map_one, map_ofNat]) (ev_th4_1 hy))) (Ev.cmul (-1040449536) (by simp only [map_neg, map_one, map_ofNat]) (ev_th4_2 hy))) (Ev.cmul (118513704960) (by simp only [map_neg, map_one, map_ofNat]) (ev_th4_3 hy)))
  rw [Q6_eq] at h1
  exact h1.2.symm.trans h2.2

end Tower.C6
