import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Tower.C6.TwMax
import Tower.RV5.Tw5Cas
import Tower.RV5.Tw5Max
import Tower.RV5.Tw5Lat3

/-!
# The Casoratian identity for five Bessel factors, second pair: the analytic core

`Tw5Max.lean` once more, for the other pole data: `A(s) = Aᵣ(s) + 3! e^{κs}/s⁴`, `B(s) = Bᵣ(s) + 4! e^{κs}/s⁵`
(`T5Hyp23`), as for the Mellin transforms of `I₀²K₀³` and `I₀K₀⁴`.  The recurrence, the functions `t5U`, `t5V`,
`t5Cr`, `t5C`, the growth bounds and the gain of decay are those of `Tw5Max.lean` and are used from there; what is
repeated here is the part that depends on the poles.  Now `Û V̂ = -3!·4! s³ - s⁶ H`, the lattice sum is
`∑ (s + 2m)⁻³` (`Tw5Lat3.lean`), and

**`t5C_eq23`**: `t5C A B s = 3!·4! ∑_{m ∈ ℤ} (s + 2m)⁻³` on `0 < Re s < 3/2`;
**`t5_quad_abstract23`**: `104 A(2)B(2) = 225 (A(4)B(2) + A(2)B(4))` (the lattice sum without its central term is
odd, so the constant term vanishes, and no regular part appears).

Written from `Tw5Max.lean` by a script; the two files differ only where the poles enter.
-/

open Complex Set Filter Topology

namespace Tower.RV5

open Tower.C6

/-! ## The hypotheses and the functions -/

/-- The hypotheses of the abstract theorem for five factors, second pair: `A` with a pole `3!/s⁴`, `B` with a pole
`4!/s⁵`. -/
structure T5Hyp23 (A B Ar Br : ℂ → ℂ) (κ : ℂ) : Prop where
  diffA : DifferentiableOn ℂ A {s | 0 < s.re}
  diffB : DifferentiableOn ℂ B {s | 0 < s.re}
  bddA : ∀ σ₁ σ₂ : ℝ, 0 < σ₁ → ∃ C : ℝ, ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ → ‖A s‖ ≤ C
  bddB : ∀ σ₁ σ₂ : ℝ, 0 < σ₁ → ∃ C : ℝ, ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ → ‖B s‖ ≤ C
  recA : ∀ s : ℂ, 0 < s.re → t5Rec s (A s) (A (s + 2)) (A (s + 4)) (A (s + 6)) = 0
  recB : ∀ s : ℂ, 0 < s.re → t5Rec s (B s) (B (s + 2)) (B (s + 4)) (B (s + 6)) = 0
  diffAr : DifferentiableOn ℂ Ar {s | -2 < s.re}
  diffBr : DifferentiableOn ℂ Br {s | -2 < s.re}
  poleA : ∀ s : ℂ, 0 < s.re → A s = Ar s + 6 * Complex.exp (κ * s) / s ^ 4
  poleB : ∀ s : ℂ, 0 < s.re → B s = Br s + 24 * Complex.exp (κ * s) / s ^ 5

/-- The regular part of `-Û V̂ / s⁶`, as a function of the values `ar = Aᵣ(s)`, `br = Bᵣ(-s)`. -/
noncomputable def t5Hval23 (κ s ar br : ℂ) : ℂ :=
  24 * s * Complex.exp (-(κ * s)) * ar - 6 * s ^ 2 * Complex.exp (κ * s) * br - s ^ 6 * ar * br

/-- The regular part of `-Û V̂ / s⁶`. -/
noncomputable def t5H23 (Ar Br : ℂ → ℂ) (κ s : ℂ) : ℂ := t5Hval23 κ s (Ar s) (Br (-s))

/-- The difference of the two sides of the Casoratian identity, continued to the strip. -/
noncomputable def t5G23 (A B Ar Br : ℂ → ℂ) (κ s : ℂ) : ℂ :=
  t5Cr A B s + t5H23 Ar Br κ s - 144 * t5Lat3 s

/-! ## Differentiability -/

lemma differentiableOn_t5Hval_comp23 {S : Set ℂ} {ar br : ℂ → ℂ} (κ : ℂ)
    (h1 : DifferentiableOn ℂ ar S) (h2 : DifferentiableOn ℂ br S) :
    DifferentiableOn ℂ (fun s => t5Hval23 κ s (ar s) (br s)) S := by
  simp only [t5Hval23]
  fun_prop

section core

variable {A B Ar Br : ℂ → ℂ} {κ : ℂ}

lemma T5Hyp23.shiftA (h : T5Hyp23 A B Ar Br κ) (c : ℂ) (hc : 2 ≤ c.re) :
    DifferentiableOn ℂ (fun s => A (s + c)) twStrip :=
  diffOn_shift h.diffA c (fun s hs => by
    have h1 : (s + c).re = s.re + c.re := by simp
    rw [h1]; linarith [hs.1])

lemma T5Hyp23.shiftB (h : T5Hyp23 A B Ar Br κ) (c : ℂ) (hc : 2 ≤ c.re) :
    DifferentiableOn ℂ (fun s => B (-s + c)) twStrip :=
  diffOn_neg_shift h.diffB c (fun s hs => by
    have h1 : (-s + c).re = -s.re + c.re := by simp
    rw [h1]; linarith [hs.2])

lemma T5Hyp23.diffAr' (h : T5Hyp23 A B Ar Br κ) : DifferentiableOn ℂ Ar twStrip :=
  h.diffAr.mono (fun s hs => by
    have := hs.1
    show -2 < s.re
    linarith)

lemma T5Hyp23.diffBr' (h : T5Hyp23 A B Ar Br κ) : DifferentiableOn ℂ (fun s => Br (-s)) twStrip :=
  h.diffBr.fun_comp (by fun_prop) (fun s hs => by
    have := hs.2
    show -2 < (-s).re
    simp only [Complex.neg_re]
    linarith)

lemma differentiableOn_t5U23 (h : T5Hyp23 A B Ar Br κ) : DifferentiableOn ℂ (t5U A) twStrip :=
  differentiableOn_t5Uhat_comp (h.shiftA 2 (by norm_num)) (h.shiftA 4 (by norm_num))
    (h.shiftA 6 (by norm_num))

lemma differentiableOn_t5V23 (h : T5Hyp23 A B Ar Br κ) : DifferentiableOn ℂ (t5V B) twStrip :=
  differentiableOn_t5Vhat_comp (h.shiftB 2 (by norm_num)) (h.shiftB 4 (by norm_num))
    (h.shiftB 6 (by norm_num))

lemma differentiableOn_t5Cr23 (h : T5Hyp23 A B Ar Br κ) : DifferentiableOn ℂ (t5Cr A B) twStrip :=
  differentiableOn_t5CasReg_comp (h.shiftA 2 (by norm_num)) (h.shiftA 4 (by norm_num))
    (h.shiftB 2 (by norm_num)) (h.shiftB 4 (by norm_num))

lemma differentiableOn_t5H23 (h : T5Hyp23 A B Ar Br κ) :
    DifferentiableOn ℂ (t5H23 Ar Br κ) twStrip :=
  differentiableOn_t5Hval_comp23 κ h.diffAr' h.diffBr'

lemma differentiableOn_t5G23 (h : T5Hyp23 A B Ar Br κ) :
    DifferentiableOn ℂ (t5G23 A B Ar Br κ) twStrip :=
  ((differentiableOn_t5Cr23 h).fun_add (differentiableOn_t5H23 h)).fun_sub
    (differentiableOn_t5Lat3.const_mul 144)

/-! ## Continuation: the identity theorem -/

lemma t5U_eq23 (h : T5Hyp23 A B Ar Br κ) {s : ℂ} (hs : s ∈ twStrip) :
    t5U A s = -(s ^ 6 * Ar s) - 6 * s ^ 2 * Complex.exp (κ * s) := by
  have hf : AnalyticOnNhd ℂ (t5U A) twStrip :=
    (differentiableOn_t5U23 h).analyticOnNhd isOpen_twStrip
  have hgd : DifferentiableOn ℂ (fun s => -(s ^ 6 * Ar s) - 6 * s ^ 2 * Complex.exp (κ * s))
      twStrip := by
    have := h.diffAr'
    fun_prop
  have hg := hgd.analyticOnNhd isOpen_twStrip
  refine hf.eqOn_of_preconnected_of_eventuallyEq hg isPreconnected_twStrip one_mem_twStrip ?_ hs
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  filter_upwards [hopen.mem_nhds (show (0 : ℝ) < (1 : ℂ).re by simp)] with z hz
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp at hz
  have hr := h.recA z hz
  have hp := h.poleA z hz
  have e : z ^ 6 / z ^ 4 = z ^ 2 := by
    rw [div_eq_iff (pow_ne_zero 4 hz0)]; ring
  show t5U A z = -(z ^ 6 * Ar z) - 6 * z ^ 2 * Complex.exp (κ * z)
  rw [t5U, t5Uhat_eq z (A z), hr, hp]
  linear_combination (-6 * Complex.exp (κ * z)) * e

lemma t5V_eq23 (h : T5Hyp23 A B Ar Br κ) {s : ℂ} (hs : s ∈ twStrip) :
    t5V B s = -(s ^ 6 * Br (-s)) + 24 * s * Complex.exp (-(κ * s)) := by
  have hf : AnalyticOnNhd ℂ (t5V B) twStrip :=
    (differentiableOn_t5V23 h).analyticOnNhd isOpen_twStrip
  have hgd : DifferentiableOn ℂ (fun s => -(s ^ 6 * Br (-s)) + 24 * s * Complex.exp (-(κ * s)))
      twStrip := by
    have h1 := h.diffBr'
    have h3 : DifferentiableOn ℂ (fun s : ℂ => s ^ 6) twStrip := by fun_prop
    have h4 : DifferentiableOn ℂ (fun s : ℂ => 24 * s * Complex.exp (-(κ * s))) twStrip := by
      fun_prop
    exact ((h3.fun_mul h1).fun_neg).fun_add h4
  have hg := hgd.analyticOnNhd isOpen_twStrip
  refine hf.eqOn_of_preconnected_of_eventuallyEq hg isPreconnected_twStrip neg_one_mem_twStrip ?_ hs
  have hopen : IsOpen {z : ℂ | z.re < 0} := isOpen_lt Complex.continuous_re continuous_const
  filter_upwards [hopen.mem_nhds (show (-1 : ℂ).re < (0 : ℝ) by simp)] with z hz
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp at hz
  have hz' : 0 < (-z).re := by
    simp only [Complex.neg_re]
    exact neg_pos.mpr hz
  have hr := h.recB (-z) hz'
  have hp := h.poleB (-z) hz'
  have e5 : (-z) ^ 5 = -(z ^ 5) := by ring
  have e : z ^ 6 / -(z ^ 5) = -z := by
    rw [div_neg, neg_inj, div_eq_iff (pow_ne_zero 5 hz0)]; ring
  have eκ : κ * -z = -(κ * z) := mul_neg κ z
  show t5V B z = -(z ^ 6 * Br (-z)) + 24 * z * Complex.exp (-(κ * z))
  rw [t5V, t5Vhat_eq z (B (-z)), hr, hp, e5, eκ]
  linear_combination (-24 * Complex.exp (-(κ * z))) * e

/-- `Û V̂ = -3!·4! s³ - s⁶ H`: the exponentials cancel. -/
lemma t5U_mul_t5V23 (h : T5Hyp23 A B Ar Br κ) {s : ℂ} (hs : s ∈ twStrip) :
    t5U A s * t5V B s = -(144 * s ^ 3) - s ^ 6 * t5H23 Ar Br κ s := by
  rw [t5U_eq23 h hs, t5V_eq23 h hs, t5H23, t5Hval23]
  have he : Complex.exp (κ * s) * Complex.exp (-(κ * s)) = 1 := by
    rw [← Complex.exp_add]; simp
  linear_combination (-(144 * s ^ 3)) * he

/-! ## The two halves of the strip and the period -/

lemma t5G_right23 (h : T5Hyp23 A B Ar Br κ) {s : ℂ} (hs : s ∈ twStrip) (hs0 : 0 < s.re) :
    t5Cr A B s + t5H23 Ar Br κ s = t5C A B s - 144 / s ^ 3 := by
  have hs' : s ≠ 0 := by
    rintro rfl
    simp at hs0
  have h1 := t5Cas_right s (A s) (A (s + 2)) (A (s + 4)) (A (s + 6)) (B (-s + 2))
    (B (-s + 4)) (B (-s + 6)) (h.recA s hs0)
  have h2 := t5U_mul_t5V23 h hs
  simp only [t5U, t5V] at h2
  rw [h2] at h1
  have key : t5C A B s - t5Cr A B s - t5H23 Ar Br κ s = 144 / s ^ 3 := by
    rw [eq_div_iff (pow_ne_zero 3 hs')]
    have h3 : s ^ 3 * ((t5C A B s - t5Cr A B s - t5H23 Ar Br κ s) * s ^ 3) = s ^ 3 * 144 := by
      simp only [t5C, t5Cr]
      linear_combination h1
    exact mul_left_cancel₀ (pow_ne_zero 3 hs') h3
  linear_combination (-1 : ℂ) * key

lemma t5G_left23 (h : T5Hyp23 A B Ar Br κ) {s : ℂ} (hs : s ∈ twStrip) (hs0 : s.re < 0) :
    t5Cr A B s + t5H23 Ar Br κ s = t5C A B (s + 2) - 144 / s ^ 3 := by
  have hs' : s ≠ 0 := by
    rintro rfl
    simp at hs0
  have hneg : 0 < (-s).re := by
    simp only [Complex.neg_re]
    exact neg_pos.mpr hs0
  have h1 := t5Cas_left s (A (s + 2)) (A (s + 4)) (A (s + 6)) (B (-s)) (B (-s + 2))
    (B (-s + 4)) (B (-s + 6)) (h.recB (-s) hneg)
  have h2 := t5U_mul_t5V23 h hs
  simp only [t5U, t5V] at h2
  rw [h2] at h1
  have key : t5C A B (s + 2) - t5Cr A B s - t5H23 Ar Br κ s = 144 / s ^ 3 := by
    rw [eq_div_iff (pow_ne_zero 3 hs')]
    have h3 : s ^ 3 * ((t5C A B (s + 2) - t5Cr A B s - t5H23 Ar Br κ s) * s ^ 3)
        = s ^ 3 * 144 := by
      rw [t5C_shift]
      simp only [t5Cr]
      linear_combination h1
    exact mul_left_cancel₀ (pow_ne_zero 3 hs') h3
  linear_combination (-1 : ℂ) * key

/-- The function `t5G23` has period `2`. -/
lemma t5G_periodic23 (h : T5Hyp23 A B Ar Br κ) {s : ℂ} (hs1 : -(3 / 2 : ℝ) < s.re)
    (hs2 : s.re < -(1 / 2 : ℝ)) : t5G23 A B Ar Br κ (s + 2) = t5G23 A B Ar Br κ s := by
  have hs : s ∈ twStrip := ⟨hs1, by linarith⟩
  have hre : (s + 2).re = s.re + 2 := by simp
  have hs' : s + 2 ∈ twStrip := ⟨by rw [hre]; linarith, by rw [hre]; linarith⟩
  have hR := t5G_right23 h hs' (by rw [hre]; linarith)
  have hL := t5G_left23 h hs (by linarith)
  have hlat := t5Lat3_shift hs hs'
  simp only [t5G23]
  rw [hR, hL]
  linear_combination (-144 : ℂ) * hlat

/-! ## Decay -/

lemma t5G_decay23 (h : T5Hyp23 A B Ar Br κ) :
    ∃ K : ℝ, ∀ s : ℂ, |s.re| ≤ 1 → 1 ≤ |s.im| → ‖t5G23 A B Ar Br κ s‖ * |s.im| ≤ K := by
  obtain ⟨c, hc0, hc⟩ := t5P_bound
  obtain ⟨CA0, hCA0⟩ := h.bddA 1 19 one_pos
  obtain ⟨CB0, hCB0⟩ := h.bddB 1 19 one_pos
  obtain ⟨CF, hCF⟩ := t5Lat3_decay
  have hA2 := t5_boot h.recA hc0 hc (N := 0) (σ := 13) (C := CA0) (by norm_num)
    (fun w h1 h2 _ => by simpa using hCA0 w h1 (by linarith))
  have hA4 := t5_boot h.recA hc0 hc (N := 2) (σ := 7) (C := 3 * c * CA0) (by norm_num)
    (fun w h1 h2 h3 => hA2 w h1 (by linarith) h3)
  have hB2 := t5_boot h.recB hc0 hc (N := 0) (σ := 13) (C := CB0) (by norm_num)
    (fun w h1 h2 _ => by simpa using hCB0 w h1 (by linarith))
  have hB4 := t5_boot h.recB hc0 hc (N := 2) (σ := 7) (C := 3 * c * CB0) (by norm_num)
    (fun w h1 h2 h3 => hB2 w h1 (by linarith) h3)
  set CA : ℝ := 3 * c * (3 * c * CA0) with hCA
  set CB : ℝ := 3 * c * (3 * c * CB0) with hCB
  refine ⟨3 * (c * CA * CB) + 9 * (c * CA) * (c * CB) + 144 * CF, fun s hre him => ?_⟩
  have hs := mem_twStrip_of_abs_re_le hre
  have hre' := abs_le.mp hre
  have ht0 : 0 < |s.im| := by linarith
  have hs0 : s ≠ 0 := by
    rintro rfl
    norm_num at him
  have hsn : ‖s‖ ≠ 0 := norm_ne_zero_iff.mpr hs0
  have hA : ∀ k : ℂ, k.im = 0 → 2 ≤ k.re → k.re ≤ 6 → ‖A (s + k)‖ * |s.im| ^ 4 ≤ CA := by
    intro k hk h1 h2
    have hre2 : (s + k).re = s.re + k.re := by simp
    have him2 : (s + k).im = s.im := by simp [hk]
    have := hA4 (s + k) (by rw [hre2]; linarith [hre'.1]) (by rw [hre2]; linarith [hre'.2])
      (by rw [him2]; exact him)
    rw [him2] at this
    exact this
  have hB : ∀ k : ℂ, k.im = 0 → 2 ≤ k.re → k.re ≤ 6 → ‖B (-s + k)‖ * |s.im| ^ 4 ≤ CB := by
    intro k hk h1 h2
    have hre2 : (-s + k).re = -s.re + k.re := by simp
    have him2 : |(-s + k).im| = |s.im| := by simp [hk]
    have := hB4 (-s + k) (by rw [hre2]; linarith [hre'.2]) (by rw [hre2]; linarith [hre'.1])
      (by rw [him2]; exact him)
    rw [him2] at this
    exact this
  have a1 := hA 2 (by norm_num) (by norm_num) (by norm_num)
  have a2 := hA 4 (by norm_num) (by norm_num) (by norm_num)
  have a3 := hA 6 (by norm_num) (by norm_num) (by norm_num)
  have b1 := hB 2 (by norm_num) (by norm_num) (by norm_num)
  have b2 := hB 4 (by norm_num) (by norm_num) (by norm_num)
  have b3 := hB 6 (by norm_num) (by norm_num) (by norm_num)
  have hP : ∀ k : ℂ, k.im = 0 → 0 ≤ k.re → k.re ≤ 6 →
      ‖t5P1 (s - k)‖ ≤ c * |s.im| ^ 4 ∧ ‖t5P2 (s - k)‖ ≤ c * |s.im| ^ 4 ∧
      ‖t5P3 (s - k)‖ ≤ c * |s.im| ^ 4 := by
    intro k hk h1 h2
    have hre2 : (s - k).re = s.re - k.re := by simp
    have him2 : (s - k).im = s.im := by simp [hk]
    have := hc (s - k) (by rw [hre2, abs_le]; constructor <;> linarith [hre'.1, hre'.2])
      (by rw [him2]; exact him)
    rw [him2] at this
    exact this
  have hP0 := hP 0 (by norm_num) (by norm_num) (by norm_num)
  rw [sub_zero] at hP0
  obtain ⟨p10, p20, p30⟩ := hP0
  obtain ⟨p12, p22, p32⟩ := hP 2 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨p14, p24, p34⟩ := hP 4 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨p16, p26, p36⟩ := hP 6 (by norm_num) (by norm_num) (by norm_num)
  have hCA0' : 0 ≤ CA := le_trans (by positivity) a1
  have hCB0' : 0 ≤ CB := le_trans (by positivity) b1
  have t4 : 0 ≤ |s.im| ^ 4 := by positivity
  have hle4 : |s.im| ≤ |s.im| ^ 4 := le_self_pow₀ him (by norm_num)
  have q3 : ∀ (P a b : ℂ), ‖P‖ ≤ c * |s.im| ^ 4 → ‖a‖ * |s.im| ^ 4 ≤ CA →
      ‖b‖ * |s.im| ^ 4 ≤ CB → ‖P * a * b‖ * |s.im| ≤ c * CA * CB := by
    intro P a b hP ha hb
    have h1 : ‖P * a * b‖ * |s.im| ^ 4 * |s.im| ^ 4
        = ‖P‖ * (‖a‖ * |s.im| ^ 4) * (‖b‖ * |s.im| ^ 4) := by
      rw [norm_mul, norm_mul]; ring
    have h2 : ‖P‖ * (‖a‖ * |s.im| ^ 4) * (‖b‖ * |s.im| ^ 4) ≤ (c * |s.im| ^ 4) * CA * CB :=
      mul_le_mul (mul_le_mul hP ha (by positivity) (mul_nonneg hc0 t4)) hb (by positivity)
        (mul_nonneg (mul_nonneg hc0 t4) hCA0')
    have h3 : ‖P * a * b‖ * |s.im| ^ 4 * |s.im| ^ 4 ≤ c * CA * CB * |s.im| ^ 4 := by
      rw [h1]; linarith
    have h4 : ‖P * a * b‖ * |s.im| ^ 4 ≤ c * CA * CB :=
      le_of_mul_le_mul_right h3 (pow_pos ht0 4)
    exact (mul_le_mul_of_nonneg_left hle4 (norm_nonneg _)).trans h4
  have q2 : ∀ (P a : ℂ) (D : ℝ), ‖P‖ ≤ c * |s.im| ^ 4 → ‖a‖ * |s.im| ^ 4 ≤ D →
      ‖P * a‖ * |s.im| ^ 4 ≤ c * D * |s.im| ^ 4 := by
    intro P a D hP ha
    calc ‖P * a‖ * |s.im| ^ 4 = ‖P‖ * (‖a‖ * |s.im| ^ 4) := by rw [norm_mul]; ring
      _ ≤ (c * |s.im| ^ 4) * D := mul_le_mul hP ha (by positivity) (mul_nonneg hc0 t4)
      _ = c * D * |s.im| ^ 4 := by ring
  have hCr : ‖t5Cr A B s‖ * |s.im| ≤ 3 * (c * CA * CB) := by
    have e : t5Cr A B s = t5P2 (s - 2) * A (s + 2) * B (-s + 2)
        + t5P3 (s - 2) * A (s + 4) * B (-s + 2) + t5P3 (s - 4) * A (s + 2) * B (-s + 4) := by
      simp only [t5Cr, t5CasReg]
    have n1 := q3 _ _ _ p22 a1 b1
    have n2 := q3 _ _ _ p32 a2 b1
    have n3 := q3 _ _ _ p34 a1 b2
    have tri := norm_add₃_le (a := t5P2 (s - 2) * A (s + 2) * B (-s + 2))
      (b := t5P3 (s - 2) * A (s + 4) * B (-s + 2)) (c := t5P3 (s - 4) * A (s + 2) * B (-s + 4))
    rw [e]
    linarith [mul_le_mul_of_nonneg_right tri ht0.le]
  have hU : ‖t5U A s‖ * |s.im| ^ 4 ≤ 3 * (c * CA * |s.im| ^ 4) := by
    have e : t5U A s = t5P1 s * A (s + 2) + t5P2 s * A (s + 4) + t5P3 s * A (s + 6) := by
      simp only [t5U, t5Uhat]
    have n1 := q2 _ _ _ p10 a1
    have n2 := q2 _ _ _ p20 a2
    have n3 := q2 _ _ _ p30 a3
    have tri := norm_add₃_le (a := t5P1 s * A (s + 2)) (b := t5P2 s * A (s + 4))
      (c := t5P3 s * A (s + 6))
    rw [e]
    linarith [mul_le_mul_of_nonneg_right tri t4]
  have hV : ‖t5V B s‖ * |s.im| ^ 4 ≤ 3 * (c * CB * |s.im| ^ 4) := by
    have e : t5V B s = t5P1 (s - 2) * B (-s + 2) + t5P2 (s - 4) * B (-s + 4)
        + t5P3 (s - 6) * B (-s + 6) := by
      simp only [t5V, t5Vhat]
    have n1 := q2 _ _ _ p12 b1
    have n2 := q2 _ _ _ p24 b2
    have n3 := q2 _ _ _ p36 b3
    have tri := norm_add₃_le (a := t5P1 (s - 2) * B (-s + 2)) (b := t5P2 (s - 4) * B (-s + 4))
      (c := t5P3 (s - 6) * B (-s + 6))
    rw [e]
    linarith [mul_le_mul_of_nonneg_right tri t4]
  have hUV : ‖t5U A s * t5V B s / s ^ 6‖ * |s.im| ≤ 9 * (c * CA) * (c * CB) := by
    have hn6 : |s.im| ^ 6 ≤ ‖s‖ ^ 6 := pow_le_pow_left₀ ht0.le (Complex.abs_im_le_norm s) 6
    have h1 : ‖t5U A s * t5V B s / s ^ 6‖ * ‖s‖ ^ 6 = ‖t5U A s‖ * ‖t5V B s‖ := by
      rw [norm_div, norm_mul, norm_pow, div_mul_cancel₀ _ (pow_ne_zero 6 hsn)]
    have h2 : (‖t5U A s‖ * |s.im| ^ 4) * (‖t5V B s‖ * |s.im| ^ 4)
        ≤ (3 * (c * CA * |s.im| ^ 4)) * (3 * (c * CB * |s.im| ^ 4)) :=
      mul_le_mul hU hV (by positivity)
        (by have := mul_nonneg (mul_nonneg hc0 hCA0') t4; linarith)
    have h3 : ‖t5U A s * t5V B s / s ^ 6‖ * |s.im| ^ 6 ≤ ‖t5U A s‖ * ‖t5V B s‖ := by
      rw [← h1]
      exact mul_le_mul_of_nonneg_left hn6 (norm_nonneg _)
    have h4 : ‖t5U A s * t5V B s / s ^ 6‖ * |s.im| ^ 6 * |s.im| ^ 8
        ≤ 9 * (c * CA) * (c * CB) * |s.im| ^ 8 := by
      calc ‖t5U A s * t5V B s / s ^ 6‖ * |s.im| ^ 6 * |s.im| ^ 8
          ≤ (‖t5U A s‖ * ‖t5V B s‖) * |s.im| ^ 8 :=
            mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = (‖t5U A s‖ * |s.im| ^ 4) * (‖t5V B s‖ * |s.im| ^ 4) := by ring
        _ ≤ (3 * (c * CA * |s.im| ^ 4)) * (3 * (c * CB * |s.im| ^ 4)) := h2
        _ = 9 * (c * CA) * (c * CB) * |s.im| ^ 8 := by ring
    have h5 : ‖t5U A s * t5V B s / s ^ 6‖ * |s.im| ^ 6 ≤ 9 * (c * CA) * (c * CB) :=
      le_of_mul_le_mul_right h4 (pow_pos ht0 8)
    have h6 : |s.im| ≤ |s.im| ^ 6 := le_self_pow₀ him (by norm_num)
    calc ‖t5U A s * t5V B s / s ^ 6‖ * |s.im| ≤ ‖t5U A s * t5V B s / s ^ 6‖ * |s.im| ^ 6 :=
          mul_le_mul_of_nonneg_left h6 (norm_nonneg _)
      _ ≤ 9 * (c * CA) * (c * CB) := h5
  have hG : t5G23 A B Ar Br κ s = t5Cr A B s + -(t5U A s * t5V B s / s ^ 6)
      + -(144 * ((s ^ 3)⁻¹ + t5Lat3 s)) := by
    have h2 := t5U_mul_t5V23 h hs
    have e3 : (s ^ 3)⁻¹ * s ^ 6 = s ^ 3 := by
      rw [inv_mul_eq_div, div_eq_iff (pow_ne_zero 3 hs0)]; ring
    have e6 : (-(144 * s ^ 3) - s ^ 6 * t5H23 Ar Br κ s) / s ^ 6
        = -(144 * (s ^ 3)⁻¹) - t5H23 Ar Br κ s := by
      rw [div_eq_iff (pow_ne_zero 6 hs0)]
      linear_combination (144 : ℂ) * e3
    simp only [t5G23]
    rw [h2, e6]
    ring
  have hF := hCF s hre him
  rw [hG]
  have tri := norm_add₃_le (a := t5Cr A B s) (b := -(t5U A s * t5V B s / s ^ 6))
    (c := -(144 * ((s ^ 3)⁻¹ + t5Lat3 s)))
  have e3 : ‖-((144 : ℂ) * ((s ^ 3)⁻¹ + t5Lat3 s))‖ = 144 * ‖(s ^ 3)⁻¹ + t5Lat3 s‖ := by
    rw [norm_neg, norm_mul]; simp
  rw [e3, norm_neg] at tri
  linarith [mul_le_mul_of_nonneg_right tri ht0.le]

/-! ## The maximum modulus principle -/

/-- The function `t5G23` vanishes on the closed strip `|Re s| ≤ 1`. -/
theorem t5G_eq_zero_of_abs_re_le23 (h : T5Hyp23 A B Ar Br κ) {s₁ : ℂ} (hs₁ : |s₁.re| ≤ 1) :
    t5G23 A B Ar Br κ s₁ = 0 := by
  by_contra h0
  have hd := differentiableOn_t5G23 h
  obtain ⟨K, hK⟩ := t5G_decay23 h
  have hε : 0 < ‖t5G23 A B Ar Br κ s₁‖ := norm_pos_iff.mpr h0
  set ε := ‖t5G23 A B Ar Br κ s₁‖ with hεdef
  set T : ℝ := 1 + |K| / ε + |s₁.im| with hT
  have hKε : 0 ≤ |K| / ε := div_nonneg (abs_nonneg K) hε.le
  have hT1 : 1 ≤ T := by
    have := abs_nonneg s₁.im
    linarith
  -- far from the real axis the function is smaller than at `s₁`
  have hfar : ∀ s : ℂ, |s.re| ≤ 1 → T < |s.im| → ‖t5G23 A B Ar Br κ s‖ < ε := by
    intro s hre him
    have ht1 : 1 ≤ |s.im| := by linarith
    have ht0 : 0 < |s.im| := by linarith
    have h1 := hK s hre ht1
    have h2 : |K| < ε * |s.im| := by
      have h3 : |K| / ε < |s.im| := by
        have := abs_nonneg s₁.im
        linarith
      rw [div_lt_iff₀ hε] at h3
      linarith
    have h4 : ‖t5G23 A B Ar Br κ s‖ * |s.im| < ε * |s.im| :=
      lt_of_le_of_lt (h1.trans (le_abs_self K)) h2
    exact lt_of_mul_lt_mul_right h4 ht0.le
  -- a maximum on a rectangle
  have hRc : IsCompact (Icc (-1 : ℝ) 1 ×ℂ Icc (-T) T) := isCompact_Icc.reProdIm isCompact_Icc
  have hR1 : s₁ ∈ Icc (-1 : ℝ) 1 ×ℂ Icc (-T) T := by
    rw [Complex.mem_reProdIm]
    refine ⟨abs_le.mp hs₁, abs_le.mp ?_⟩
    linarith
  have hRsub : Icc (-1 : ℝ) 1 ×ℂ Icc (-T) T ⊆ twStrip := by
    intro s hs
    rw [Complex.mem_reProdIm] at hs
    exact ⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩
  obtain ⟨s₀, hs₀R, hs₀⟩ := hRc.exists_isMaxOn ⟨s₁, hR1⟩ (hd.continuousOn.mono hRsub).norm
  have hs₀' := isMaxOn_iff.mp hs₀
  have h00 : ε ≤ ‖t5G23 A B Ar Br κ s₀‖ := hs₀' s₁ hR1
  -- it is a maximum on the closed strip `|Re s| ≤ 1`
  have hclosed : ∀ s : ℂ, |s.re| ≤ 1 → ‖t5G23 A B Ar Br κ s‖ ≤ ‖t5G23 A B Ar Br κ s₀‖ := by
    intro s hre
    by_cases him : |s.im| ≤ T
    · refine hs₀' s ?_
      rw [Complex.mem_reProdIm]
      exact ⟨abs_le.mp hre, abs_le.mp him⟩
    · exact ((hfar s hre (not_le.mp him)).trans_le h00).le
  -- and on the open strip, by periodicity
  have hopen : ∀ s ∈ twStrip, ‖t5G23 A B Ar Br κ s‖ ≤ ‖t5G23 A B Ar Br κ s₀‖ := by
    intro s hs
    by_cases h1 : 1 < s.re
    · have hre : (s - 2).re = s.re - 2 := by simp
      have hper := t5G_periodic23 h (s := s - 2) (by rw [hre]; linarith) (by rw [hre]; linarith [hs.2])
      rw [sub_add_cancel] at hper
      rw [hper]
      exact hclosed (s - 2) (by rw [hre, abs_le]; constructor <;> linarith [hs.2])
    · by_cases h2 : s.re < -1
      · have hre : (s + 2).re = s.re + 2 := by simp
        have hper := t5G_periodic23 h (s := s) hs.1 (by linarith)
        rw [← hper]
        exact hclosed (s + 2) (by rw [hre, abs_le]; constructor <;> linarith [hs.1])
      · exact hclosed s (by rw [abs_le]; constructor <;> linarith)
  have hs₀S : s₀ ∈ twStrip := hRsub hs₀R
  have hmax : IsMaxOn (norm ∘ t5G23 A B Ar Br κ) twStrip s₀ := isMaxOn_iff.mpr hopen
  have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm isPreconnected_twStrip
    isOpen_twStrip hd hs₀S hmax
  -- contradiction far up the imaginary axis
  have hpt : ((T + 1 : ℝ) : ℂ) * Complex.I ∈ twStrip := by
    refine ⟨?_, ?_⟩ <;> norm_num
  have hval := hconst hpt
  simp only [Function.const_apply] at hval
  have hfar' := hfar (((T + 1 : ℝ) : ℂ) * Complex.I) (by simp) (by
    have : (((T + 1 : ℝ) : ℂ) * Complex.I).im = T + 1 := by simp
    rw [this, abs_of_pos (by linarith)]
    linarith)
  rw [hval] at hfar'
  linarith

/-- The function `t5G23` vanishes on the strip `|Re s| < 3/2`. -/
theorem t5G_eq_zero23 (h : T5Hyp23 A B Ar Br κ) {s : ℂ} (hs : s ∈ twStrip) :
    t5G23 A B Ar Br κ s = 0 := by
  by_cases h1 : 1 < s.re
  · have hre : (s - 2).re = s.re - 2 := by simp
    have hper := t5G_periodic23 h (s := s - 2) (by rw [hre]; linarith) (by rw [hre]; linarith [hs.2])
    rw [sub_add_cancel] at hper
    rw [hper]
    exact t5G_eq_zero_of_abs_re_le23 h (by rw [hre, abs_le]; constructor <;> linarith [hs.2])
  · by_cases h2 : s.re < -1
    · have hre : (s + 2).re = s.re + 2 := by simp
      have hper := t5G_periodic23 h (s := s) hs.1 (by linarith)
      rw [← hper]
      exact t5G_eq_zero_of_abs_re_le23 h (by rw [hre, abs_le]; constructor <;> linarith [hs.1])
    · exact t5G_eq_zero_of_abs_re_le23 h (by rw [abs_le]; constructor <;> linarith)

theorem t5G_zero23 (h : T5Hyp23 A B Ar Br κ) : t5G23 A B Ar Br κ 0 = 0 :=
  t5G_eq_zero_of_abs_re_le23 h (by simp)

/-- **The Casoratian identity for five factors, second pair.**  For `0 < Re s < 3/2`,
`∑_{1 ≤ m ≤ l ≤ 3} Pₗ(s - 2m) A(s + 2l - 2m) B(2m - s) = 3!·4! ∑_{m ∈ ℤ} (s + 2m)⁻³`;
the lattice sum is written as its central term plus `t5Lat3`. -/
theorem t5C_eq23 (h : T5Hyp23 A B Ar Br κ) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 3 / 2) :
    t5C A B s = 144 * ((s ^ 3)⁻¹ + t5Lat3 s) := by
  have hs : s ∈ twStrip := ⟨by linarith, hs1⟩
  have hG := t5G_eq_zero23 h hs
  have hR := t5G_right23 h hs hs0
  simp only [t5G23] at hG
  linear_combination hG - hR

/-- **The constant term of the Casoratian identity**: it vanishes, the lattice sum being odd. -/
theorem t5CasReg_zero_eq23 (h : T5Hyp23 A B Ar Br κ) :
    t5CasReg 0 (A 2) (A 4) (B 2) (B 4) = 0 := by
  have h0 := t5G_zero23 h
  have e : t5G23 A B Ar Br κ 0 = t5CasReg 0 (A 2) (A 4) (B 2) (B 4) := by
    simp only [t5G23, t5Cr, t5H23, t5Hval23, t5Lat3_zero, zero_add, neg_zero, mul_zero,
      Complex.exp_zero]
    ring
  rw [e] at h0
  exact h0

/-- **The quadratic relation for five factors, second pair, abstractly.**  For `A`, `B` the Mellin transforms of
`I₀²K₀³` and `I₀K₀⁴` this is `104 A(2)B(2) = 225 (A(4)B(2) + A(2)B(4))`. -/
theorem t5_quad_abstract23 (h : T5Hyp23 A B Ar Br κ) :
    104 * A 2 * B 2 = 225 * (A 4 * B 2 + A 2 * B 4) := by
  have h1 := t5CasReg_zero_eq23 h
  rw [t5CasReg_zero] at h1
  linear_combination h1

end core

end Tower.RV5
