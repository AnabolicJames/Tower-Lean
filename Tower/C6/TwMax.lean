import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Tower.C6.TwCas8

/-!
# The Casoratian identity at `s = 0`: the analytic core

This file has no Bessel functions.  It takes two functions `A`, `B` of a complex variable with

* `A`, `B` differentiable on `Re s > 0` and bounded on closed vertical strips there,
* the recurrence `∑ₗ Pₗ(s) M(s + 2l) = 0` of `Tower/C6/TwCas8.lean` for `M = A` and `M = B`, on `Re s > 0`,
* the pole at `0`: `A(s) = Aᵣ(s) + 6! e^{κs}/s⁷`, `B(s) = Bᵣ(s) + 8! e^{κs}/s⁹` on `Re s > 0`, with `Aᵣ`, `Bᵣ`
  differentiable on `Re s > -2`,

(`TwHyp`) and proves **`twCasReg_zero_eq`**: `8! Aᵣ(0) = twCasReg 0 (A 2) (A 4) (A 6) (B 2) (B 4) (B 6)`, hence
**`tw_R2_abstract`**: `Aᵣ(0) = (128/35) (B(2)(A(4) - 2A(6)) - (B(4) - 2B(6))A(2))`.
For `A`, `B` the Mellin transforms of `I₀²K₀⁶`, `K₀⁸` this is `R₈,₂ = (128/35) det M₂`.

The proof: the function `twG = twCr + twH + 6!·8!·twLat` is differentiable on the strip `|Re s| < 3/2`
(`differentiableOn_twG`; `twUA_eq`, `twVB_eq` are the identity theorem), it is `2`-periodic (`twG_periodic`, from the
discrete Lagrange identity in its two continued forms and the lattice sum `twLat_shift`), and it tends to `0` at both
ends of the strip (`twG_decay`: boundedness and two uses of the recurrence, `tw_boot`).  By the maximum modulus
principle it vanishes on the strip (`twG_eq_zero`).  On `0 < Re s < 3/2` this is the Casoratian identity itself,
**`twC_eq`**: `twC A B s = -6!·8! ∑_{m ∈ ℤ} (s + 2m)⁻⁷`; at `s = 0` it is the statement above.
-/

open Complex Set Filter Topology

namespace Tower.C6

/-! ## The strip -/

/-- The open strip `|Re s| < 3/2`. -/
def twStrip : Set ℂ := {s | -(3 / 2 : ℝ) < s.re ∧ s.re < 3 / 2}

lemma twStrip_eq : twStrip = {s : ℂ | -(3 / 2 : ℝ) < s.re} ∩ {s : ℂ | s.re < 3 / 2} := rfl

lemma isOpen_twStrip : IsOpen twStrip := by
  rw [twStrip_eq]
  exact (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)

lemma convex_twStrip : Convex ℝ twStrip := by
  rw [twStrip_eq]
  exact (convex_halfSpace_re_gt (-(3 / 2 : ℝ))).inter (convex_halfSpace_re_lt (3 / 2 : ℝ))

lemma isPreconnected_twStrip : IsPreconnected twStrip := convex_twStrip.isPreconnected

lemma mem_twStrip_of_abs_re_le {s : ℂ} (h : |s.re| ≤ 1) : s ∈ twStrip := by
  have h' := abs_le.mp h
  exact ⟨by linarith [h'.1], by linarith [h'.2]⟩

/-! ## The lattice sum -/

/-- `(s + 2(n+1))⁻⁷`. -/
noncomputable def twLp (s : ℂ) (n : ℕ) : ℂ := ((s + 2 * ((n : ℂ) + 1)) ^ 7)⁻¹

/-- `(s - 2(n+1))⁻⁷`. -/
noncomputable def twLq (s : ℂ) (n : ℕ) : ℂ := ((s - 2 * ((n : ℂ) + 1)) ^ 7)⁻¹

/-- `∑_{m ≠ 0} (s + 2m)⁻⁷`: the lattice sum without its central term. -/
noncomputable def twLat (s : ℂ) : ℂ := ∑' n : ℕ, (twLp s n + twLq s n)

lemma summable_inv_succ_pow {p : ℕ} (hp : 1 < p) :
    Summable (fun n : ℕ => (((n : ℝ) + 1) ^ p)⁻¹) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr hp)
  simpa using h

lemma norm_inv_pow7_le {w : ℂ} {x : ℝ} (hx : 0 < x) (hw : x ≤ ‖w‖) :
    ‖(w ^ 7)⁻¹‖ ≤ (x ^ 7)⁻¹ := by
  rw [norm_inv, norm_pow]
  exact inv_anti₀ (pow_pos hx 7) (pow_le_pow_left₀ hx.le hw 7)

lemma norm_inv_pow7_le' {w : ℂ} {x t : ℝ} (hx : 0 < x) (ht : 0 < t) (hw : x ≤ ‖w‖)
    (hw' : t ≤ ‖w‖) : ‖(w ^ 7)⁻¹‖ ≤ (t * x ^ 6)⁻¹ := by
  rw [norm_inv, norm_pow]
  have h : t * x ^ 6 ≤ ‖w‖ ^ 7 := by
    calc t * x ^ 6 ≤ ‖w‖ * ‖w‖ ^ 6 :=
          mul_le_mul hw' (pow_le_pow_left₀ hx.le hw 6) (by positivity) (norm_nonneg w)
      _ = ‖w‖ ^ 7 := by ring
  exact inv_anti₀ (by positivity) h

lemma twLp_lower {s : ℂ} (hs : s ∈ twStrip) (n : ℕ) :
    ((n : ℝ) + 1) / 2 ≤ ‖s + 2 * ((n : ℂ) + 1)‖ := by
  have h1 : (s + 2 * ((n : ℂ) + 1)).re = s.re + 2 * ((n : ℝ) + 1) := by simp
  have h2 := Complex.abs_re_le_norm (s + 2 * ((n : ℂ) + 1))
  rw [h1] at h2
  have h3 := le_abs_self (s.re + 2 * ((n : ℝ) + 1))
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  obtain ⟨hs1, hs2⟩ := hs
  linarith

lemma twLq_lower {s : ℂ} (hs : s ∈ twStrip) (n : ℕ) :
    ((n : ℝ) + 1) / 2 ≤ ‖s - 2 * ((n : ℂ) + 1)‖ := by
  have h1 : (s - 2 * ((n : ℂ) + 1)).re = s.re - 2 * ((n : ℝ) + 1) := by simp
  have h2 := Complex.abs_re_le_norm (s - 2 * ((n : ℂ) + 1))
  rw [h1] at h2
  have h3 := neg_abs_le (s.re - 2 * ((n : ℝ) + 1))
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  obtain ⟨hs1, hs2⟩ := hs
  linarith

lemma twLp_ne {s : ℂ} (hs : s ∈ twStrip) (n : ℕ) : s + 2 * ((n : ℂ) + 1) ≠ 0 := by
  intro h0
  have h := twLp_lower hs n
  rw [h0, norm_zero] at h
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

lemma twLq_ne {s : ℂ} (hs : s ∈ twStrip) (n : ℕ) : s - 2 * ((n : ℂ) + 1) ≠ 0 := by
  intro h0
  have h := twLq_lower hs n
  rw [h0, norm_zero] at h
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

lemma twLp_norm_le {s : ℂ} (hs : s ∈ twStrip) (n : ℕ) :
    ‖twLp s n‖ ≤ 128 * (((n : ℝ) + 1) ^ 7)⁻¹ := by
  have hn : (0 : ℝ) < ((n : ℝ) + 1) / 2 := by positivity
  have h := norm_inv_pow7_le hn (twLp_lower hs n)
  have e : ((((n : ℝ) + 1) / 2) ^ 7)⁻¹ = 128 * (((n : ℝ) + 1) ^ 7)⁻¹ := by
    rw [div_pow, inv_div]; ring
  rw [e] at h
  exact h

lemma twLq_norm_le {s : ℂ} (hs : s ∈ twStrip) (n : ℕ) :
    ‖twLq s n‖ ≤ 128 * (((n : ℝ) + 1) ^ 7)⁻¹ := by
  have hn : (0 : ℝ) < ((n : ℝ) + 1) / 2 := by positivity
  have h := norm_inv_pow7_le hn (twLq_lower hs n)
  have e : ((((n : ℝ) + 1) / 2) ^ 7)⁻¹ = 128 * (((n : ℝ) + 1) ^ 7)⁻¹ := by
    rw [div_pow, inv_div]; ring
  rw [e] at h
  exact h

lemma summable_twLp {s : ℂ} (hs : s ∈ twStrip) : Summable (twLp s) :=
  Summable.of_norm_bounded ((summable_inv_succ_pow (by norm_num : 1 < 7)).mul_left 128)
    (fun n => twLp_norm_le hs n)

lemma summable_twLq {s : ℂ} (hs : s ∈ twStrip) : Summable (twLq s) :=
  Summable.of_norm_bounded ((summable_inv_succ_pow (by norm_num : 1 < 7)).mul_left 128)
    (fun n => twLq_norm_le hs n)

lemma differentiableOn_twLat : DifferentiableOn ℂ twLat twStrip := by
  have hu : Summable (fun n : ℕ => 256 * (((n : ℝ) + 1) ^ 7)⁻¹) :=
    (summable_inv_succ_pow (by norm_num : 1 < 7)).mul_left 256
  have key : DifferentiableOn ℂ (fun w : ℂ => ∑' n : ℕ, (twLp w n + twLq w n)) twStrip := by
    refine Complex.differentiableOn_tsum_of_summable_norm hu (fun n => ?_) isOpen_twStrip
      (fun n w hw => ?_)
    · have h1 : DifferentiableOn ℂ (fun w : ℂ => twLp w n) twStrip := by
        unfold twLp
        exact DifferentiableOn.fun_inv (by fun_prop) (fun w hw => pow_ne_zero 7 (twLp_ne hw n))
      have h2 : DifferentiableOn ℂ (fun w : ℂ => twLq w n) twStrip := by
        unfold twLq
        exact DifferentiableOn.fun_inv (by fun_prop) (fun w hw => pow_ne_zero 7 (twLq_ne hw n))
      exact h1.fun_add h2
    · calc ‖twLp w n + twLq w n‖ ≤ ‖twLp w n‖ + ‖twLq w n‖ := norm_add_le _ _
        _ ≤ 128 * (((n : ℝ) + 1) ^ 7)⁻¹ + 128 * (((n : ℝ) + 1) ^ 7)⁻¹ :=
            add_le_add (twLp_norm_le hw n) (twLq_norm_le hw n)
        _ = 256 * (((n : ℝ) + 1) ^ 7)⁻¹ := by ring
  exact key

lemma twLat_zero : twLat 0 = 0 := by
  have h : ∀ n : ℕ, twLp 0 n + twLq 0 n = 0 := by
    intro n
    simp only [twLp, twLq, zero_add, zero_sub]
    rw [show (-(2 * ((n : ℂ) + 1))) ^ 7 = -(2 * ((n : ℂ) + 1)) ^ 7 by ring, inv_neg]
    ring
  simp [twLat, h]

/-- The lattice sum with its central term is `2`-periodic. -/
lemma twLat_shift {s : ℂ} (hs : s ∈ twStrip) (hs2 : s + 2 ∈ twStrip) :
    ((s + 2) ^ 7)⁻¹ + twLat (s + 2) = (s ^ 7)⁻¹ + twLat s := by
  have hp := summable_twLp hs
  have hq := summable_twLq hs
  have hp2 := summable_twLp hs2
  have hq2 := summable_twLq hs2
  have e1 : ∀ n : ℕ, twLp (s + 2) n = twLp s (n + 1) := by
    intro n
    simp only [twLp]
    rw [show s + 2 + 2 * ((n : ℂ) + 1) = s + 2 * (((n + 1 : ℕ) : ℂ) + 1) by push_cast; ring]
  have e2 : ∀ n : ℕ, twLq (s + 2) (n + 1) = twLq s n := by
    intro n
    simp only [twLq]
    rw [show s + 2 - 2 * (((n + 1 : ℕ) : ℂ) + 1) = s - 2 * ((n : ℂ) + 1) by push_cast; ring]
  have e3 : twLq (s + 2) 0 = (s ^ 7)⁻¹ := by
    simp only [twLq]
    rw [show s + 2 - 2 * (((0 : ℕ) : ℂ) + 1) = s by push_cast; ring]
  have e4 : twLp s 0 = ((s + 2) ^ 7)⁻¹ := by
    simp only [twLp]
    rw [show s + 2 * (((0 : ℕ) : ℂ) + 1) = s + 2 by push_cast; ring]
  have h1 : ∑' n, twLp (s + 2) n = ∑' n, twLp s (n + 1) := tsum_congr e1
  have h2 : ∑' n, twLp s n = twLp s 0 + ∑' n, twLp s (n + 1) := hp.tsum_eq_zero_add
  have h3 : ∑' n, twLq (s + 2) n = twLq (s + 2) 0 + ∑' n, twLq (s + 2) (n + 1) :=
    hq2.tsum_eq_zero_add
  have h4 : ∑' n, twLq (s + 2) (n + 1) = ∑' n, twLq s n := tsum_congr e2
  have h5 : twLat (s + 2) = ∑' n, twLp (s + 2) n + ∑' n, twLq (s + 2) n := hp2.tsum_add hq2
  have h6 : twLat s = ∑' n, twLp s n + ∑' n, twLq s n := hp.tsum_add hq
  rw [h5, h6, h1, h2, h3, h4, e3, e4]
  ring

/-- The lattice sum with its central term decays at both ends of the strip. -/
lemma twLat_decay : ∃ CF : ℝ, ∀ s : ℂ, |s.re| ≤ 1 → 1 ≤ |s.im| →
    ‖(s ^ 7)⁻¹ + twLat s‖ * |s.im| ≤ CF := by
  refine ⟨1 + 128 * ∑' n : ℕ, (((n : ℝ) + 1) ^ 6)⁻¹, fun s hre him => ?_⟩
  have hs := mem_twStrip_of_abs_re_le hre
  have ht0 : 0 < |s.im| := by linarith
  have hZ := (summable_inv_succ_pow (by norm_num : 1 < 6)).hasSum
  -- the central term
  have hc : ‖(s ^ 7)⁻¹‖ * |s.im| ≤ 1 := by
    have h1 : ‖(s ^ 7)⁻¹‖ ≤ (|s.im| ^ 7)⁻¹ := norm_inv_pow7_le ht0 (Complex.abs_im_le_norm s)
    have h2 : (|s.im| ^ 7)⁻¹ * |s.im| ≤ 1 := by
      rw [inv_mul_le_iff₀ (pow_pos ht0 7), mul_one]
      exact le_self_pow₀ him (by norm_num)
    calc ‖(s ^ 7)⁻¹‖ * |s.im| ≤ (|s.im| ^ 7)⁻¹ * |s.im| := mul_le_mul_of_nonneg_right h1 ht0.le
      _ ≤ 1 := h2
  -- the rest
  have hterm : ∀ n : ℕ, ‖twLp s n + twLq s n‖ ≤ 128 / |s.im| * (((n : ℝ) + 1) ^ 6)⁻¹ := by
    intro n
    have hn : (0 : ℝ) < ((n : ℝ) + 1) / 2 := by positivity
    have e : (|s.im| * (((n : ℝ) + 1) / 2) ^ 6)⁻¹ = 64 / |s.im| * (((n : ℝ) + 1) ^ 6)⁻¹ := by
      rw [div_pow, mul_inv, inv_div]; ring
    have hip : (s + 2 * ((n : ℂ) + 1)).im = s.im := by simp
    have hiq : (s - 2 * ((n : ℂ) + 1)).im = s.im := by simp
    have hp' : |s.im| ≤ ‖s + 2 * ((n : ℂ) + 1)‖ := by
      have := Complex.abs_im_le_norm (s + 2 * ((n : ℂ) + 1))
      rwa [hip] at this
    have hq' : |s.im| ≤ ‖s - 2 * ((n : ℂ) + 1)‖ := by
      have := Complex.abs_im_le_norm (s - 2 * ((n : ℂ) + 1))
      rwa [hiq] at this
    have hp : ‖twLp s n‖ ≤ 64 / |s.im| * (((n : ℝ) + 1) ^ 6)⁻¹ := by
      have h := norm_inv_pow7_le' hn ht0 (twLp_lower hs n) hp'
      rw [e] at h
      exact h
    have hq : ‖twLq s n‖ ≤ 64 / |s.im| * (((n : ℝ) + 1) ^ 6)⁻¹ := by
      have h := norm_inv_pow7_le' hn ht0 (twLq_lower hs n) hq'
      rw [e] at h
      exact h
    calc ‖twLp s n + twLq s n‖ ≤ ‖twLp s n‖ + ‖twLq s n‖ := norm_add_le _ _
      _ ≤ 64 / |s.im| * (((n : ℝ) + 1) ^ 6)⁻¹ + 64 / |s.im| * (((n : ℝ) + 1) ^ 6)⁻¹ :=
          add_le_add hp hq
      _ = 128 / |s.im| * (((n : ℝ) + 1) ^ 6)⁻¹ := by ring
  have hl : ‖twLat s‖ ≤ 128 / |s.im| * ∑' n : ℕ, (((n : ℝ) + 1) ^ 6)⁻¹ :=
    tsum_of_norm_bounded (hZ.mul_left (128 / |s.im|)) hterm
  have hl' : ‖twLat s‖ * |s.im| ≤ 128 * ∑' n : ℕ, (((n : ℝ) + 1) ^ 6)⁻¹ := by
    have e : (128 / |s.im| * ∑' n : ℕ, (((n : ℝ) + 1) ^ 6)⁻¹) * |s.im|
        = 128 * ∑' n : ℕ, (((n : ℝ) + 1) ^ 6)⁻¹ := by
      rw [mul_assoc, mul_comm _ |s.im|, ← mul_assoc, div_mul_cancel₀ _ ht0.ne']
    rw [← e]
    exact mul_le_mul_of_nonneg_right hl ht0.le
  calc ‖(s ^ 7)⁻¹ + twLat s‖ * |s.im| ≤ (‖(s ^ 7)⁻¹‖ + ‖twLat s‖) * |s.im| :=
        mul_le_mul_of_nonneg_right (norm_add_le _ _) ht0.le
    _ = ‖(s ^ 7)⁻¹‖ * |s.im| + ‖twLat s‖ * |s.im| := by ring
    _ ≤ 1 + 128 * ∑' n : ℕ, (((n : ℝ) + 1) ^ 6)⁻¹ := add_le_add hc hl'

/-! ## Growth of the coefficients -/

lemma norm_poly7_le (a0 a1 a2 a3 a4 a5 a6 a7 w : ℂ) (X : ℝ) (hX : 1 ≤ X) (hw : ‖w‖ ≤ X) :
    ‖a7 * w ^ 7 + a6 * w ^ 6 + a5 * w ^ 5 + a4 * w ^ 4 + a3 * w ^ 3 + a2 * w ^ 2 + a1 * w ^ 1
        + a0 * w ^ 0‖
      ≤ (‖a7‖ + ‖a6‖ + ‖a5‖ + ‖a4‖ + ‖a3‖ + ‖a2‖ + ‖a1‖ + ‖a0‖) * X ^ 7 := by
  have hm : ∀ (a : ℂ) (j : ℕ), j ≤ 7 → ‖a * w ^ j‖ ≤ ‖a‖ * X ^ 7 := by
    intro a j hj
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (norm_nonneg w) hw j).trans (pow_le_pow_right₀ hX hj)) (norm_nonneg a)
  have h7 := hm a7 7 le_rfl
  have h6 := hm a6 6 (by norm_num)
  have h5 := hm a5 5 (by norm_num)
  have h4 := hm a4 4 (by norm_num)
  have h3 := hm a3 3 (by norm_num)
  have h2 := hm a2 2 (by norm_num)
  have h1 := hm a1 1 (by norm_num)
  have h0 := hm a0 0 (by norm_num)
  have t1 := norm_add_le (a7 * w ^ 7) (a6 * w ^ 6)
  have t2 := norm_add_le (a7 * w ^ 7 + a6 * w ^ 6) (a5 * w ^ 5)
  have t3 := norm_add_le (a7 * w ^ 7 + a6 * w ^ 6 + a5 * w ^ 5) (a4 * w ^ 4)
  have t4 := norm_add_le (a7 * w ^ 7 + a6 * w ^ 6 + a5 * w ^ 5 + a4 * w ^ 4) (a3 * w ^ 3)
  have t5 := norm_add_le (a7 * w ^ 7 + a6 * w ^ 6 + a5 * w ^ 5 + a4 * w ^ 4 + a3 * w ^ 3)
    (a2 * w ^ 2)
  have t6 := norm_add_le
    (a7 * w ^ 7 + a6 * w ^ 6 + a5 * w ^ 5 + a4 * w ^ 4 + a3 * w ^ 3 + a2 * w ^ 2) (a1 * w ^ 1)
  have t7 := norm_add_le
    (a7 * w ^ 7 + a6 * w ^ 6 + a5 * w ^ 5 + a4 * w ^ 4 + a3 * w ^ 3 + a2 * w ^ 2 + a1 * w ^ 1)
    (a0 * w ^ 0)
  linarith

lemma twP1_growth : ∃ c : ℝ, 0 ≤ c ∧ ∀ (w : ℂ) (X : ℝ), 1 ≤ X → ‖w‖ ≤ X →
    ‖twP1 w‖ ≤ c * X ^ 7 := by
  refine ⟨‖(120 : ℂ)‖ + ‖(840 : ℂ)‖ + ‖(3024 : ℂ)‖ + ‖(6720 : ℂ)‖ + ‖(9600 : ℂ)‖ + ‖(8640 : ℂ)‖
    + ‖(4480 : ℂ)‖ + ‖(1024 : ℂ)‖, by positivity, fun w X hX hw => ?_⟩
  have e : twP1 w = 120 * w ^ 7 + 840 * w ^ 6 + 3024 * w ^ 5 + 6720 * w ^ 4 + 9600 * w ^ 3
      + 8640 * w ^ 2 + 4480 * w ^ 1 + 1024 * w ^ 0 := by
    simp only [twP1]; ring
  rw [e]
  exact norm_poly7_le 1024 4480 8640 9600 6720 3024 840 120 w X hX hw

lemma twP2_growth : ∃ c : ℝ, 0 ≤ c ∧ ∀ (w : ℂ) (X : ℝ), 1 ≤ X → ‖w‖ ≤ X →
    ‖twP2 w‖ ≤ c * X ^ 7 := by
  refine ⟨‖(0 : ℂ)‖ + ‖(0 : ℂ)‖ + ‖(-4368 : ℂ)‖ + ‖(-43680 : ℂ)‖ + ‖(-192240 : ℂ)‖
    + ‖(-454560 : ℂ)‖ + ‖(-568704 : ℂ)‖ + ‖(-297984 : ℂ)‖, by positivity, fun w X hX hw => ?_⟩
  have e : twP2 w = 0 * w ^ 7 + 0 * w ^ 6 + (-4368) * w ^ 5 + (-43680) * w ^ 4 + (-192240) * w ^ 3
      + (-454560) * w ^ 2 + (-568704) * w ^ 1 + (-297984) * w ^ 0 := by
    simp only [twP2]; ring
  rw [e]
  exact norm_poly7_le (-297984) (-568704) (-454560) (-192240) (-43680) (-4368) 0 0 w X hX hw

lemma twP3_growth : ∃ c : ℝ, 0 ≤ c ∧ ∀ (w : ℂ) (X : ℝ), 1 ≤ X → ‖w‖ ≤ X →
    ‖twP3 w‖ ≤ c * X ^ 7 := by
  refine ⟨‖(0 : ℂ)‖ + ‖(0 : ℂ)‖ + ‖(0 : ℂ)‖ + ‖(0 : ℂ)‖ + ‖(52480 : ℂ)‖ + ‖(472320 : ℂ)‖
    + ‖(1511936 : ℂ)‖ + ‖(1701888 : ℂ)‖, by positivity, fun w X hX hw => ?_⟩
  have e : twP3 w = 0 * w ^ 7 + 0 * w ^ 6 + 0 * w ^ 5 + 0 * w ^ 4 + 52480 * w ^ 3
      + 472320 * w ^ 2 + 1511936 * w ^ 1 + 1701888 * w ^ 0 := by
    simp only [twP3]; ring
  rw [e]
  exact norm_poly7_le 1701888 1511936 472320 52480 0 0 0 0 w X hX hw

lemma twP4_growth : ∃ c : ℝ, 0 ≤ c ∧ ∀ (w : ℂ) (X : ℝ), 1 ≤ X → ‖w‖ ≤ X →
    ‖twP4 w‖ ≤ c * X ^ 7 := by
  refine ⟨‖(0 : ℂ)‖ + ‖(0 : ℂ)‖ + ‖(0 : ℂ)‖ + ‖(0 : ℂ)‖ + ‖(0 : ℂ)‖ + ‖(0 : ℂ)‖
    + ‖(-147456 : ℂ)‖ + ‖(-589824 : ℂ)‖, by positivity, fun w X hX hw => ?_⟩
  have e : twP4 w = 0 * w ^ 7 + 0 * w ^ 6 + 0 * w ^ 5 + 0 * w ^ 4 + 0 * w ^ 3
      + 0 * w ^ 2 + (-147456) * w ^ 1 + (-589824) * w ^ 0 := by
    simp only [twP4]; ring
  rw [e]
  exact norm_poly7_le (-589824) (-147456) 0 0 0 0 0 0 w X hX hw

/-- All four coefficients are `O(|Im w|⁷)` on a vertical strip. -/
lemma twP_bound : ∃ c : ℝ, 0 ≤ c ∧ ∀ w : ℂ, |w.re| ≤ 26 → 1 ≤ |w.im| →
    ‖twP1 w‖ ≤ c * |w.im| ^ 7 ∧ ‖twP2 w‖ ≤ c * |w.im| ^ 7 ∧
    ‖twP3 w‖ ≤ c * |w.im| ^ 7 ∧ ‖twP4 w‖ ≤ c * |w.im| ^ 7 := by
  obtain ⟨c1, h10, h1⟩ := twP1_growth
  obtain ⟨c2, h20, h2⟩ := twP2_growth
  obtain ⟨c3, h30, h3⟩ := twP3_growth
  obtain ⟨c4, h40, h4⟩ := twP4_growth
  refine ⟨(c1 + c2 + c3 + c4) * 27 ^ 7, by positivity, fun w hre him => ?_⟩
  have ht0 : 0 ≤ |w.im| := abs_nonneg _
  have hX : (1 : ℝ) ≤ 27 * |w.im| := by linarith
  have hw : ‖w‖ ≤ 27 * |w.im| := by
    have := Complex.norm_le_abs_re_add_abs_im w
    linarith
  have e : (27 * |w.im|) ^ 7 = 27 ^ 7 * |w.im| ^ 7 := by ring
  have hpow : (0 : ℝ) ≤ 27 ^ 7 * |w.im| ^ 7 := by positivity
  have b1 := h1 w _ hX hw
  have b2 := h2 w _ hX hw
  have b3 := h3 w _ hX hw
  have b4 := h4 w _ hX hw
  rw [e] at b1 b2 b3 b4
  have g1 : c1 * (27 ^ 7 * |w.im| ^ 7) ≤ (c1 + c2 + c3 + c4) * (27 ^ 7 * |w.im| ^ 7) :=
    mul_le_mul_of_nonneg_right (by linarith) hpow
  have g2 : c2 * (27 ^ 7 * |w.im| ^ 7) ≤ (c1 + c2 + c3 + c4) * (27 ^ 7 * |w.im| ^ 7) :=
    mul_le_mul_of_nonneg_right (by linarith) hpow
  have g3 : c3 * (27 ^ 7 * |w.im| ^ 7) ≤ (c1 + c2 + c3 + c4) * (27 ^ 7 * |w.im| ^ 7) :=
    mul_le_mul_of_nonneg_right (by linarith) hpow
  have g4 : c4 * (27 ^ 7 * |w.im| ^ 7) ≤ (c1 + c2 + c3 + c4) * (27 ^ 7 * |w.im| ^ 7) :=
    mul_le_mul_of_nonneg_right (by linarith) hpow
  have e' : (c1 + c2 + c3 + c4) * 27 ^ 7 * |w.im| ^ 7
      = (c1 + c2 + c3 + c4) * (27 ^ 7 * |w.im| ^ 7) := by ring
  rw [e']
  exact ⟨b1.trans g1, b2.trans g2, b3.trans g3, b4.trans g4⟩

/-! ## The recurrence gains two powers of decay -/

lemma tw_boot {M : ℂ → ℂ}
    (hrec : ∀ z : ℂ, 0 < z.re →
      twRec z (M z) (M (z + 2)) (M (z + 4)) (M (z + 6)) (M (z + 8)) = 0)
    {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ w : ℂ, |w.re| ≤ 26 → 1 ≤ |w.im| →
      ‖twP1 w‖ ≤ c * |w.im| ^ 7 ∧ ‖twP2 w‖ ≤ c * |w.im| ^ 7 ∧
      ‖twP3 w‖ ≤ c * |w.im| ^ 7 ∧ ‖twP4 w‖ ≤ c * |w.im| ^ 7)
    {N : ℕ} {σ C : ℝ} (hσ : σ ≤ 26)
    (hM : ∀ w : ℂ, 1 ≤ w.re → w.re ≤ σ + 8 → 1 ≤ |w.im| → ‖M w‖ * |w.im| ^ N ≤ C) :
    ∀ z : ℂ, 1 ≤ z.re → z.re ≤ σ → 1 ≤ |z.im| → ‖M z‖ * |z.im| ^ (N + 2) ≤ 4 * c * C := by
  intro z hz1 hz2 ht
  have ht0 : 0 < |z.im| := by linarith
  obtain ⟨p1, p2, p3, p4⟩ := hc z (by rw [abs_le]; constructor <;> linarith) ht
  have hw : ∀ k : ℂ, k.im = 0 → 1 ≤ (z + k).re → (z + k).re ≤ σ + 8 →
      ‖M (z + k)‖ * |z.im| ^ N ≤ C := by
    intro k hk h1 h2
    have him : (z + k).im = z.im := by simp [hk]
    have h := hM (z + k) h1 h2 (by rw [him]; exact ht)
    rw [him] at h
    exact h
  have r2 : (z + 2).re = z.re + 2 := by simp
  have r4 : (z + 4).re = z.re + 4 := by simp
  have r6 : (z + 6).re = z.re + 6 := by simp
  have r8 : (z + 8).re = z.re + 8 := by simp
  have m1 := hw 2 (by simp) (by rw [r2]; linarith) (by rw [r2]; linarith)
  have m2 := hw 4 (by simp) (by rw [r4]; linarith) (by rw [r4]; linarith)
  have m3 := hw 6 (by simp) (by rw [r6]; linarith) (by rw [r6]; linarith)
  have m4 := hw 8 (by simp) (by rw [r8]; linarith) (by rw [r8]; linarith)
  have hz9 : z ^ 9 * M z = twP1 z * M (z + 2) + twP2 z * M (z + 4) + twP3 z * M (z + 6)
      + twP4 z * M (z + 8) := by
    have h := hrec z (by linarith)
    simp only [twRec, twP0] at h
    linear_combination (-1 : ℂ) * h
  have h1 : |z.im| ^ 9 * ‖M z‖ ≤ ‖twP1 z‖ * ‖M (z + 2)‖ + ‖twP2 z‖ * ‖M (z + 4)‖
      + ‖twP3 z‖ * ‖M (z + 6)‖ + ‖twP4 z‖ * ‖M (z + 8)‖ := by
    calc |z.im| ^ 9 * ‖M z‖ ≤ ‖z‖ ^ 9 * ‖M z‖ :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ ht0.le (Complex.abs_im_le_norm z) 9) (norm_nonneg _)
      _ = ‖z ^ 9 * M z‖ := by rw [norm_mul, norm_pow]
      _ = ‖twP1 z * M (z + 2) + twP2 z * M (z + 4) + twP3 z * M (z + 6)
            + twP4 z * M (z + 8)‖ := by rw [hz9]
      _ ≤ ‖twP1 z * M (z + 2)‖ + ‖twP2 z * M (z + 4)‖ + ‖twP3 z * M (z + 6)‖
            + ‖twP4 z * M (z + 8)‖ := norm_add₄_le
      _ = _ := by simp only [norm_mul]
  have hN : 0 ≤ |z.im| ^ N := by positivity
  have h7 : 0 < |z.im| ^ 7 := by positivity
  have q : ∀ (P m : ℝ), 0 ≤ m → P ≤ c * |z.im| ^ 7 → m * |z.im| ^ N ≤ C →
      P * m * |z.im| ^ N ≤ c * C * |z.im| ^ 7 := by
    intro P m hm hP hmC
    have hmN : 0 ≤ m * |z.im| ^ N := mul_nonneg hm hN
    calc P * m * |z.im| ^ N = P * (m * |z.im| ^ N) := by ring
      _ ≤ (c * |z.im| ^ 7) * (m * |z.im| ^ N) := mul_le_mul_of_nonneg_right hP hmN
      _ ≤ (c * |z.im| ^ 7) * C := mul_le_mul_of_nonneg_left hmC (mul_nonneg hc0 h7.le)
      _ = c * C * |z.im| ^ 7 := by ring
  have q1 := q _ _ (norm_nonneg (M (z + 2))) p1 m1
  have q2 := q _ _ (norm_nonneg (M (z + 4))) p2 m2
  have q3 := q _ _ (norm_nonneg (M (z + 6))) p3 m3
  have q4 := q _ _ (norm_nonneg (M (z + 8))) p4 m4
  have h2 : ‖M z‖ * |z.im| ^ (N + 2) * |z.im| ^ 7 ≤ 4 * c * C * |z.im| ^ 7 := by
    calc ‖M z‖ * |z.im| ^ (N + 2) * |z.im| ^ 7 = (|z.im| ^ 9 * ‖M z‖) * |z.im| ^ N := by ring
      _ ≤ (‖twP1 z‖ * ‖M (z + 2)‖ + ‖twP2 z‖ * ‖M (z + 4)‖ + ‖twP3 z‖ * ‖M (z + 6)‖
            + ‖twP4 z‖ * ‖M (z + 8)‖) * |z.im| ^ N := mul_le_mul_of_nonneg_right h1 hN
      _ = ‖twP1 z‖ * ‖M (z + 2)‖ * |z.im| ^ N + ‖twP2 z‖ * ‖M (z + 4)‖ * |z.im| ^ N
            + ‖twP3 z‖ * ‖M (z + 6)‖ * |z.im| ^ N + ‖twP4 z‖ * ‖M (z + 8)‖ * |z.im| ^ N := by ring
      _ ≤ c * C * |z.im| ^ 7 + c * C * |z.im| ^ 7 + c * C * |z.im| ^ 7 + c * C * |z.im| ^ 7 := by
          linarith
      _ = 4 * c * C * |z.im| ^ 7 := by ring
  exact le_of_mul_le_mul_right h2 h7

/-! ## The hypotheses and the functions -/

/-- The hypotheses of the abstract theorem. -/
structure TwHyp (A B Ar Br : ℂ → ℂ) (κ : ℂ) : Prop where
  diffA : DifferentiableOn ℂ A {s | 0 < s.re}
  diffB : DifferentiableOn ℂ B {s | 0 < s.re}
  bddA : ∀ σ₁ σ₂ : ℝ, 0 < σ₁ → ∃ C : ℝ, ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ → ‖A s‖ ≤ C
  bddB : ∀ σ₁ σ₂ : ℝ, 0 < σ₁ → ∃ C : ℝ, ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ → ‖B s‖ ≤ C
  recA : ∀ s : ℂ, 0 < s.re → twRec s (A s) (A (s + 2)) (A (s + 4)) (A (s + 6)) (A (s + 8)) = 0
  recB : ∀ s : ℂ, 0 < s.re → twRec s (B s) (B (s + 2)) (B (s + 4)) (B (s + 6)) (B (s + 8)) = 0
  diffAr : DifferentiableOn ℂ Ar {s | -2 < s.re}
  diffBr : DifferentiableOn ℂ Br {s | -2 < s.re}
  poleA : ∀ s : ℂ, 0 < s.re → A s = Ar s + 720 * Complex.exp (κ * s) / s ^ 7
  poleB : ∀ s : ℂ, 0 < s.re → B s = Br s + 40320 * Complex.exp (κ * s) / s ^ 9

/-- `Û(s) = ∑_{l ≥ 1} Pₗ(s) A(s + 2l)`. -/
noncomputable def twUA (A : ℂ → ℂ) (s : ℂ) : ℂ :=
  twUhat s (A (s + 2)) (A (s + 4)) (A (s + 6)) (A (s + 8))

/-- `V̂(s) = ∑_{l ≥ 1} Pₗ(s - 2l) B(2l - s)`. -/
noncomputable def twVB (B : ℂ → ℂ) (s : ℂ) : ℂ :=
  twVhat s (B (-s + 2)) (B (-s + 4)) (B (-s + 6)) (B (-s + 8))

/-- The part of the Casoratian without `A(s)`. -/
noncomputable def twCr (A B : ℂ → ℂ) (s : ℂ) : ℂ :=
  twCasReg s (A (s + 2)) (A (s + 4)) (A (s + 6)) (B (-s + 2)) (B (-s + 4)) (B (-s + 6))

/-- The Casoratian, where every argument is in the right half-plane. -/
noncomputable def twC (A B : ℂ → ℂ) (s : ℂ) : ℂ :=
  twCas s (A s) (A (s + 2)) (A (s + 4)) (A (s + 6)) (B (-s + 2)) (B (-s + 4)) (B (-s + 6))
    (B (-s + 8))

/-- The regular part of `Û V̂ / s⁹`, as a function of the values `ar = Aᵣ(s)`, `br = Bᵣ(-s)`. -/
noncomputable def twHval (κ s ar br : ℂ) : ℂ :=
  720 * s ^ 2 * Complex.exp (κ * s) * br - 40320 * Complex.exp (-(κ * s)) * ar + s ^ 9 * ar * br

/-- The regular part of `Û V̂ / s⁹`. -/
noncomputable def twH (Ar Br : ℂ → ℂ) (κ s : ℂ) : ℂ := twHval κ s (Ar s) (Br (-s))

/-- The difference of the two sides of the Casoratian identity, continued to the strip. -/
noncomputable def twG (A B Ar Br : ℂ → ℂ) (κ s : ℂ) : ℂ :=
  twCr A B s + twH Ar Br κ s + 29030400 * twLat s

/-! ## Differentiability -/

lemma differentiableOn_twUhat_comp {S : Set ℂ} {a1 a2 a3 a4 : ℂ → ℂ}
    (h1 : DifferentiableOn ℂ a1 S) (h2 : DifferentiableOn ℂ a2 S) (h3 : DifferentiableOn ℂ a3 S)
    (h4 : DifferentiableOn ℂ a4 S) :
    DifferentiableOn ℂ (fun s => twUhat s (a1 s) (a2 s) (a3 s) (a4 s)) S := by
  simp only [twUhat, twP1, twP2, twP3, twP4]
  fun_prop

lemma differentiableOn_twVhat_comp {S : Set ℂ} {b1 b2 b3 b4 : ℂ → ℂ}
    (h1 : DifferentiableOn ℂ b1 S) (h2 : DifferentiableOn ℂ b2 S) (h3 : DifferentiableOn ℂ b3 S)
    (h4 : DifferentiableOn ℂ b4 S) :
    DifferentiableOn ℂ (fun s => twVhat s (b1 s) (b2 s) (b3 s) (b4 s)) S := by
  simp only [twVhat, twP1, twP2, twP3, twP4]
  fun_prop

lemma differentiableOn_twCasReg_comp {S : Set ℂ} {a1 a2 a3 b1 b2 b3 : ℂ → ℂ}
    (h1 : DifferentiableOn ℂ a1 S) (h2 : DifferentiableOn ℂ a2 S) (h3 : DifferentiableOn ℂ a3 S)
    (k1 : DifferentiableOn ℂ b1 S) (k2 : DifferentiableOn ℂ b2 S) (k3 : DifferentiableOn ℂ b3 S) :
    DifferentiableOn ℂ (fun s => twCasReg s (a1 s) (a2 s) (a3 s) (b1 s) (b2 s) (b3 s)) S := by
  simp only [twCasReg, twP2, twP3, twP4]
  fun_prop

lemma differentiableOn_twHval_comp {S : Set ℂ} {ar br : ℂ → ℂ} (κ : ℂ)
    (h1 : DifferentiableOn ℂ ar S) (h2 : DifferentiableOn ℂ br S) :
    DifferentiableOn ℂ (fun s => twHval κ s (ar s) (br s)) S := by
  simp only [twHval]
  fun_prop

lemma diffOn_shift {F : ℂ → ℂ} {r : ℝ} (hF : DifferentiableOn ℂ F {s | r < s.re}) (c : ℂ)
    {S : Set ℂ} (hS : ∀ s ∈ S, r < (s + c).re) : DifferentiableOn ℂ (fun s => F (s + c)) S :=
  hF.fun_comp (by fun_prop) (fun s hs => hS s hs)

lemma diffOn_neg_shift {F : ℂ → ℂ} {r : ℝ} (hF : DifferentiableOn ℂ F {s | r < s.re}) (c : ℂ)
    {S : Set ℂ} (hS : ∀ s ∈ S, r < (-s + c).re) : DifferentiableOn ℂ (fun s => F (-s + c)) S :=
  hF.fun_comp (by fun_prop) (fun s hs => hS s hs)

section core

variable {A B Ar Br : ℂ → ℂ} {κ : ℂ}

lemma TwHyp.shiftA (h : TwHyp A B Ar Br κ) (c : ℂ) (hc : 2 ≤ c.re) :
    DifferentiableOn ℂ (fun s => A (s + c)) twStrip :=
  diffOn_shift h.diffA c (fun s hs => by
    have h1 : (s + c).re = s.re + c.re := by simp
    rw [h1]; linarith [hs.1])

lemma TwHyp.shiftB (h : TwHyp A B Ar Br κ) (c : ℂ) (hc : 2 ≤ c.re) :
    DifferentiableOn ℂ (fun s => B (-s + c)) twStrip :=
  diffOn_neg_shift h.diffB c (fun s hs => by
    have h1 : (-s + c).re = -s.re + c.re := by simp
    rw [h1]; linarith [hs.2])

lemma TwHyp.diffAr' (h : TwHyp A B Ar Br κ) : DifferentiableOn ℂ Ar twStrip :=
  h.diffAr.mono (fun s hs => by
    have := hs.1
    show -2 < s.re
    linarith)

lemma TwHyp.diffBr' (h : TwHyp A B Ar Br κ) : DifferentiableOn ℂ (fun s => Br (-s)) twStrip :=
  h.diffBr.fun_comp (by fun_prop) (fun s hs => by
    have := hs.2
    show -2 < (-s).re
    simp only [Complex.neg_re]
    linarith)

lemma differentiableOn_twUA (h : TwHyp A B Ar Br κ) : DifferentiableOn ℂ (twUA A) twStrip :=
  differentiableOn_twUhat_comp (h.shiftA 2 (by norm_num)) (h.shiftA 4 (by norm_num))
    (h.shiftA 6 (by norm_num)) (h.shiftA 8 (by norm_num))

lemma differentiableOn_twVB (h : TwHyp A B Ar Br κ) : DifferentiableOn ℂ (twVB B) twStrip :=
  differentiableOn_twVhat_comp (h.shiftB 2 (by norm_num)) (h.shiftB 4 (by norm_num))
    (h.shiftB 6 (by norm_num)) (h.shiftB 8 (by norm_num))

lemma differentiableOn_twCr (h : TwHyp A B Ar Br κ) : DifferentiableOn ℂ (twCr A B) twStrip :=
  differentiableOn_twCasReg_comp (h.shiftA 2 (by norm_num)) (h.shiftA 4 (by norm_num))
    (h.shiftA 6 (by norm_num)) (h.shiftB 2 (by norm_num)) (h.shiftB 4 (by norm_num))
    (h.shiftB 6 (by norm_num))

lemma differentiableOn_twH (h : TwHyp A B Ar Br κ) :
    DifferentiableOn ℂ (twH Ar Br κ) twStrip :=
  differentiableOn_twHval_comp κ h.diffAr' h.diffBr'

lemma differentiableOn_twG (h : TwHyp A B Ar Br κ) :
    DifferentiableOn ℂ (twG A B Ar Br κ) twStrip :=
  ((differentiableOn_twCr h).fun_add (differentiableOn_twH h)).fun_add
    (differentiableOn_twLat.const_mul 29030400)

/-! ## Continuation: the identity theorem -/

lemma one_mem_twStrip : (1 : ℂ) ∈ twStrip := by
  refine ⟨?_, ?_⟩ <;> norm_num

lemma neg_one_mem_twStrip : (-1 : ℂ) ∈ twStrip := by
  refine ⟨?_, ?_⟩ <;> norm_num

lemma twUA_eq (h : TwHyp A B Ar Br κ) {s : ℂ} (hs : s ∈ twStrip) :
    twUA A s = s ^ 9 * Ar s + 720 * s ^ 2 * Complex.exp (κ * s) := by
  have hf : AnalyticOnNhd ℂ (twUA A) twStrip :=
    (differentiableOn_twUA h).analyticOnNhd isOpen_twStrip
  have hgd : DifferentiableOn ℂ (fun s => s ^ 9 * Ar s + 720 * s ^ 2 * Complex.exp (κ * s))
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
  have e : z ^ 9 / z ^ 7 = z ^ 2 := by
    rw [div_eq_iff (pow_ne_zero 7 hz0)]; ring
  show twUA A z = z ^ 9 * Ar z + 720 * z ^ 2 * Complex.exp (κ * z)
  rw [twUA, twUhat_eq z (A z), hr, hp]
  linear_combination (720 * Complex.exp (κ * z)) * e

lemma twVB_eq (h : TwHyp A B Ar Br κ) {s : ℂ} (hs : s ∈ twStrip) :
    twVB B s = s ^ 9 * Br (-s) - 40320 * Complex.exp (-(κ * s)) := by
  have hf : AnalyticOnNhd ℂ (twVB B) twStrip :=
    (differentiableOn_twVB h).analyticOnNhd isOpen_twStrip
  have hgd : DifferentiableOn ℂ (fun s => s ^ 9 * Br (-s) - 40320 * Complex.exp (-(κ * s)))
      twStrip := by
    have h1 := h.diffBr'
    have h3 : DifferentiableOn ℂ (fun s : ℂ => s ^ 9) twStrip := by fun_prop
    have h4 : DifferentiableOn ℂ (fun s : ℂ => 40320 * Complex.exp (-(κ * s))) twStrip := by
      fun_prop
    exact (h3.fun_mul h1).fun_sub h4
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
  have e9 : (-z) ^ 9 = -(z ^ 9) := by ring
  have e : z ^ 9 / -(z ^ 9) = -1 := by
    rw [div_neg, div_self (pow_ne_zero 9 hz0)]
  show twVB B z = z ^ 9 * Br (-z) - 40320 * Complex.exp (-(κ * z))
  rw [twVB, twVhat_eq z (B (-z)), hr, hp, e9, mul_neg]
  linear_combination (40320 * Complex.exp (-(κ * z))) * e

/-- `Û V̂ = s⁹ H - 6!·8! s²`: the exponentials cancel. -/
lemma twUA_mul_twVB (h : TwHyp A B Ar Br κ) {s : ℂ} (hs : s ∈ twStrip) :
    twUA A s * twVB B s = s ^ 9 * twH Ar Br κ s - 29030400 * s ^ 2 := by
  rw [twUA_eq h hs, twVB_eq h hs, twH, twHval]
  have he : Complex.exp (κ * s) * Complex.exp (-(κ * s)) = 1 := by
    rw [← Complex.exp_add]; simp
  linear_combination (-29030400 * s ^ 2) * he

/-! ## The two halves of the strip and the period -/

lemma twG_right (h : TwHyp A B Ar Br κ) {s : ℂ} (hs : s ∈ twStrip) (hs0 : 0 < s.re) :
    twCr A B s + twH Ar Br κ s = twC A B s + 29030400 / s ^ 7 := by
  have hs' : s ≠ 0 := by
    rintro rfl
    simp at hs0
  have h1 := twCas_right s (A s) (A (s + 2)) (A (s + 4)) (A (s + 6)) (A (s + 8)) (B (-s + 2))
    (B (-s + 4)) (B (-s + 6)) (B (-s + 8)) (h.recA s hs0)
  have h2 := twUA_mul_twVB h hs
  simp only [twUA, twVB] at h2
  rw [h2] at h1
  have key : twCr A B s + twH Ar Br κ s - twC A B s = 29030400 / s ^ 7 := by
    rw [eq_div_iff (pow_ne_zero 7 hs')]
    have h3 : s ^ 2 * ((twCr A B s + twH Ar Br κ s - twC A B s) * s ^ 7) = s ^ 2 * 29030400 := by
      simp only [twC, twCr]
      linear_combination (-1 : ℂ) * h1
    exact mul_left_cancel₀ (pow_ne_zero 2 hs') h3
  linear_combination key

lemma twC_shift (A B : ℂ → ℂ) (s : ℂ) :
    twC A B (s + 2) = twCas (s + 2) (A (s + 2)) (A (s + 4)) (A (s + 6)) (A (s + 8)) (B (-s))
      (B (-s + 2)) (B (-s + 4)) (B (-s + 6)) := by
  simp only [twC]
  rw [show s + 2 + 2 = s + 4 by ring, show s + 2 + 4 = s + 6 by ring,
    show s + 2 + 6 = s + 8 by ring, show -(s + 2) + 2 = -s by ring,
    show -(s + 2) + 4 = -s + 2 by ring, show -(s + 2) + 6 = -s + 4 by ring,
    show -(s + 2) + 8 = -s + 6 by ring]

lemma twG_left (h : TwHyp A B Ar Br κ) {s : ℂ} (hs : s ∈ twStrip) (hs0 : s.re < 0) :
    twCr A B s + twH Ar Br κ s = twC A B (s + 2) + 29030400 / s ^ 7 := by
  have hs' : s ≠ 0 := by
    rintro rfl
    simp at hs0
  have hneg : 0 < (-s).re := by
    simp only [Complex.neg_re]
    exact neg_pos.mpr hs0
  have h1 := twCas_left s (A (s + 2)) (A (s + 4)) (A (s + 6)) (A (s + 8)) (B (-s)) (B (-s + 2))
    (B (-s + 4)) (B (-s + 6)) (B (-s + 8)) (h.recB (-s) hneg)
  have h2 := twUA_mul_twVB h hs
  simp only [twUA, twVB] at h2
  rw [h2] at h1
  have key : twCr A B s + twH Ar Br κ s - twC A B (s + 2) = 29030400 / s ^ 7 := by
    rw [eq_div_iff (pow_ne_zero 7 hs')]
    have h3 : s ^ 2 * ((twCr A B s + twH Ar Br κ s - twC A B (s + 2)) * s ^ 7)
        = s ^ 2 * 29030400 := by
      rw [twC_shift]
      simp only [twCr]
      linear_combination (-1 : ℂ) * h1
    exact mul_left_cancel₀ (pow_ne_zero 2 hs') h3
  linear_combination key

/-- The function `twG` has period `2`. -/
lemma twG_periodic (h : TwHyp A B Ar Br κ) {s : ℂ} (hs1 : -(3 / 2 : ℝ) < s.re)
    (hs2 : s.re < -(1 / 2 : ℝ)) : twG A B Ar Br κ (s + 2) = twG A B Ar Br κ s := by
  have hs : s ∈ twStrip := ⟨hs1, by linarith⟩
  have hre : (s + 2).re = s.re + 2 := by simp
  have hs' : s + 2 ∈ twStrip := ⟨by rw [hre]; linarith, by rw [hre]; linarith⟩
  have hR := twG_right h hs' (by rw [hre]; linarith)
  have hL := twG_left h hs (by linarith)
  have hlat := twLat_shift hs hs'
  simp only [twG]
  rw [hR, hL]
  linear_combination (29030400 : ℂ) * hlat

/-! ## Decay -/

lemma twG_decay (h : TwHyp A B Ar Br κ) :
    ∃ K : ℝ, ∀ s : ℂ, |s.re| ≤ 1 → 1 ≤ |s.im| → ‖twG A B Ar Br κ s‖ * |s.im| ≤ K := by
  obtain ⟨c, hc0, hc⟩ := twP_bound
  obtain ⟨CA0, hCA0⟩ := h.bddA 1 25 one_pos
  obtain ⟨CB0, hCB0⟩ := h.bddB 1 25 one_pos
  obtain ⟨CF, hCF⟩ := twLat_decay
  -- two uses of the recurrence for each function
  have hA2 := tw_boot h.recA hc0 hc (N := 0) (σ := 17) (C := CA0) (by norm_num)
    (fun w h1 h2 _ => by simpa using hCA0 w h1 (by linarith))
  have hA4 := tw_boot h.recA hc0 hc (N := 2) (σ := 9) (C := 4 * c * CA0) (by norm_num)
    (fun w h1 h2 h3 => hA2 w h1 (by linarith) h3)
  have hB2 := tw_boot h.recB hc0 hc (N := 0) (σ := 17) (C := CB0) (by norm_num)
    (fun w h1 h2 _ => by simpa using hCB0 w h1 (by linarith))
  have hB4 := tw_boot h.recB hc0 hc (N := 2) (σ := 9) (C := 4 * c * CB0) (by norm_num)
    (fun w h1 h2 h3 => hB2 w h1 (by linarith) h3)
  set CA : ℝ := 4 * c * (4 * c * CA0) with hCA
  set CB : ℝ := 4 * c * (4 * c * CB0) with hCB
  refine ⟨6 * (c * CA * CB) + 16 * (c * CA) * (c * CB) + 29030400 * CF, fun s hre him => ?_⟩
  have hs := mem_twStrip_of_abs_re_le hre
  have hre' := abs_le.mp hre
  have ht0 : 0 < |s.im| := by linarith
  have hs0 : s ≠ 0 := by
    rintro rfl
    norm_num at him
  have hsn : ‖s‖ ≠ 0 := norm_ne_zero_iff.mpr hs0
  -- values of `A` and `B`
  have hA : ∀ k : ℂ, k.im = 0 → 2 ≤ k.re → k.re ≤ 8 → ‖A (s + k)‖ * |s.im| ^ 4 ≤ CA := by
    intro k hk h1 h2
    have hre2 : (s + k).re = s.re + k.re := by simp
    have him2 : (s + k).im = s.im := by simp [hk]
    have := hA4 (s + k) (by rw [hre2]; linarith [hre'.1]) (by rw [hre2]; linarith [hre'.2])
      (by rw [him2]; exact him)
    rw [him2] at this
    exact this
  have hB : ∀ k : ℂ, k.im = 0 → 2 ≤ k.re → k.re ≤ 8 → ‖B (-s + k)‖ * |s.im| ^ 4 ≤ CB := by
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
  have a4 := hA 8 (by norm_num) (by norm_num) (by norm_num)
  have b1 := hB 2 (by norm_num) (by norm_num) (by norm_num)
  have b2 := hB 4 (by norm_num) (by norm_num) (by norm_num)
  have b3 := hB 6 (by norm_num) (by norm_num) (by norm_num)
  have b4 := hB 8 (by norm_num) (by norm_num) (by norm_num)
  -- the coefficients
  have hP : ∀ k : ℂ, k.im = 0 → 0 ≤ k.re → k.re ≤ 8 →
      ‖twP1 (s - k)‖ ≤ c * |s.im| ^ 7 ∧ ‖twP2 (s - k)‖ ≤ c * |s.im| ^ 7 ∧
      ‖twP3 (s - k)‖ ≤ c * |s.im| ^ 7 ∧ ‖twP4 (s - k)‖ ≤ c * |s.im| ^ 7 := by
    intro k hk h1 h2
    have hre2 : (s - k).re = s.re - k.re := by simp
    have him2 : (s - k).im = s.im := by simp [hk]
    have := hc (s - k) (by rw [hre2, abs_le]; constructor <;> linarith [hre'.1, hre'.2])
      (by rw [him2]; exact him)
    rw [him2] at this
    exact this
  have hP0 := hP 0 (by norm_num) (by norm_num) (by norm_num)
  rw [sub_zero] at hP0
  obtain ⟨p10, p20, p30, p40⟩ := hP0
  obtain ⟨p12, p22, p32, p42⟩ := hP 2 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨p14, p24, p34, p44⟩ := hP 4 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨p16, p26, p36, p46⟩ := hP 6 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨p18, p28, p38, p48⟩ := hP 8 (by norm_num) (by norm_num) (by norm_num)
  have hCA0' : 0 ≤ CA := le_trans (by positivity) a1
  have hCB0' : 0 ≤ CB := le_trans (by positivity) b1
  have t4 : 0 ≤ |s.im| ^ 4 := by positivity
  have t7 : 0 ≤ |s.im| ^ 7 := by positivity
  -- a product `P a b` of `twCr`
  have q3 : ∀ (P a b : ℂ), ‖P‖ ≤ c * |s.im| ^ 7 → ‖a‖ * |s.im| ^ 4 ≤ CA →
      ‖b‖ * |s.im| ^ 4 ≤ CB → ‖P * a * b‖ * |s.im| ≤ c * CA * CB := by
    intro P a b hP ha hb
    have h1 : ‖P * a * b‖ * |s.im| * |s.im| ^ 7
        = ‖P‖ * (‖a‖ * |s.im| ^ 4) * (‖b‖ * |s.im| ^ 4) := by
      rw [norm_mul, norm_mul]; ring
    have h2 : ‖P‖ * (‖a‖ * |s.im| ^ 4) * (‖b‖ * |s.im| ^ 4) ≤ (c * |s.im| ^ 7) * CA * CB :=
      mul_le_mul (mul_le_mul hP ha (by positivity) (mul_nonneg hc0 t7)) hb (by positivity)
        (mul_nonneg (mul_nonneg hc0 t7) hCA0')
    have h3 : ‖P * a * b‖ * |s.im| * |s.im| ^ 7 ≤ c * CA * CB * |s.im| ^ 7 := by
      rw [h1]; linarith
    exact le_of_mul_le_mul_right h3 (pow_pos ht0 7)
  -- a product `P a` of `twUA` or `twVB`
  have q2 : ∀ (P a : ℂ) (D : ℝ), ‖P‖ ≤ c * |s.im| ^ 7 → ‖a‖ * |s.im| ^ 4 ≤ D →
      ‖P * a‖ * |s.im| ^ 4 ≤ c * D * |s.im| ^ 7 := by
    intro P a D hP ha
    calc ‖P * a‖ * |s.im| ^ 4 = ‖P‖ * (‖a‖ * |s.im| ^ 4) := by rw [norm_mul]; ring
      _ ≤ (c * |s.im| ^ 7) * D := mul_le_mul hP ha (by positivity) (mul_nonneg hc0 t7)
      _ = c * D * |s.im| ^ 7 := by ring
  have hCr : ‖twCr A B s‖ * |s.im| ≤ 6 * (c * CA * CB) := by
    have e : twCr A B s = twP2 (s - 2) * A (s + 2) * B (-s + 2)
        + twP3 (s - 2) * A (s + 4) * B (-s + 2) + twP3 (s - 4) * A (s + 2) * B (-s + 4)
        + twP4 (s - 2) * A (s + 6) * B (-s + 2) + twP4 (s - 4) * A (s + 4) * B (-s + 4)
        + twP4 (s - 6) * A (s + 2) * B (-s + 6) := by
      simp only [twCr, twCasReg]
    have n1 := q3 _ _ _ p22 a1 b1
    have n2 := q3 _ _ _ p32 a2 b1
    have n3 := q3 _ _ _ p34 a1 b2
    have n4 := q3 _ _ _ p42 a3 b1
    have n5 := q3 _ _ _ p44 a2 b2
    have n6 := q3 _ _ _ p46 a1 b3
    have tri := norm_add_le
      (twP2 (s - 2) * A (s + 2) * B (-s + 2) + twP3 (s - 2) * A (s + 4) * B (-s + 2)
        + twP3 (s - 4) * A (s + 2) * B (-s + 4) + twP4 (s - 2) * A (s + 6) * B (-s + 2)
        + twP4 (s - 4) * A (s + 4) * B (-s + 4)) (twP4 (s - 6) * A (s + 2) * B (-s + 6))
    have tri2 := norm_add_le
      (twP2 (s - 2) * A (s + 2) * B (-s + 2) + twP3 (s - 2) * A (s + 4) * B (-s + 2)
        + twP3 (s - 4) * A (s + 2) * B (-s + 4) + twP4 (s - 2) * A (s + 6) * B (-s + 2))
      (twP4 (s - 4) * A (s + 4) * B (-s + 4))
    have tri3 := norm_add₄_le (a := twP2 (s - 2) * A (s + 2) * B (-s + 2))
      (b := twP3 (s - 2) * A (s + 4) * B (-s + 2)) (c := twP3 (s - 4) * A (s + 2) * B (-s + 4))
      (d := twP4 (s - 2) * A (s + 6) * B (-s + 2))
    rw [e]
    linarith [mul_le_mul_of_nonneg_right tri ht0.le, mul_le_mul_of_nonneg_right tri2 ht0.le,
      mul_le_mul_of_nonneg_right tri3 ht0.le]
  have hU : ‖twUA A s‖ * |s.im| ^ 4 ≤ 4 * (c * CA * |s.im| ^ 7) := by
    have e : twUA A s = twP1 s * A (s + 2) + twP2 s * A (s + 4) + twP3 s * A (s + 6)
        + twP4 s * A (s + 8) := by
      simp only [twUA, twUhat]
    have n1 := q2 _ _ _ p10 a1
    have n2 := q2 _ _ _ p20 a2
    have n3 := q2 _ _ _ p30 a3
    have n4 := q2 _ _ _ p40 a4
    have tri := norm_add₄_le (a := twP1 s * A (s + 2)) (b := twP2 s * A (s + 4))
      (c := twP3 s * A (s + 6)) (d := twP4 s * A (s + 8))
    rw [e]
    linarith [mul_le_mul_of_nonneg_right tri t4]
  have hV : ‖twVB B s‖ * |s.im| ^ 4 ≤ 4 * (c * CB * |s.im| ^ 7) := by
    have e : twVB B s = twP1 (s - 2) * B (-s + 2) + twP2 (s - 4) * B (-s + 4)
        + twP3 (s - 6) * B (-s + 6) + twP4 (s - 8) * B (-s + 8) := by
      simp only [twVB, twVhat]
    have n1 := q2 _ _ _ p12 b1
    have n2 := q2 _ _ _ p24 b2
    have n3 := q2 _ _ _ p36 b3
    have n4 := q2 _ _ _ p48 b4
    have tri := norm_add₄_le (a := twP1 (s - 2) * B (-s + 2)) (b := twP2 (s - 4) * B (-s + 4))
      (c := twP3 (s - 6) * B (-s + 6)) (d := twP4 (s - 8) * B (-s + 8))
    rw [e]
    linarith [mul_le_mul_of_nonneg_right tri t4]
  -- `Û V̂ / s⁹`
  have hUV : ‖twUA A s * twVB B s / s ^ 9‖ * |s.im| ≤ 16 * (c * CA) * (c * CB) := by
    have hn9 : |s.im| ^ 9 ≤ ‖s‖ ^ 9 := pow_le_pow_left₀ ht0.le (Complex.abs_im_le_norm s) 9
    have hs9 : 0 < ‖s‖ ^ 9 := by positivity
    have h1 : ‖twUA A s * twVB B s / s ^ 9‖ * ‖s‖ ^ 9 = ‖twUA A s‖ * ‖twVB B s‖ := by
      rw [norm_div, norm_mul, norm_pow, div_mul_cancel₀ _ (pow_ne_zero 9 hsn)]
    have h2 : (‖twUA A s‖ * |s.im| ^ 4) * (‖twVB B s‖ * |s.im| ^ 4)
        ≤ (4 * (c * CA * |s.im| ^ 7)) * (4 * (c * CB * |s.im| ^ 7)) :=
      mul_le_mul hU hV (by positivity)
        (by have := mul_nonneg (mul_nonneg hc0 hCA0') t7; linarith)
    -- `‖UV/s⁹‖ t⁹ ≤ ‖U‖‖V‖` and `‖U‖‖V‖ t⁸ ≤ 16 c² CA CB t¹⁴`
    have h3 : ‖twUA A s * twVB B s / s ^ 9‖ * |s.im| ^ 9 ≤ ‖twUA A s‖ * ‖twVB B s‖ := by
      rw [← h1]
      exact mul_le_mul_of_nonneg_left hn9 (norm_nonneg _)
    have h4 : ‖twUA A s * twVB B s / s ^ 9‖ * |s.im| ^ 3 * |s.im| ^ 14
        ≤ 16 * (c * CA) * (c * CB) * |s.im| ^ 14 := by
      calc ‖twUA A s * twVB B s / s ^ 9‖ * |s.im| ^ 3 * |s.im| ^ 14
          = (‖twUA A s * twVB B s / s ^ 9‖ * |s.im| ^ 9) * |s.im| ^ 8 := by ring
        _ ≤ (‖twUA A s‖ * ‖twVB B s‖) * |s.im| ^ 8 :=
            mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = (‖twUA A s‖ * |s.im| ^ 4) * (‖twVB B s‖ * |s.im| ^ 4) := by ring
        _ ≤ (4 * (c * CA * |s.im| ^ 7)) * (4 * (c * CB * |s.im| ^ 7)) := h2
        _ = 16 * (c * CA) * (c * CB) * |s.im| ^ 14 := by ring
    have h5 : ‖twUA A s * twVB B s / s ^ 9‖ * |s.im| ^ 3 ≤ 16 * (c * CA) * (c * CB) :=
      le_of_mul_le_mul_right h4 (pow_pos ht0 14)
    have h6 : |s.im| ≤ |s.im| ^ 3 := le_self_pow₀ him (by norm_num)
    calc ‖twUA A s * twVB B s / s ^ 9‖ * |s.im| ≤ ‖twUA A s * twVB B s / s ^ 9‖ * |s.im| ^ 3 :=
          mul_le_mul_of_nonneg_left h6 (norm_nonneg _)
      _ ≤ 16 * (c * CA) * (c * CB) := h5
  -- assemble
  have hG : twG A B Ar Br κ s = twCr A B s + twUA A s * twVB B s / s ^ 9
      + 29030400 * ((s ^ 7)⁻¹ + twLat s) := by
    have h2 := twUA_mul_twVB h hs
    have e7 : (s ^ 7)⁻¹ * s ^ 9 = s ^ 2 := by
      rw [inv_mul_eq_div, div_eq_iff (pow_ne_zero 7 hs0)]; ring
    have e9 : (s ^ 9 * twH Ar Br κ s - 29030400 * s ^ 2) / s ^ 9
        = twH Ar Br κ s - 29030400 * (s ^ 7)⁻¹ := by
      rw [div_eq_iff (pow_ne_zero 9 hs0)]
      linear_combination (29030400 : ℂ) * e7
    simp only [twG]
    rw [h2, e9]
    ring
  have hF := hCF s hre him
  rw [hG]
  have tri := norm_add₃_le (a := twCr A B s) (b := twUA A s * twVB B s / s ^ 9)
    (c := 29030400 * ((s ^ 7)⁻¹ + twLat s))
  have e3 : ‖(29030400 : ℂ) * ((s ^ 7)⁻¹ + twLat s)‖ = 29030400 * ‖(s ^ 7)⁻¹ + twLat s‖ := by
    rw [norm_mul]; simp
  rw [e3] at tri
  linarith [mul_le_mul_of_nonneg_right tri ht0.le]

/-! ## The maximum modulus principle -/

/-- The function `twG` vanishes on the closed strip `|Re s| ≤ 1`. -/
theorem twG_eq_zero_of_abs_re_le (h : TwHyp A B Ar Br κ) {s₁ : ℂ} (hs₁ : |s₁.re| ≤ 1) :
    twG A B Ar Br κ s₁ = 0 := by
  by_contra h0
  have hd := differentiableOn_twG h
  obtain ⟨K, hK⟩ := twG_decay h
  have hε : 0 < ‖twG A B Ar Br κ s₁‖ := norm_pos_iff.mpr h0
  set ε := ‖twG A B Ar Br κ s₁‖ with hεdef
  set T : ℝ := 1 + |K| / ε + |s₁.im| with hT
  have hKε : 0 ≤ |K| / ε := div_nonneg (abs_nonneg K) hε.le
  have hT1 : 1 ≤ T := by
    have := abs_nonneg s₁.im
    linarith
  -- far from the real axis the function is smaller than at `s₁`
  have hfar : ∀ s : ℂ, |s.re| ≤ 1 → T < |s.im| → ‖twG A B Ar Br κ s‖ < ε := by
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
    have h4 : ‖twG A B Ar Br κ s‖ * |s.im| < ε * |s.im| :=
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
  have h00 : ε ≤ ‖twG A B Ar Br κ s₀‖ := hs₀' s₁ hR1
  -- it is a maximum on the closed strip `|Re s| ≤ 1`
  have hclosed : ∀ s : ℂ, |s.re| ≤ 1 → ‖twG A B Ar Br κ s‖ ≤ ‖twG A B Ar Br κ s₀‖ := by
    intro s hre
    by_cases him : |s.im| ≤ T
    · refine hs₀' s ?_
      rw [Complex.mem_reProdIm]
      exact ⟨abs_le.mp hre, abs_le.mp him⟩
    · exact ((hfar s hre (not_le.mp him)).trans_le h00).le
  -- and on the open strip, by periodicity
  have hopen : ∀ s ∈ twStrip, ‖twG A B Ar Br κ s‖ ≤ ‖twG A B Ar Br κ s₀‖ := by
    intro s hs
    by_cases h1 : 1 < s.re
    · have hre : (s - 2).re = s.re - 2 := by simp
      have hper := twG_periodic h (s := s - 2) (by rw [hre]; linarith) (by rw [hre]; linarith [hs.2])
      rw [sub_add_cancel] at hper
      rw [hper]
      exact hclosed (s - 2) (by rw [hre, abs_le]; constructor <;> linarith [hs.2])
    · by_cases h2 : s.re < -1
      · have hre : (s + 2).re = s.re + 2 := by simp
        have hper := twG_periodic h (s := s) hs.1 (by linarith)
        rw [← hper]
        exact hclosed (s + 2) (by rw [hre, abs_le]; constructor <;> linarith [hs.1])
      · exact hclosed s (by rw [abs_le]; constructor <;> linarith)
  have hs₀S : s₀ ∈ twStrip := hRsub hs₀R
  have hmax : IsMaxOn (norm ∘ twG A B Ar Br κ) twStrip s₀ := isMaxOn_iff.mpr hopen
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

/-- The function `twG` vanishes on the strip `|Re s| < 3/2`. -/
theorem twG_eq_zero (h : TwHyp A B Ar Br κ) {s : ℂ} (hs : s ∈ twStrip) :
    twG A B Ar Br κ s = 0 := by
  by_cases h1 : 1 < s.re
  · have hre : (s - 2).re = s.re - 2 := by simp
    have hper := twG_periodic h (s := s - 2) (by rw [hre]; linarith) (by rw [hre]; linarith [hs.2])
    rw [sub_add_cancel] at hper
    rw [hper]
    exact twG_eq_zero_of_abs_re_le h (by rw [hre, abs_le]; constructor <;> linarith [hs.2])
  · by_cases h2 : s.re < -1
    · have hre : (s + 2).re = s.re + 2 := by simp
      have hper := twG_periodic h (s := s) hs.1 (by linarith)
      rw [← hper]
      exact twG_eq_zero_of_abs_re_le h (by rw [hre, abs_le]; constructor <;> linarith [hs.1])
    · exact twG_eq_zero_of_abs_re_le h (by rw [abs_le]; constructor <;> linarith)

theorem twG_zero (h : TwHyp A B Ar Br κ) : twG A B Ar Br κ 0 = 0 :=
  twG_eq_zero_of_abs_re_le h (by simp)

/-- **The Casoratian identity.**  For `0 < Re s < 3/2`,
`∑_{1 ≤ m ≤ l ≤ 4} Pₗ(s - 2m) A(s + 2l - 2m) B(2m - s) = -6!·8! ∑_{m ∈ ℤ} (s + 2m)⁻⁷`;
the lattice sum is written as its central term plus `twLat`. -/
theorem twC_eq (h : TwHyp A B Ar Br κ) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 3 / 2) :
    twC A B s = -29030400 * ((s ^ 7)⁻¹ + twLat s) := by
  have hs : s ∈ twStrip := ⟨by linarith, hs1⟩
  have hG := twG_eq_zero h hs
  have hR := twG_right h hs hs0
  simp only [twG] at hG
  linear_combination hG - hR

/-- **The constant term of the Casoratian identity.** -/
theorem twCasReg_zero_eq (h : TwHyp A B Ar Br κ) :
    40320 * Ar 0 = twCasReg 0 (A 2) (A 4) (A 6) (B 2) (B 4) (B 6) := by
  have h0 := twG_zero h
  have e : twG A B Ar Br κ 0
      = twCasReg 0 (A 2) (A 4) (A 6) (B 2) (B 4) (B 6) - 40320 * Ar 0 := by
    simp only [twG, twCr, twH, twHval, twLat_zero, zero_add, neg_zero, mul_zero, Complex.exp_zero]
    ring
  rw [e] at h0
  linear_combination (-1 : ℂ) * h0

/-- **The quadratic relation, abstractly.**  For `A`, `B` the Mellin transforms of `I₀²K₀⁶` and `K₀⁸`
this is `R₈,₂ = (128/35) det M₂`. -/
theorem tw_R2_abstract (h : TwHyp A B Ar Br κ) :
    Ar 0 = 128 / 35 * (B 2 * (A 4 - 2 * A 6) - (B 4 - 2 * B 6) * A 2) := by
  have h1 := twCasReg_zero_eq h
  rw [twCasReg_zero] at h1
  linear_combination h1 / 40320

end core

end Tower.C6
