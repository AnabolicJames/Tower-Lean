import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Tower.C6.TwMax
import Tower.RV5.Tw5Zeta

/-!
# The lattice sum `∑_{m ≠ 0} (s + 2m)⁻⁴`

Tw5Lat3.lean with the exponent `4` in place of `3`: differentiable on the strip `twStrip`
(`differentiableOn_t5Lat4`), `2`-periodic together with its central term (`t5Lat4_shift`), `O(1/|Im s|)` together with
its central term at both ends of the strip (`t5Lat4_decay`).  The exponent being even, the value at `0` is not zero:
`t5Lat4_zero : t5Lat4 0 = π⁴/720` (`2 ζ(4)/2⁴`).  It is the right side of the Casoratian identity of the pair
`I₀K₀⁴`, `I₀K₀⁴`.

Written by `tools/gen_tw5lat.py` from `Tw5Lat3.lean`.
-/

open Complex Set Filter Topology

namespace Tower.RV5

open Tower.C6

/-- `(s + 2(n+1))⁻⁴`. -/
noncomputable def t5L4p (s : ℂ) (n : ℕ) : ℂ := ((s + 2 * ((n : ℂ) + 1)) ^ 4)⁻¹

/-- `(s - 2(n+1))⁻⁴`. -/
noncomputable def t5L4q (s : ℂ) (n : ℕ) : ℂ := ((s - 2 * ((n : ℂ) + 1)) ^ 4)⁻¹

/-- `∑_{m ≠ 0} (s + 2m)⁻⁴`: the lattice sum without its central term. -/
noncomputable def t5Lat4 (s : ℂ) : ℂ := ∑' n : ℕ, (t5L4p s n + t5L4q s n)

lemma norm_inv_pow4_le {w : ℂ} {x : ℝ} (hx : 0 < x) (hw : x ≤ ‖w‖) :
    ‖(w ^ 4)⁻¹‖ ≤ (x ^ 4)⁻¹ := by
  rw [norm_inv, norm_pow]
  exact inv_anti₀ (pow_pos hx 4) (pow_le_pow_left₀ hx.le hw 4)

lemma norm_inv_pow4_le' {w : ℂ} {x t : ℝ} (hx : 0 < x) (ht : 0 < t) (hw : x ≤ ‖w‖)
    (hw' : t ≤ ‖w‖) : ‖(w ^ 4)⁻¹‖ ≤ (t * x ^ 3)⁻¹ := by
  rw [norm_inv, norm_pow]
  have h : t * x ^ 3 ≤ ‖w‖ ^ 4 := by
    calc t * x ^ 3 ≤ ‖w‖ * ‖w‖ ^ 3 :=
          mul_le_mul hw' (pow_le_pow_left₀ hx.le hw 3) (by positivity) (norm_nonneg w)
      _ = ‖w‖ ^ 4 := by ring
  exact inv_anti₀ (by positivity) h

lemma t5L4p_norm_le {s : ℂ} (hs : s ∈ twStrip) (n : ℕ) :
    ‖t5L4p s n‖ ≤ 16 * (((n : ℝ) + 1) ^ 4)⁻¹ := by
  have hn : (0 : ℝ) < ((n : ℝ) + 1) / 2 := by positivity
  have h := norm_inv_pow4_le hn (twLp_lower hs n)
  have e : ((((n : ℝ) + 1) / 2) ^ 4)⁻¹ = 16 * (((n : ℝ) + 1) ^ 4)⁻¹ := by
    rw [div_pow, inv_div]; ring
  rw [e] at h
  exact h

lemma t5L4q_norm_le {s : ℂ} (hs : s ∈ twStrip) (n : ℕ) :
    ‖t5L4q s n‖ ≤ 16 * (((n : ℝ) + 1) ^ 4)⁻¹ := by
  have hn : (0 : ℝ) < ((n : ℝ) + 1) / 2 := by positivity
  have h := norm_inv_pow4_le hn (twLq_lower hs n)
  have e : ((((n : ℝ) + 1) / 2) ^ 4)⁻¹ = 16 * (((n : ℝ) + 1) ^ 4)⁻¹ := by
    rw [div_pow, inv_div]; ring
  rw [e] at h
  exact h

lemma summable_t5L4p {s : ℂ} (hs : s ∈ twStrip) : Summable (t5L4p s) :=
  Summable.of_norm_bounded ((summable_inv_succ_pow (by norm_num : 1 < 4)).mul_left 16)
    (fun n => t5L4p_norm_le hs n)

lemma summable_t5L4q {s : ℂ} (hs : s ∈ twStrip) : Summable (t5L4q s) :=
  Summable.of_norm_bounded ((summable_inv_succ_pow (by norm_num : 1 < 4)).mul_left 16)
    (fun n => t5L4q_norm_le hs n)

lemma differentiableOn_t5Lat4 : DifferentiableOn ℂ t5Lat4 twStrip := by
  have hu : Summable (fun n : ℕ => 32 * (((n : ℝ) + 1) ^ 4)⁻¹) :=
    (summable_inv_succ_pow (by norm_num : 1 < 4)).mul_left 32
  have key : DifferentiableOn ℂ (fun w : ℂ => ∑' n : ℕ, (t5L4p w n + t5L4q w n)) twStrip := by
    refine Complex.differentiableOn_tsum_of_summable_norm hu (fun n => ?_) isOpen_twStrip
      (fun n w hw => ?_)
    · have h1 : DifferentiableOn ℂ (fun w : ℂ => t5L4p w n) twStrip := by
        unfold t5L4p
        exact DifferentiableOn.fun_inv (by fun_prop) (fun w hw => pow_ne_zero 4 (twLp_ne hw n))
      have h2 : DifferentiableOn ℂ (fun w : ℂ => t5L4q w n) twStrip := by
        unfold t5L4q
        exact DifferentiableOn.fun_inv (by fun_prop) (fun w hw => pow_ne_zero 4 (twLq_ne hw n))
      exact h1.fun_add h2
    · calc ‖t5L4p w n + t5L4q w n‖ ≤ ‖t5L4p w n‖ + ‖t5L4q w n‖ := norm_add_le _ _
        _ ≤ 16 * (((n : ℝ) + 1) ^ 4)⁻¹ + 16 * (((n : ℝ) + 1) ^ 4)⁻¹ :=
            add_le_add (t5L4p_norm_le hw n) (t5L4q_norm_le hw n)
        _ = 32 * (((n : ℝ) + 1) ^ 4)⁻¹ := by ring
  exact key

/-- The value at `0`: `2 ζ(4)/2^4`. -/
lemma t5Lat4_zero : t5Lat4 0 = ((Real.pi ^ 4 / 720 : ℝ) : ℂ) := by
  have h : ∀ n : ℕ, t5L4p 0 n + t5L4q 0 n
      = (((1 / 8 : ℝ) * (((n : ℝ) + 1) ^ 4)⁻¹ : ℝ) : ℂ) := by
    intro n
    simp only [t5L4p, t5L4q, zero_add, zero_sub]
    rw [show (-(2 * ((n : ℂ) + 1))) ^ 4 = (2 * ((n : ℂ) + 1)) ^ 4 by ring]
    push_cast
    rw [mul_pow, mul_inv]
    ring
  have hz : HasSum (fun n : ℕ => (((1 / 8 : ℝ) * (((n : ℝ) + 1) ^ 4)⁻¹ : ℝ) : ℂ))
      (((1 / 8 : ℝ) * (Real.pi ^ 4 / 90) : ℝ) : ℂ) :=
    Complex.hasSum_ofReal.mpr (hasSum_inv_succ_pow_four.mul_left (1 / 8))
  have e : t5Lat4 0 = ∑' n : ℕ, (((1 / 8 : ℝ) * (((n : ℝ) + 1) ^ 4)⁻¹ : ℝ) : ℂ) :=
    tsum_congr h
  rw [e, hz.tsum_eq]
  push_cast
  ring

/-- The lattice sum with its central term is `2`-periodic. -/
lemma t5Lat4_shift {s : ℂ} (hs : s ∈ twStrip) (hs2 : s + 2 ∈ twStrip) :
    ((s + 2) ^ 4)⁻¹ + t5Lat4 (s + 2) = (s ^ 4)⁻¹ + t5Lat4 s := by
  have hp := summable_t5L4p hs
  have hq := summable_t5L4q hs
  have hp2 := summable_t5L4p hs2
  have hq2 := summable_t5L4q hs2
  have e1 : ∀ n : ℕ, t5L4p (s + 2) n = t5L4p s (n + 1) := by
    intro n
    simp only [t5L4p]
    rw [show s + 2 + 2 * ((n : ℂ) + 1) = s + 2 * (((n + 1 : ℕ) : ℂ) + 1) by push_cast; ring]
  have e2 : ∀ n : ℕ, t5L4q (s + 2) (n + 1) = t5L4q s n := by
    intro n
    simp only [t5L4q]
    rw [show s + 2 - 2 * (((n + 1 : ℕ) : ℂ) + 1) = s - 2 * ((n : ℂ) + 1) by push_cast; ring]
  have e3 : t5L4q (s + 2) 0 = (s ^ 4)⁻¹ := by
    simp only [t5L4q]
    rw [show s + 2 - 2 * (((0 : ℕ) : ℂ) + 1) = s by push_cast; ring]
  have e4 : t5L4p s 0 = ((s + 2) ^ 4)⁻¹ := by
    simp only [t5L4p]
    rw [show s + 2 * (((0 : ℕ) : ℂ) + 1) = s + 2 by push_cast; ring]
  have h1 : ∑' n, t5L4p (s + 2) n = ∑' n, t5L4p s (n + 1) := tsum_congr e1
  have h2 : ∑' n, t5L4p s n = t5L4p s 0 + ∑' n, t5L4p s (n + 1) := hp.tsum_eq_zero_add
  have h3 : ∑' n, t5L4q (s + 2) n = t5L4q (s + 2) 0 + ∑' n, t5L4q (s + 2) (n + 1) :=
    hq2.tsum_eq_zero_add
  have h4 : ∑' n, t5L4q (s + 2) (n + 1) = ∑' n, t5L4q s n := tsum_congr e2
  have h5 : t5Lat4 (s + 2) = ∑' n, t5L4p (s + 2) n + ∑' n, t5L4q (s + 2) n := hp2.tsum_add hq2
  have h6 : t5Lat4 s = ∑' n, t5L4p s n + ∑' n, t5L4q s n := hp.tsum_add hq
  rw [h5, h6, h1, h2, h3, h4, e3, e4]
  ring

/-- The lattice sum with its central term decays at both ends of the strip. -/
lemma t5Lat4_decay : ∃ CF : ℝ, ∀ s : ℂ, |s.re| ≤ 1 → 1 ≤ |s.im| →
    ‖(s ^ 4)⁻¹ + t5Lat4 s‖ * |s.im| ≤ CF := by
  refine ⟨1 + 16 * ∑' n : ℕ, (((n : ℝ) + 1) ^ 3)⁻¹, fun s hre him => ?_⟩
  have hs := mem_twStrip_of_abs_re_le hre
  have ht0 : 0 < |s.im| := by linarith
  have hZ := (summable_inv_succ_pow (by norm_num : 1 < 3)).hasSum
  -- the central term
  have hc : ‖(s ^ 4)⁻¹‖ * |s.im| ≤ 1 := by
    have h1 : ‖(s ^ 4)⁻¹‖ ≤ (|s.im| ^ 4)⁻¹ := norm_inv_pow4_le ht0 (Complex.abs_im_le_norm s)
    have h2 : (|s.im| ^ 4)⁻¹ * |s.im| ≤ 1 := by
      rw [inv_mul_le_iff₀ (pow_pos ht0 4), mul_one]
      exact le_self_pow₀ him (by norm_num)
    calc ‖(s ^ 4)⁻¹‖ * |s.im| ≤ (|s.im| ^ 4)⁻¹ * |s.im| := mul_le_mul_of_nonneg_right h1 ht0.le
      _ ≤ 1 := h2
  -- the rest
  have hterm : ∀ n : ℕ, ‖t5L4p s n + t5L4q s n‖ ≤ 16 / |s.im| * (((n : ℝ) + 1) ^ 3)⁻¹ := by
    intro n
    have hn : (0 : ℝ) < ((n : ℝ) + 1) / 2 := by positivity
    have e : (|s.im| * (((n : ℝ) + 1) / 2) ^ 3)⁻¹ = 8 / |s.im| * (((n : ℝ) + 1) ^ 3)⁻¹ := by
      rw [div_pow, mul_inv, inv_div]; ring
    have hip : (s + 2 * ((n : ℂ) + 1)).im = s.im := by simp
    have hiq : (s - 2 * ((n : ℂ) + 1)).im = s.im := by simp
    have hp' : |s.im| ≤ ‖s + 2 * ((n : ℂ) + 1)‖ := by
      have := Complex.abs_im_le_norm (s + 2 * ((n : ℂ) + 1))
      rwa [hip] at this
    have hq' : |s.im| ≤ ‖s - 2 * ((n : ℂ) + 1)‖ := by
      have := Complex.abs_im_le_norm (s - 2 * ((n : ℂ) + 1))
      rwa [hiq] at this
    have hp : ‖t5L4p s n‖ ≤ 8 / |s.im| * (((n : ℝ) + 1) ^ 3)⁻¹ := by
      have h := norm_inv_pow4_le' hn ht0 (twLp_lower hs n) hp'
      rw [e] at h
      exact h
    have hq : ‖t5L4q s n‖ ≤ 8 / |s.im| * (((n : ℝ) + 1) ^ 3)⁻¹ := by
      have h := norm_inv_pow4_le' hn ht0 (twLq_lower hs n) hq'
      rw [e] at h
      exact h
    calc ‖t5L4p s n + t5L4q s n‖ ≤ ‖t5L4p s n‖ + ‖t5L4q s n‖ := norm_add_le _ _
      _ ≤ 8 / |s.im| * (((n : ℝ) + 1) ^ 3)⁻¹ + 8 / |s.im| * (((n : ℝ) + 1) ^ 3)⁻¹ :=
          add_le_add hp hq
      _ = 16 / |s.im| * (((n : ℝ) + 1) ^ 3)⁻¹ := by ring
  have hl : ‖t5Lat4 s‖ ≤ 16 / |s.im| * ∑' n : ℕ, (((n : ℝ) + 1) ^ 3)⁻¹ :=
    tsum_of_norm_bounded (hZ.mul_left (16 / |s.im|)) hterm
  have hl' : ‖t5Lat4 s‖ * |s.im| ≤ 16 * ∑' n : ℕ, (((n : ℝ) + 1) ^ 3)⁻¹ := by
    have e : (16 / |s.im| * ∑' n : ℕ, (((n : ℝ) + 1) ^ 3)⁻¹) * |s.im|
        = 16 * ∑' n : ℕ, (((n : ℝ) + 1) ^ 3)⁻¹ := by
      rw [mul_assoc, mul_comm _ |s.im|, ← mul_assoc, div_mul_cancel₀ _ ht0.ne']
    rw [← e]
    exact mul_le_mul_of_nonneg_right hl ht0.le
  calc ‖(s ^ 4)⁻¹ + t5Lat4 s‖ * |s.im| ≤ (‖(s ^ 4)⁻¹‖ + ‖t5Lat4 s‖) * |s.im| :=
        mul_le_mul_of_nonneg_right (norm_add_le _ _) ht0.le
    _ = ‖(s ^ 4)⁻¹‖ * |s.im| + ‖t5Lat4 s‖ * |s.im| := by ring
    _ ≤ 1 + 16 * ∑' n : ℕ, (((n : ℝ) + 1) ^ 3)⁻¹ := add_le_add hc hl'

end Tower.RV5
