import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Tower.C6.TwMax
import Tower.RV5.Tw5Zeta

/-!
# The lattice sum `∑_{m ≠ 0} (s + 2m)⁻²`

Tw5Lat3.lean with the exponent `2` in place of `3`: differentiable on the strip `twStrip`
(`differentiableOn_t5Lat2`), `2`-periodic together with its central term (`t5Lat2_shift`), and
`t5Lat2_zero : t5Lat2 0 = π²/12` (`2 ζ(2)/2²`).  The decay `O(1/|Im s|)` (`t5Lat2_decay`) needs another proof here: the
termwise bound of Tw5Lat3.lean would be a harmonic series.  Instead `|s ± 2(n+1)|² ≥ (n + 1 + 2|Im s|)²/16` and
`∑_n (n + 1 + a)⁻² ≤ 1/a` (`sum_inv_sq_shift`, a telescoping comparison).  It is the right side of the Casoratian
identity of the pair `I₀²K₀³`, `I₀²K₀³`.

Written by `tools/gen_tw5lat.py` from `Tw5Lat3.lean`.
-/

open Complex Set Filter Topology

namespace Tower.RV5

open Tower.C6

/-- `(s + 2(n+1))⁻²`. -/
noncomputable def t5L2p (s : ℂ) (n : ℕ) : ℂ := ((s + 2 * ((n : ℂ) + 1)) ^ 2)⁻¹

/-- `(s - 2(n+1))⁻²`. -/
noncomputable def t5L2q (s : ℂ) (n : ℕ) : ℂ := ((s - 2 * ((n : ℂ) + 1)) ^ 2)⁻¹

/-- `∑_{m ≠ 0} (s + 2m)⁻²`: the lattice sum without its central term. -/
noncomputable def t5Lat2 (s : ℂ) : ℂ := ∑' n : ℕ, (t5L2p s n + t5L2q s n)

lemma norm_inv_pow2_le {w : ℂ} {x : ℝ} (hx : 0 < x) (hw : x ≤ ‖w‖) :
    ‖(w ^ 2)⁻¹‖ ≤ (x ^ 2)⁻¹ := by
  rw [norm_inv, norm_pow]
  exact inv_anti₀ (pow_pos hx 2) (pow_le_pow_left₀ hx.le hw 2)

lemma t5L2p_norm_le {s : ℂ} (hs : s ∈ twStrip) (n : ℕ) :
    ‖t5L2p s n‖ ≤ 4 * (((n : ℝ) + 1) ^ 2)⁻¹ := by
  have hn : (0 : ℝ) < ((n : ℝ) + 1) / 2 := by positivity
  have h := norm_inv_pow2_le hn (twLp_lower hs n)
  have e : ((((n : ℝ) + 1) / 2) ^ 2)⁻¹ = 4 * (((n : ℝ) + 1) ^ 2)⁻¹ := by
    rw [div_pow, inv_div]; ring
  rw [e] at h
  exact h

lemma t5L2q_norm_le {s : ℂ} (hs : s ∈ twStrip) (n : ℕ) :
    ‖t5L2q s n‖ ≤ 4 * (((n : ℝ) + 1) ^ 2)⁻¹ := by
  have hn : (0 : ℝ) < ((n : ℝ) + 1) / 2 := by positivity
  have h := norm_inv_pow2_le hn (twLq_lower hs n)
  have e : ((((n : ℝ) + 1) / 2) ^ 2)⁻¹ = 4 * (((n : ℝ) + 1) ^ 2)⁻¹ := by
    rw [div_pow, inv_div]; ring
  rw [e] at h
  exact h

lemma summable_t5L2p {s : ℂ} (hs : s ∈ twStrip) : Summable (t5L2p s) :=
  Summable.of_norm_bounded ((summable_inv_succ_pow (by norm_num : 1 < 2)).mul_left 4)
    (fun n => t5L2p_norm_le hs n)

lemma summable_t5L2q {s : ℂ} (hs : s ∈ twStrip) : Summable (t5L2q s) :=
  Summable.of_norm_bounded ((summable_inv_succ_pow (by norm_num : 1 < 2)).mul_left 4)
    (fun n => t5L2q_norm_le hs n)

lemma differentiableOn_t5Lat2 : DifferentiableOn ℂ t5Lat2 twStrip := by
  have hu : Summable (fun n : ℕ => 8 * (((n : ℝ) + 1) ^ 2)⁻¹) :=
    (summable_inv_succ_pow (by norm_num : 1 < 2)).mul_left 8
  have key : DifferentiableOn ℂ (fun w : ℂ => ∑' n : ℕ, (t5L2p w n + t5L2q w n)) twStrip := by
    refine Complex.differentiableOn_tsum_of_summable_norm hu (fun n => ?_) isOpen_twStrip
      (fun n w hw => ?_)
    · have h1 : DifferentiableOn ℂ (fun w : ℂ => t5L2p w n) twStrip := by
        unfold t5L2p
        exact DifferentiableOn.fun_inv (by fun_prop) (fun w hw => pow_ne_zero 2 (twLp_ne hw n))
      have h2 : DifferentiableOn ℂ (fun w : ℂ => t5L2q w n) twStrip := by
        unfold t5L2q
        exact DifferentiableOn.fun_inv (by fun_prop) (fun w hw => pow_ne_zero 2 (twLq_ne hw n))
      exact h1.fun_add h2
    · calc ‖t5L2p w n + t5L2q w n‖ ≤ ‖t5L2p w n‖ + ‖t5L2q w n‖ := norm_add_le _ _
        _ ≤ 4 * (((n : ℝ) + 1) ^ 2)⁻¹ + 4 * (((n : ℝ) + 1) ^ 2)⁻¹ :=
            add_le_add (t5L2p_norm_le hw n) (t5L2q_norm_le hw n)
        _ = 8 * (((n : ℝ) + 1) ^ 2)⁻¹ := by ring
  exact key

/-- The value at `0`: `2 ζ(2)/2^2`. -/
lemma t5Lat2_zero : t5Lat2 0 = ((Real.pi ^ 2 / 12 : ℝ) : ℂ) := by
  have h : ∀ n : ℕ, t5L2p 0 n + t5L2q 0 n
      = (((1 / 2 : ℝ) * (((n : ℝ) + 1) ^ 2)⁻¹ : ℝ) : ℂ) := by
    intro n
    simp only [t5L2p, t5L2q, zero_add, zero_sub]
    rw [show (-(2 * ((n : ℂ) + 1))) ^ 2 = (2 * ((n : ℂ) + 1)) ^ 2 by ring]
    push_cast
    rw [mul_pow, mul_inv]
    ring
  have hz : HasSum (fun n : ℕ => (((1 / 2 : ℝ) * (((n : ℝ) + 1) ^ 2)⁻¹ : ℝ) : ℂ))
      (((1 / 2 : ℝ) * (Real.pi ^ 2 / 6) : ℝ) : ℂ) :=
    Complex.hasSum_ofReal.mpr (hasSum_inv_succ_pow_two.mul_left (1 / 2))
  have e : t5Lat2 0 = ∑' n : ℕ, (((1 / 2 : ℝ) * (((n : ℝ) + 1) ^ 2)⁻¹ : ℝ) : ℂ) :=
    tsum_congr h
  rw [e, hz.tsum_eq]
  push_cast
  ring

/-- The lattice sum with its central term is `2`-periodic. -/
lemma t5Lat2_shift {s : ℂ} (hs : s ∈ twStrip) (hs2 : s + 2 ∈ twStrip) :
    ((s + 2) ^ 2)⁻¹ + t5Lat2 (s + 2) = (s ^ 2)⁻¹ + t5Lat2 s := by
  have hp := summable_t5L2p hs
  have hq := summable_t5L2q hs
  have hp2 := summable_t5L2p hs2
  have hq2 := summable_t5L2q hs2
  have e1 : ∀ n : ℕ, t5L2p (s + 2) n = t5L2p s (n + 1) := by
    intro n
    simp only [t5L2p]
    rw [show s + 2 + 2 * ((n : ℂ) + 1) = s + 2 * (((n + 1 : ℕ) : ℂ) + 1) by push_cast; ring]
  have e2 : ∀ n : ℕ, t5L2q (s + 2) (n + 1) = t5L2q s n := by
    intro n
    simp only [t5L2q]
    rw [show s + 2 - 2 * (((n + 1 : ℕ) : ℂ) + 1) = s - 2 * ((n : ℂ) + 1) by push_cast; ring]
  have e3 : t5L2q (s + 2) 0 = (s ^ 2)⁻¹ := by
    simp only [t5L2q]
    rw [show s + 2 - 2 * (((0 : ℕ) : ℂ) + 1) = s by push_cast; ring]
  have e4 : t5L2p s 0 = ((s + 2) ^ 2)⁻¹ := by
    simp only [t5L2p]
    rw [show s + 2 * (((0 : ℕ) : ℂ) + 1) = s + 2 by push_cast; ring]
  have h1 : ∑' n, t5L2p (s + 2) n = ∑' n, t5L2p s (n + 1) := tsum_congr e1
  have h2 : ∑' n, t5L2p s n = t5L2p s 0 + ∑' n, t5L2p s (n + 1) := hp.tsum_eq_zero_add
  have h3 : ∑' n, t5L2q (s + 2) n = t5L2q (s + 2) 0 + ∑' n, t5L2q (s + 2) (n + 1) :=
    hq2.tsum_eq_zero_add
  have h4 : ∑' n, t5L2q (s + 2) (n + 1) = ∑' n, t5L2q s n := tsum_congr e2
  have h5 : t5Lat2 (s + 2) = ∑' n, t5L2p (s + 2) n + ∑' n, t5L2q (s + 2) n := hp2.tsum_add hq2
  have h6 : t5Lat2 s = ∑' n, t5L2p s n + ∑' n, t5L2q s n := hp.tsum_add hq
  rw [h5, h6, h1, h2, h3, h4, e3, e4]
  ring

/-- `∑_{n ≥ 0} (n + 1 + a)⁻² ≤ 1/a` for `a > 0`: comparison with the telescoping series of `1/(n + a)`. -/
lemma sum_inv_sq_shift (a : ℝ) (ha : 0 < a) :
    Summable (fun n : ℕ => (((n : ℝ) + 1 + a) ^ 2)⁻¹)
      ∧ ∑' n : ℕ, (((n : ℝ) + 1 + a) ^ 2)⁻¹ ≤ a⁻¹ := by
  have hnn : ∀ n : ℕ, 0 ≤ (((n : ℝ) + 1 + a) ^ 2)⁻¹ := fun n => by positivity
  have hterm : ∀ n : ℕ, (((n : ℝ) + 1 + a) ^ 2)⁻¹
      ≤ ((n : ℝ) + a)⁻¹ - (((n + 1 : ℕ) : ℝ) + a)⁻¹ := by
    intro n
    have h1 : (0 : ℝ) < (n : ℝ) + a := by positivity
    have h2 : (0 : ℝ) < (n : ℝ) + 1 + a := by positivity
    have e : ((n : ℝ) + a)⁻¹ - (((n + 1 : ℕ) : ℝ) + a)⁻¹
        = (((n : ℝ) + a) * ((n : ℝ) + 1 + a))⁻¹ := by
      push_cast
      field_simp
      ring
    rw [e]
    exact inv_anti₀ (by positivity) (by nlinarith)
  have hpart : ∀ N : ℕ, ∑ i ∈ Finset.range N, (((i : ℝ) + 1 + a) ^ 2)⁻¹ ≤ a⁻¹ := by
    intro N
    have h1 : ∑ i ∈ Finset.range N, (((i : ℝ) + 1 + a) ^ 2)⁻¹
        ≤ ∑ i ∈ Finset.range N, (((i : ℝ) + a)⁻¹ - (((i + 1 : ℕ) : ℝ) + a)⁻¹) :=
      Finset.sum_le_sum (fun i _ => hterm i)
    have h2 := Finset.sum_range_sub' (fun i : ℕ => ((i : ℝ) + a)⁻¹) N
    have h3 : (0 : ℝ) ≤ ((N : ℝ) + a)⁻¹ := by positivity
    rw [h2] at h1
    simp only [Nat.cast_zero, zero_add] at h1
    linarith
  exact ⟨summable_of_sum_range_le hnn hpart, Real.tsum_le_of_sum_range_le hnn hpart⟩

lemma norm_inv_sq_le_shift {w : ℂ} {x t : ℝ} (hx : 0 < x) (ht : 0 < t) (hw : x ≤ ‖w‖)
    (hw' : t ≤ ‖w‖) : ‖(w ^ 2)⁻¹‖ ≤ 4 * ((x + t) ^ 2)⁻¹ := by
  rw [norm_inv, norm_pow]
  have h1 : (x + t) ^ 2 ≤ 4 * ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have hwpos : 0 < ‖w‖ := lt_of_lt_of_le hx hw
  have e : (‖w‖ ^ 2)⁻¹ = 4 * (4 * ‖w‖ ^ 2)⁻¹ := by
    rw [mul_inv]; ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h1) (by norm_num)

/-- The lattice sum with its central term decays at both ends of the strip. -/
lemma t5Lat2_decay : ∃ CF : ℝ, ∀ s : ℂ, |s.re| ≤ 1 → 1 ≤ |s.im| →
    ‖(s ^ 2)⁻¹ + t5Lat2 s‖ * |s.im| ≤ CF := by
  refine ⟨1 + 16, fun s hre him => ?_⟩
  have hs := mem_twStrip_of_abs_re_le hre
  have ht0 : 0 < |s.im| := by linarith
  obtain ⟨hsum, hle⟩ := sum_inv_sq_shift (2 * |s.im|) (by positivity)
  -- the central term
  have hc : ‖(s ^ 2)⁻¹‖ * |s.im| ≤ 1 := by
    have h1 : ‖(s ^ 2)⁻¹‖ ≤ (|s.im| ^ 2)⁻¹ := norm_inv_pow2_le ht0 (Complex.abs_im_le_norm s)
    have h2 : (|s.im| ^ 2)⁻¹ * |s.im| ≤ 1 := by
      rw [inv_mul_le_iff₀ (pow_pos ht0 2), mul_one]
      exact le_self_pow₀ him (by norm_num)
    calc ‖(s ^ 2)⁻¹‖ * |s.im| ≤ (|s.im| ^ 2)⁻¹ * |s.im| := mul_le_mul_of_nonneg_right h1 ht0.le
      _ ≤ 1 := h2
  -- the rest
  have hterm : ∀ n : ℕ, ‖t5L2p s n + t5L2q s n‖
      ≤ 32 * (((n : ℝ) + 1 + 2 * |s.im|) ^ 2)⁻¹ := by
    intro n
    have hn : (0 : ℝ) < ((n : ℝ) + 1) / 2 := by positivity
    have e : 4 * ((((n : ℝ) + 1) / 2 + |s.im|) ^ 2)⁻¹
        = 16 * (((n : ℝ) + 1 + 2 * |s.im|) ^ 2)⁻¹ := by
      have e0 : ((n : ℝ) + 1) / 2 + |s.im| = ((n : ℝ) + 1 + 2 * |s.im|) / 2 := by ring
      rw [e0, div_pow, inv_div]; ring
    have hip : (s + 2 * ((n : ℂ) + 1)).im = s.im := by simp
    have hiq : (s - 2 * ((n : ℂ) + 1)).im = s.im := by simp
    have hp' : |s.im| ≤ ‖s + 2 * ((n : ℂ) + 1)‖ := by
      have := Complex.abs_im_le_norm (s + 2 * ((n : ℂ) + 1))
      rwa [hip] at this
    have hq' : |s.im| ≤ ‖s - 2 * ((n : ℂ) + 1)‖ := by
      have := Complex.abs_im_le_norm (s - 2 * ((n : ℂ) + 1))
      rwa [hiq] at this
    have hp : ‖t5L2p s n‖ ≤ 16 * (((n : ℝ) + 1 + 2 * |s.im|) ^ 2)⁻¹ := by
      have h := norm_inv_sq_le_shift hn ht0 (twLp_lower hs n) hp'
      rw [e] at h
      exact h
    have hq : ‖t5L2q s n‖ ≤ 16 * (((n : ℝ) + 1 + 2 * |s.im|) ^ 2)⁻¹ := by
      have h := norm_inv_sq_le_shift hn ht0 (twLq_lower hs n) hq'
      rw [e] at h
      exact h
    calc ‖t5L2p s n + t5L2q s n‖ ≤ ‖t5L2p s n‖ + ‖t5L2q s n‖ := norm_add_le _ _
      _ ≤ 16 * (((n : ℝ) + 1 + 2 * |s.im|) ^ 2)⁻¹ + 16 * (((n : ℝ) + 1 + 2 * |s.im|) ^ 2)⁻¹ :=
          add_le_add hp hq
      _ = 32 * (((n : ℝ) + 1 + 2 * |s.im|) ^ 2)⁻¹ := by ring
  have hl : ‖t5Lat2 s‖ ≤ 32 * ∑' n : ℕ, (((n : ℝ) + 1 + 2 * |s.im|) ^ 2)⁻¹ :=
    tsum_of_norm_bounded (hsum.hasSum.mul_left 32) hterm
  have hl' : ‖t5Lat2 s‖ * |s.im| ≤ 16 := by
    have h1 : ‖t5Lat2 s‖ ≤ 32 * (2 * |s.im|)⁻¹ :=
      hl.trans (mul_le_mul_of_nonneg_left hle (by norm_num))
    have e : 32 * (2 * |s.im|)⁻¹ * |s.im| = 16 := by
      rw [mul_inv, mul_assoc, mul_assoc, inv_mul_cancel₀ ht0.ne']
      norm_num
    calc ‖t5Lat2 s‖ * |s.im| ≤ 32 * (2 * |s.im|)⁻¹ * |s.im| :=
          mul_le_mul_of_nonneg_right h1 ht0.le
      _ = 16 := e
  calc ‖(s ^ 2)⁻¹ + t5Lat2 s‖ * |s.im| ≤ (‖(s ^ 2)⁻¹‖ + ‖t5Lat2 s‖) * |s.im| :=
        mul_le_mul_of_nonneg_right (norm_add_le _ _) ht0.le
    _ = ‖(s ^ 2)⁻¹‖ * |s.im| + ‖t5Lat2 s‖ * |s.im| := by ring
    _ ≤ 1 + 16 := add_le_add hc hl'

end Tower.RV5
