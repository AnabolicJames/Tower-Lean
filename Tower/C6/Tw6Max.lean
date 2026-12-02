import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Tower.C6.TwMax
import Tower.C6.Tw6Cas

/-!
# The Casoratian identity for six Bessel factors: the analytic core

The `k = 6` companion of `TwMax.lean`, with the same proof.  No Bessel functions.  For two functions `A`, `B` with

* `A`, `B` differentiable on `Re s > 0` and bounded on closed vertical strips there,
* the recurrence `∑ₗ Pₗ(s) M(s + 2l) = 0` of `Tw6Cas.lean` for `M = A` and `M = B`, on `Re s > 0`,
* the pole at `0`: `A(s) = Aᵣ(s) + 4! e^{κs}/s⁵`, `B(s) = Bᵣ(s) + 6! e^{κs}/s⁷` on `Re s > 0`, with `Aᵣ`, `Bᵣ`
  differentiable on `Re s > -2`,

(`T6Hyp`) it proves **`t6C_eq`**: `t6C A B s = -4!·6! ∑_{m ∈ ℤ} (s + 2m)⁻⁵` on `0 < Re s < 3/2`, and its value at `0`,
**`t6_det_abstract`**: `Aᵣ(0) = (16/5) (B(2) A(4) - B(4) A(2))`.
For `A`, `B` the Mellin transforms of `I₀²K₀⁴`, `K₀⁶` this is `R₆,₂ = (16/5) det`, the quadratic relation behind the
six-Bessel determinant formula of Broadhurst and Mellit.

The strip `twStrip` and the lemmas that do not depend on the number of factors are those of `TwMax.lean`.
-/

open Complex Set Filter Topology

namespace Tower.C6

/-! ## The lattice sum -/

/-- `(s + 2(n+1))⁻⁵`. -/
noncomputable def t6Lp (s : ℂ) (n : ℕ) : ℂ := ((s + 2 * ((n : ℂ) + 1)) ^ 5)⁻¹

/-- `(s - 2(n+1))⁻⁵`. -/
noncomputable def t6Lq (s : ℂ) (n : ℕ) : ℂ := ((s - 2 * ((n : ℂ) + 1)) ^ 5)⁻¹

/-- `∑_{m ≠ 0} (s + 2m)⁻⁵`: the lattice sum without its central term. -/
noncomputable def t6Lat (s : ℂ) : ℂ := ∑' n : ℕ, (t6Lp s n + t6Lq s n)

lemma norm_inv_pow5_le {w : ℂ} {x : ℝ} (hx : 0 < x) (hw : x ≤ ‖w‖) :
    ‖(w ^ 5)⁻¹‖ ≤ (x ^ 5)⁻¹ := by
  rw [norm_inv, norm_pow]
  exact inv_anti₀ (pow_pos hx 5) (pow_le_pow_left₀ hx.le hw 5)

lemma norm_inv_pow5_le' {w : ℂ} {x t : ℝ} (hx : 0 < x) (ht : 0 < t) (hw : x ≤ ‖w‖)
    (hw' : t ≤ ‖w‖) : ‖(w ^ 5)⁻¹‖ ≤ (t * x ^ 4)⁻¹ := by
  rw [norm_inv, norm_pow]
  have h : t * x ^ 4 ≤ ‖w‖ ^ 5 := by
    calc t * x ^ 4 ≤ ‖w‖ * ‖w‖ ^ 4 :=
          mul_le_mul hw' (pow_le_pow_left₀ hx.le hw 4) (by positivity) (norm_nonneg w)
      _ = ‖w‖ ^ 5 := by ring
  exact inv_anti₀ (by positivity) h

lemma t6Lp_norm_le {s : ℂ} (hs : s ∈ twStrip) (n : ℕ) :
    ‖t6Lp s n‖ ≤ 32 * (((n : ℝ) + 1) ^ 5)⁻¹ := by
  have hn : (0 : ℝ) < ((n : ℝ) + 1) / 2 := by positivity
  have h := norm_inv_pow5_le hn (twLp_lower hs n)
  have e : ((((n : ℝ) + 1) / 2) ^ 5)⁻¹ = 32 * (((n : ℝ) + 1) ^ 5)⁻¹ := by
    rw [div_pow, inv_div]; ring
  rw [e] at h
  exact h

lemma t6Lq_norm_le {s : ℂ} (hs : s ∈ twStrip) (n : ℕ) :
    ‖t6Lq s n‖ ≤ 32 * (((n : ℝ) + 1) ^ 5)⁻¹ := by
  have hn : (0 : ℝ) < ((n : ℝ) + 1) / 2 := by positivity
  have h := norm_inv_pow5_le hn (twLq_lower hs n)
  have e : ((((n : ℝ) + 1) / 2) ^ 5)⁻¹ = 32 * (((n : ℝ) + 1) ^ 5)⁻¹ := by
    rw [div_pow, inv_div]; ring
  rw [e] at h
  exact h

lemma summable_t6Lp {s : ℂ} (hs : s ∈ twStrip) : Summable (t6Lp s) :=
  Summable.of_norm_bounded ((summable_inv_succ_pow (by norm_num : 1 < 5)).mul_left 32)
    (fun n => t6Lp_norm_le hs n)

lemma summable_t6Lq {s : ℂ} (hs : s ∈ twStrip) : Summable (t6Lq s) :=
  Summable.of_norm_bounded ((summable_inv_succ_pow (by norm_num : 1 < 5)).mul_left 32)
    (fun n => t6Lq_norm_le hs n)

lemma differentiableOn_t6Lat : DifferentiableOn ℂ t6Lat twStrip := by
  have hu : Summable (fun n : ℕ => 64 * (((n : ℝ) + 1) ^ 5)⁻¹) :=
    (summable_inv_succ_pow (by norm_num : 1 < 5)).mul_left 64
  have key : DifferentiableOn ℂ (fun w : ℂ => ∑' n : ℕ, (t6Lp w n + t6Lq w n)) twStrip := by
    refine Complex.differentiableOn_tsum_of_summable_norm hu (fun n => ?_) isOpen_twStrip
      (fun n w hw => ?_)
    · have h1 : DifferentiableOn ℂ (fun w : ℂ => t6Lp w n) twStrip := by
        unfold t6Lp
        exact DifferentiableOn.fun_inv (by fun_prop) (fun w hw => pow_ne_zero 5 (twLp_ne hw n))
      have h2 : DifferentiableOn ℂ (fun w : ℂ => t6Lq w n) twStrip := by
        unfold t6Lq
        exact DifferentiableOn.fun_inv (by fun_prop) (fun w hw => pow_ne_zero 5 (twLq_ne hw n))
      exact h1.fun_add h2
    · calc ‖t6Lp w n + t6Lq w n‖ ≤ ‖t6Lp w n‖ + ‖t6Lq w n‖ := norm_add_le _ _
        _ ≤ 32 * (((n : ℝ) + 1) ^ 5)⁻¹ + 32 * (((n : ℝ) + 1) ^ 5)⁻¹ :=
            add_le_add (t6Lp_norm_le hw n) (t6Lq_norm_le hw n)
        _ = 64 * (((n : ℝ) + 1) ^ 5)⁻¹ := by ring
  exact key

lemma t6Lat_zero : t6Lat 0 = 0 := by
  have h : ∀ n : ℕ, t6Lp 0 n + t6Lq 0 n = 0 := by
    intro n
    simp only [t6Lp, t6Lq, zero_add, zero_sub]
    rw [show (-(2 * ((n : ℂ) + 1))) ^ 5 = -(2 * ((n : ℂ) + 1)) ^ 5 by ring, inv_neg]
    ring
  simp [t6Lat, h]

/-- The lattice sum with its central term is `2`-periodic. -/
lemma t6Lat_shift {s : ℂ} (hs : s ∈ twStrip) (hs2 : s + 2 ∈ twStrip) :
    ((s + 2) ^ 5)⁻¹ + t6Lat (s + 2) = (s ^ 5)⁻¹ + t6Lat s := by
  have hp := summable_t6Lp hs
  have hq := summable_t6Lq hs
  have hp2 := summable_t6Lp hs2
  have hq2 := summable_t6Lq hs2
  have e1 : ∀ n : ℕ, t6Lp (s + 2) n = t6Lp s (n + 1) := by
    intro n
    simp only [t6Lp]
    rw [show s + 2 + 2 * ((n : ℂ) + 1) = s + 2 * (((n + 1 : ℕ) : ℂ) + 1) by push_cast; ring]
  have e2 : ∀ n : ℕ, t6Lq (s + 2) (n + 1) = t6Lq s n := by
    intro n
    simp only [t6Lq]
    rw [show s + 2 - 2 * (((n + 1 : ℕ) : ℂ) + 1) = s - 2 * ((n : ℂ) + 1) by push_cast; ring]
  have e3 : t6Lq (s + 2) 0 = (s ^ 5)⁻¹ := by
    simp only [t6Lq]
    rw [show s + 2 - 2 * (((0 : ℕ) : ℂ) + 1) = s by push_cast; ring]
  have e4 : t6Lp s 0 = ((s + 2) ^ 5)⁻¹ := by
    simp only [t6Lp]
    rw [show s + 2 * (((0 : ℕ) : ℂ) + 1) = s + 2 by push_cast; ring]
  have h1 : ∑' n, t6Lp (s + 2) n = ∑' n, t6Lp s (n + 1) := tsum_congr e1
  have h2 : ∑' n, t6Lp s n = t6Lp s 0 + ∑' n, t6Lp s (n + 1) := hp.tsum_eq_zero_add
  have h3 : ∑' n, t6Lq (s + 2) n = t6Lq (s + 2) 0 + ∑' n, t6Lq (s + 2) (n + 1) :=
    hq2.tsum_eq_zero_add
  have h4 : ∑' n, t6Lq (s + 2) (n + 1) = ∑' n, t6Lq s n := tsum_congr e2
  have h5 : t6Lat (s + 2) = ∑' n, t6Lp (s + 2) n + ∑' n, t6Lq (s + 2) n := hp2.tsum_add hq2
  have h6 : t6Lat s = ∑' n, t6Lp s n + ∑' n, t6Lq s n := hp.tsum_add hq
  rw [h5, h6, h1, h2, h3, h4, e3, e4]
  ring

/-- The lattice sum with its central term decays at both ends of the strip. -/
lemma t6Lat_decay : ∃ CF : ℝ, ∀ s : ℂ, |s.re| ≤ 1 → 1 ≤ |s.im| →
    ‖(s ^ 5)⁻¹ + t6Lat s‖ * |s.im| ≤ CF := by
  refine ⟨1 + 32 * ∑' n : ℕ, (((n : ℝ) + 1) ^ 4)⁻¹, fun s hre him => ?_⟩
  have hs := mem_twStrip_of_abs_re_le hre
  have ht0 : 0 < |s.im| := by linarith
  have hZ := (summable_inv_succ_pow (by norm_num : 1 < 4)).hasSum
  -- the central term
  have hc : ‖(s ^ 5)⁻¹‖ * |s.im| ≤ 1 := by
    have h1 : ‖(s ^ 5)⁻¹‖ ≤ (|s.im| ^ 5)⁻¹ := norm_inv_pow5_le ht0 (Complex.abs_im_le_norm s)
    have h2 : (|s.im| ^ 5)⁻¹ * |s.im| ≤ 1 := by
      rw [inv_mul_le_iff₀ (pow_pos ht0 5), mul_one]
      exact le_self_pow₀ him (by norm_num)
    calc ‖(s ^ 5)⁻¹‖ * |s.im| ≤ (|s.im| ^ 5)⁻¹ * |s.im| := mul_le_mul_of_nonneg_right h1 ht0.le
      _ ≤ 1 := h2
  -- the rest
  have hterm : ∀ n : ℕ, ‖t6Lp s n + t6Lq s n‖ ≤ 32 / |s.im| * (((n : ℝ) + 1) ^ 4)⁻¹ := by
    intro n
    have hn : (0 : ℝ) < ((n : ℝ) + 1) / 2 := by positivity
    have e : (|s.im| * (((n : ℝ) + 1) / 2) ^ 4)⁻¹ = 16 / |s.im| * (((n : ℝ) + 1) ^ 4)⁻¹ := by
      rw [div_pow, mul_inv, inv_div]; ring
    have hip : (s + 2 * ((n : ℂ) + 1)).im = s.im := by simp
    have hiq : (s - 2 * ((n : ℂ) + 1)).im = s.im := by simp
    have hp' : |s.im| ≤ ‖s + 2 * ((n : ℂ) + 1)‖ := by
      have := Complex.abs_im_le_norm (s + 2 * ((n : ℂ) + 1))
      rwa [hip] at this
    have hq' : |s.im| ≤ ‖s - 2 * ((n : ℂ) + 1)‖ := by
      have := Complex.abs_im_le_norm (s - 2 * ((n : ℂ) + 1))
      rwa [hiq] at this
    have hp : ‖t6Lp s n‖ ≤ 16 / |s.im| * (((n : ℝ) + 1) ^ 4)⁻¹ := by
      have h := norm_inv_pow5_le' hn ht0 (twLp_lower hs n) hp'
      rw [e] at h
      exact h
    have hq : ‖t6Lq s n‖ ≤ 16 / |s.im| * (((n : ℝ) + 1) ^ 4)⁻¹ := by
      have h := norm_inv_pow5_le' hn ht0 (twLq_lower hs n) hq'
      rw [e] at h
      exact h
    calc ‖t6Lp s n + t6Lq s n‖ ≤ ‖t6Lp s n‖ + ‖t6Lq s n‖ := norm_add_le _ _
      _ ≤ 16 / |s.im| * (((n : ℝ) + 1) ^ 4)⁻¹ + 16 / |s.im| * (((n : ℝ) + 1) ^ 4)⁻¹ :=
          add_le_add hp hq
      _ = 32 / |s.im| * (((n : ℝ) + 1) ^ 4)⁻¹ := by ring
  have hl : ‖t6Lat s‖ ≤ 32 / |s.im| * ∑' n : ℕ, (((n : ℝ) + 1) ^ 4)⁻¹ :=
    tsum_of_norm_bounded (hZ.mul_left (32 / |s.im|)) hterm
  have hl' : ‖t6Lat s‖ * |s.im| ≤ 32 * ∑' n : ℕ, (((n : ℝ) + 1) ^ 4)⁻¹ := by
    have e : (32 / |s.im| * ∑' n : ℕ, (((n : ℝ) + 1) ^ 4)⁻¹) * |s.im|
        = 32 * ∑' n : ℕ, (((n : ℝ) + 1) ^ 4)⁻¹ := by
      rw [mul_assoc, mul_comm _ |s.im|, ← mul_assoc, div_mul_cancel₀ _ ht0.ne']
    rw [← e]
    exact mul_le_mul_of_nonneg_right hl ht0.le
  calc ‖(s ^ 5)⁻¹ + t6Lat s‖ * |s.im| ≤ (‖(s ^ 5)⁻¹‖ + ‖t6Lat s‖) * |s.im| :=
        mul_le_mul_of_nonneg_right (norm_add_le _ _) ht0.le
    _ = ‖(s ^ 5)⁻¹‖ * |s.im| + ‖t6Lat s‖ * |s.im| := by ring
    _ ≤ 1 + 32 * ∑' n : ℕ, (((n : ℝ) + 1) ^ 4)⁻¹ := add_le_add hc hl'

/-! ## Growth of the coefficients -/

lemma norm_poly5_le (a0 a1 a2 a3 a4 a5 w : ℂ) (X : ℝ) (hX : 1 ≤ X) (hw : ‖w‖ ≤ X) :
    ‖a5 * w ^ 5 + a4 * w ^ 4 + a3 * w ^ 3 + a2 * w ^ 2 + a1 * w ^ 1 + a0 * w ^ 0‖
      ≤ (‖a5‖ + ‖a4‖ + ‖a3‖ + ‖a2‖ + ‖a1‖ + ‖a0‖) * X ^ 5 := by
  have hm : ∀ (a : ℂ) (j : ℕ), j ≤ 5 → ‖a * w ^ j‖ ≤ ‖a‖ * X ^ 5 := by
    intro a j hj
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (norm_nonneg w) hw j).trans (pow_le_pow_right₀ hX hj)) (norm_nonneg a)
  have h5 := hm a5 5 le_rfl
  have h4 := hm a4 4 (by norm_num)
  have h3 := hm a3 3 (by norm_num)
  have h2 := hm a2 2 (by norm_num)
  have h1 := hm a1 1 (by norm_num)
  have h0 := hm a0 0 (by norm_num)
  have t1 := norm_add_le (a5 * w ^ 5) (a4 * w ^ 4)
  have t2 := norm_add_le (a5 * w ^ 5 + a4 * w ^ 4) (a3 * w ^ 3)
  have t3 := norm_add_le (a5 * w ^ 5 + a4 * w ^ 4 + a3 * w ^ 3) (a2 * w ^ 2)
  have t4 := norm_add_le (a5 * w ^ 5 + a4 * w ^ 4 + a3 * w ^ 3 + a2 * w ^ 2) (a1 * w ^ 1)
  have t5 := norm_add_le (a5 * w ^ 5 + a4 * w ^ 4 + a3 * w ^ 3 + a2 * w ^ 2 + a1 * w ^ 1)
    (a0 * w ^ 0)
  linarith

lemma t6P1_growth : ∃ c : ℝ, 0 ≤ c ∧ ∀ (w : ℂ) (X : ℝ), 1 ≤ X → ‖w‖ ≤ X →
    ‖t6P1 w‖ ≤ c * X ^ 5 := by
  refine ⟨‖(56 : ℂ)‖ + ‖(280 : ℂ)‖ + ‖(672 : ℂ)‖ + ‖(896 : ℂ)‖ + ‖(640 : ℂ)‖ + ‖(192 : ℂ)‖,
    by positivity, fun w X hX hw => ?_⟩
  have e : t6P1 w = 56 * w ^ 5 + 280 * w ^ 4 + 672 * w ^ 3 + 896 * w ^ 2 + 640 * w ^ 1
      + 192 * w ^ 0 := by
    simp only [t6P1]; ring
  rw [e]
  exact norm_poly5_le 192 640 896 672 280 56 w X hX hw

lemma t6P2_growth : ∃ c : ℝ, 0 ≤ c ∧ ∀ (w : ℂ) (X : ℝ), 1 ≤ X → ‖w‖ ≤ X →
    ‖t6P2 w‖ ≤ c * X ^ 5 := by
  refine ⟨‖(0 : ℂ)‖ + ‖(0 : ℂ)‖ + ‖(-784 : ℂ)‖ + ‖(-4704 : ℂ)‖ + ‖(-10352 : ℂ)‖
    + ‖(-8160 : ℂ)‖, by positivity, fun w X hX hw => ?_⟩
  have e : t6P2 w = 0 * w ^ 5 + 0 * w ^ 4 + (-784) * w ^ 3 + (-4704) * w ^ 2 + (-10352) * w ^ 1
      + (-8160) * w ^ 0 := by
    simp only [t6P2]; ring
  rw [e]
  exact norm_poly5_le (-8160) (-10352) (-4704) (-784) 0 0 w X hX hw

lemma t6P3_growth : ∃ c : ℝ, 0 ≤ c ∧ ∀ (w : ℂ) (X : ℝ), 1 ≤ X → ‖w‖ ≤ X →
    ‖t6P3 w‖ ≤ c * X ^ 5 := by
  refine ⟨‖(0 : ℂ)‖ + ‖(0 : ℂ)‖ + ‖(0 : ℂ)‖ + ‖(0 : ℂ)‖ + ‖(2304 : ℂ)‖ + ‖(6912 : ℂ)‖,
    by positivity, fun w X hX hw => ?_⟩
  have e : t6P3 w = 0 * w ^ 5 + 0 * w ^ 4 + 0 * w ^ 3 + 0 * w ^ 2 + 2304 * w ^ 1
      + 6912 * w ^ 0 := by
    simp only [t6P3]; ring
  rw [e]
  exact norm_poly5_le 6912 2304 0 0 0 0 w X hX hw

/-- All three coefficients are `O(|Im w|⁵)` on a vertical strip. -/
lemma t6P_bound : ∃ c : ℝ, 0 ≤ c ∧ ∀ w : ℂ, |w.re| ≤ 26 → 1 ≤ |w.im| →
    ‖t6P1 w‖ ≤ c * |w.im| ^ 5 ∧ ‖t6P2 w‖ ≤ c * |w.im| ^ 5 ∧ ‖t6P3 w‖ ≤ c * |w.im| ^ 5 := by
  obtain ⟨c1, h10, h1⟩ := t6P1_growth
  obtain ⟨c2, h20, h2⟩ := t6P2_growth
  obtain ⟨c3, h30, h3⟩ := t6P3_growth
  refine ⟨(c1 + c2 + c3) * 27 ^ 5, by positivity, fun w hre him => ?_⟩
  have ht0 : 0 ≤ |w.im| := abs_nonneg _
  have hX : (1 : ℝ) ≤ 27 * |w.im| := by linarith
  have hw : ‖w‖ ≤ 27 * |w.im| := by
    have := Complex.norm_le_abs_re_add_abs_im w
    linarith
  have e : (27 * |w.im|) ^ 5 = 27 ^ 5 * |w.im| ^ 5 := by ring
  have hpow : (0 : ℝ) ≤ 27 ^ 5 * |w.im| ^ 5 := by positivity
  have b1 := h1 w _ hX hw
  have b2 := h2 w _ hX hw
  have b3 := h3 w _ hX hw
  rw [e] at b1 b2 b3
  have g1 : c1 * (27 ^ 5 * |w.im| ^ 5) ≤ (c1 + c2 + c3) * (27 ^ 5 * |w.im| ^ 5) :=
    mul_le_mul_of_nonneg_right (by linarith) hpow
  have g2 : c2 * (27 ^ 5 * |w.im| ^ 5) ≤ (c1 + c2 + c3) * (27 ^ 5 * |w.im| ^ 5) :=
    mul_le_mul_of_nonneg_right (by linarith) hpow
  have g3 : c3 * (27 ^ 5 * |w.im| ^ 5) ≤ (c1 + c2 + c3) * (27 ^ 5 * |w.im| ^ 5) :=
    mul_le_mul_of_nonneg_right (by linarith) hpow
  have e' : (c1 + c2 + c3) * 27 ^ 5 * |w.im| ^ 5 = (c1 + c2 + c3) * (27 ^ 5 * |w.im| ^ 5) := by
    ring
  rw [e']
  exact ⟨b1.trans g1, b2.trans g2, b3.trans g3⟩

/-! ## The recurrence gains two powers of decay -/

lemma t6_boot {M : ℂ → ℂ}
    (hrec : ∀ z : ℂ, 0 < z.re → t6Rec z (M z) (M (z + 2)) (M (z + 4)) (M (z + 6)) = 0)
    {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ w : ℂ, |w.re| ≤ 26 → 1 ≤ |w.im| →
      ‖t6P1 w‖ ≤ c * |w.im| ^ 5 ∧ ‖t6P2 w‖ ≤ c * |w.im| ^ 5 ∧ ‖t6P3 w‖ ≤ c * |w.im| ^ 5)
    {N : ℕ} {σ C : ℝ} (hσ : σ ≤ 26)
    (hM : ∀ w : ℂ, 1 ≤ w.re → w.re ≤ σ + 6 → 1 ≤ |w.im| → ‖M w‖ * |w.im| ^ N ≤ C) :
    ∀ z : ℂ, 1 ≤ z.re → z.re ≤ σ → 1 ≤ |z.im| → ‖M z‖ * |z.im| ^ (N + 2) ≤ 3 * c * C := by
  intro z hz1 hz2 ht
  have ht0 : 0 < |z.im| := by linarith
  obtain ⟨p1, p2, p3⟩ := hc z (by rw [abs_le]; constructor <;> linarith) ht
  have hw : ∀ k : ℂ, k.im = 0 → 1 ≤ (z + k).re → (z + k).re ≤ σ + 6 →
      ‖M (z + k)‖ * |z.im| ^ N ≤ C := by
    intro k hk h1 h2
    have him : (z + k).im = z.im := by simp [hk]
    have h := hM (z + k) h1 h2 (by rw [him]; exact ht)
    rw [him] at h
    exact h
  have r2 : (z + 2).re = z.re + 2 := by simp
  have r4 : (z + 4).re = z.re + 4 := by simp
  have r6 : (z + 6).re = z.re + 6 := by simp
  have m1 := hw 2 (by simp) (by rw [r2]; linarith) (by rw [r2]; linarith)
  have m2 := hw 4 (by simp) (by rw [r4]; linarith) (by rw [r4]; linarith)
  have m3 := hw 6 (by simp) (by rw [r6]; linarith) (by rw [r6]; linarith)
  have hz7 : z ^ 7 * M z = t6P1 z * M (z + 2) + t6P2 z * M (z + 4) + t6P3 z * M (z + 6) := by
    have h := hrec z (by linarith)
    simp only [t6Rec, t6P0] at h
    linear_combination (-1 : ℂ) * h
  have h1 : |z.im| ^ 7 * ‖M z‖ ≤ ‖t6P1 z‖ * ‖M (z + 2)‖ + ‖t6P2 z‖ * ‖M (z + 4)‖
      + ‖t6P3 z‖ * ‖M (z + 6)‖ := by
    calc |z.im| ^ 7 * ‖M z‖ ≤ ‖z‖ ^ 7 * ‖M z‖ :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ ht0.le (Complex.abs_im_le_norm z) 7) (norm_nonneg _)
      _ = ‖z ^ 7 * M z‖ := by rw [norm_mul, norm_pow]
      _ = ‖t6P1 z * M (z + 2) + t6P2 z * M (z + 4) + t6P3 z * M (z + 6)‖ := by rw [hz7]
      _ ≤ ‖t6P1 z * M (z + 2)‖ + ‖t6P2 z * M (z + 4)‖ + ‖t6P3 z * M (z + 6)‖ := norm_add₃_le
      _ = _ := by simp only [norm_mul]
  have hN : 0 ≤ |z.im| ^ N := by positivity
  have h5 : 0 < |z.im| ^ 5 := by positivity
  have q : ∀ (P m : ℝ), 0 ≤ m → P ≤ c * |z.im| ^ 5 → m * |z.im| ^ N ≤ C →
      P * m * |z.im| ^ N ≤ c * C * |z.im| ^ 5 := by
    intro P m hm hP hmC
    have hmN : 0 ≤ m * |z.im| ^ N := mul_nonneg hm hN
    calc P * m * |z.im| ^ N = P * (m * |z.im| ^ N) := by ring
      _ ≤ (c * |z.im| ^ 5) * (m * |z.im| ^ N) := mul_le_mul_of_nonneg_right hP hmN
      _ ≤ (c * |z.im| ^ 5) * C := mul_le_mul_of_nonneg_left hmC (mul_nonneg hc0 h5.le)
      _ = c * C * |z.im| ^ 5 := by ring
  have q1 := q _ _ (norm_nonneg (M (z + 2))) p1 m1
  have q2 := q _ _ (norm_nonneg (M (z + 4))) p2 m2
  have q3 := q _ _ (norm_nonneg (M (z + 6))) p3 m3
  have h2 : ‖M z‖ * |z.im| ^ (N + 2) * |z.im| ^ 5 ≤ 3 * c * C * |z.im| ^ 5 := by
    calc ‖M z‖ * |z.im| ^ (N + 2) * |z.im| ^ 5 = (|z.im| ^ 7 * ‖M z‖) * |z.im| ^ N := by ring
      _ ≤ (‖t6P1 z‖ * ‖M (z + 2)‖ + ‖t6P2 z‖ * ‖M (z + 4)‖ + ‖t6P3 z‖ * ‖M (z + 6)‖)
            * |z.im| ^ N := mul_le_mul_of_nonneg_right h1 hN
      _ = ‖t6P1 z‖ * ‖M (z + 2)‖ * |z.im| ^ N + ‖t6P2 z‖ * ‖M (z + 4)‖ * |z.im| ^ N
            + ‖t6P3 z‖ * ‖M (z + 6)‖ * |z.im| ^ N := by ring
      _ ≤ c * C * |z.im| ^ 5 + c * C * |z.im| ^ 5 + c * C * |z.im| ^ 5 := by linarith
      _ = 3 * c * C * |z.im| ^ 5 := by ring
  exact le_of_mul_le_mul_right h2 h5

/-! ## The hypotheses and the functions -/

/-- The hypotheses of the abstract theorem for six factors. -/
structure T6Hyp (A B Ar Br : ℂ → ℂ) (κ : ℂ) : Prop where
  diffA : DifferentiableOn ℂ A {s | 0 < s.re}
  diffB : DifferentiableOn ℂ B {s | 0 < s.re}
  bddA : ∀ σ₁ σ₂ : ℝ, 0 < σ₁ → ∃ C : ℝ, ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ → ‖A s‖ ≤ C
  bddB : ∀ σ₁ σ₂ : ℝ, 0 < σ₁ → ∃ C : ℝ, ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ → ‖B s‖ ≤ C
  recA : ∀ s : ℂ, 0 < s.re → t6Rec s (A s) (A (s + 2)) (A (s + 4)) (A (s + 6)) = 0
  recB : ∀ s : ℂ, 0 < s.re → t6Rec s (B s) (B (s + 2)) (B (s + 4)) (B (s + 6)) = 0
  diffAr : DifferentiableOn ℂ Ar {s | -2 < s.re}
  diffBr : DifferentiableOn ℂ Br {s | -2 < s.re}
  poleA : ∀ s : ℂ, 0 < s.re → A s = Ar s + 24 * Complex.exp (κ * s) / s ^ 5
  poleB : ∀ s : ℂ, 0 < s.re → B s = Br s + 720 * Complex.exp (κ * s) / s ^ 7

/-- `Û(s) = ∑_{l ≥ 1} Pₗ(s) A(s + 2l)`. -/
noncomputable def t6U (A : ℂ → ℂ) (s : ℂ) : ℂ := t6Uhat s (A (s + 2)) (A (s + 4)) (A (s + 6))

/-- `V̂(s) = ∑_{l ≥ 1} Pₗ(s - 2l) B(2l - s)`. -/
noncomputable def t6V (B : ℂ → ℂ) (s : ℂ) : ℂ := t6Vhat s (B (-s + 2)) (B (-s + 4)) (B (-s + 6))

/-- The part of the Casoratian without `A(s)`. -/
noncomputable def t6Cr (A B : ℂ → ℂ) (s : ℂ) : ℂ :=
  t6CasReg s (A (s + 2)) (A (s + 4)) (B (-s + 2)) (B (-s + 4))

/-- The Casoratian, where every argument is in the right half-plane. -/
noncomputable def t6C (A B : ℂ → ℂ) (s : ℂ) : ℂ :=
  t6Cas s (A s) (A (s + 2)) (A (s + 4)) (B (-s + 2)) (B (-s + 4)) (B (-s + 6))

/-- The regular part of `Û V̂ / s⁷`, as a function of the values `ar = Aᵣ(s)`, `br = Bᵣ(-s)`. -/
noncomputable def t6Hval (κ s ar br : ℂ) : ℂ :=
  24 * s ^ 2 * Complex.exp (κ * s) * br - 720 * Complex.exp (-(κ * s)) * ar + s ^ 7 * ar * br

/-- The regular part of `Û V̂ / s⁷`. -/
noncomputable def t6H (Ar Br : ℂ → ℂ) (κ s : ℂ) : ℂ := t6Hval κ s (Ar s) (Br (-s))

/-- The difference of the two sides of the Casoratian identity, continued to the strip. -/
noncomputable def t6G (A B Ar Br : ℂ → ℂ) (κ s : ℂ) : ℂ :=
  t6Cr A B s + t6H Ar Br κ s + 17280 * t6Lat s

/-! ## Differentiability -/

lemma differentiableOn_t6Uhat_comp {S : Set ℂ} {a1 a2 a3 : ℂ → ℂ}
    (h1 : DifferentiableOn ℂ a1 S) (h2 : DifferentiableOn ℂ a2 S) (h3 : DifferentiableOn ℂ a3 S) :
    DifferentiableOn ℂ (fun s => t6Uhat s (a1 s) (a2 s) (a3 s)) S := by
  simp only [t6Uhat, t6P1, t6P2, t6P3]
  fun_prop

lemma differentiableOn_t6Vhat_comp {S : Set ℂ} {b1 b2 b3 : ℂ → ℂ}
    (h1 : DifferentiableOn ℂ b1 S) (h2 : DifferentiableOn ℂ b2 S) (h3 : DifferentiableOn ℂ b3 S) :
    DifferentiableOn ℂ (fun s => t6Vhat s (b1 s) (b2 s) (b3 s)) S := by
  simp only [t6Vhat, t6P1, t6P2, t6P3]
  fun_prop

lemma differentiableOn_t6CasReg_comp {S : Set ℂ} {a1 a2 b1 b2 : ℂ → ℂ}
    (h1 : DifferentiableOn ℂ a1 S) (h2 : DifferentiableOn ℂ a2 S)
    (k1 : DifferentiableOn ℂ b1 S) (k2 : DifferentiableOn ℂ b2 S) :
    DifferentiableOn ℂ (fun s => t6CasReg s (a1 s) (a2 s) (b1 s) (b2 s)) S := by
  simp only [t6CasReg, t6P2, t6P3]
  fun_prop

lemma differentiableOn_t6Hval_comp {S : Set ℂ} {ar br : ℂ → ℂ} (κ : ℂ)
    (h1 : DifferentiableOn ℂ ar S) (h2 : DifferentiableOn ℂ br S) :
    DifferentiableOn ℂ (fun s => t6Hval κ s (ar s) (br s)) S := by
  simp only [t6Hval]
  fun_prop

section core

variable {A B Ar Br : ℂ → ℂ} {κ : ℂ}

lemma T6Hyp.shiftA (h : T6Hyp A B Ar Br κ) (c : ℂ) (hc : 2 ≤ c.re) :
    DifferentiableOn ℂ (fun s => A (s + c)) twStrip :=
  diffOn_shift h.diffA c (fun s hs => by
    have h1 : (s + c).re = s.re + c.re := by simp
    rw [h1]; linarith [hs.1])

lemma T6Hyp.shiftB (h : T6Hyp A B Ar Br κ) (c : ℂ) (hc : 2 ≤ c.re) :
    DifferentiableOn ℂ (fun s => B (-s + c)) twStrip :=
  diffOn_neg_shift h.diffB c (fun s hs => by
    have h1 : (-s + c).re = -s.re + c.re := by simp
    rw [h1]; linarith [hs.2])

lemma T6Hyp.diffAr' (h : T6Hyp A B Ar Br κ) : DifferentiableOn ℂ Ar twStrip :=
  h.diffAr.mono (fun s hs => by
    have := hs.1
    show -2 < s.re
    linarith)

lemma T6Hyp.diffBr' (h : T6Hyp A B Ar Br κ) : DifferentiableOn ℂ (fun s => Br (-s)) twStrip :=
  h.diffBr.fun_comp (by fun_prop) (fun s hs => by
    have := hs.2
    show -2 < (-s).re
    simp only [Complex.neg_re]
    linarith)

lemma differentiableOn_t6U (h : T6Hyp A B Ar Br κ) : DifferentiableOn ℂ (t6U A) twStrip :=
  differentiableOn_t6Uhat_comp (h.shiftA 2 (by norm_num)) (h.shiftA 4 (by norm_num))
    (h.shiftA 6 (by norm_num))

lemma differentiableOn_t6V (h : T6Hyp A B Ar Br κ) : DifferentiableOn ℂ (t6V B) twStrip :=
  differentiableOn_t6Vhat_comp (h.shiftB 2 (by norm_num)) (h.shiftB 4 (by norm_num))
    (h.shiftB 6 (by norm_num))

lemma differentiableOn_t6Cr (h : T6Hyp A B Ar Br κ) : DifferentiableOn ℂ (t6Cr A B) twStrip :=
  differentiableOn_t6CasReg_comp (h.shiftA 2 (by norm_num)) (h.shiftA 4 (by norm_num))
    (h.shiftB 2 (by norm_num)) (h.shiftB 4 (by norm_num))

lemma differentiableOn_t6H (h : T6Hyp A B Ar Br κ) :
    DifferentiableOn ℂ (t6H Ar Br κ) twStrip :=
  differentiableOn_t6Hval_comp κ h.diffAr' h.diffBr'

lemma differentiableOn_t6G (h : T6Hyp A B Ar Br κ) :
    DifferentiableOn ℂ (t6G A B Ar Br κ) twStrip :=
  ((differentiableOn_t6Cr h).fun_add (differentiableOn_t6H h)).fun_add
    (differentiableOn_t6Lat.const_mul 17280)

/-! ## Continuation: the identity theorem -/

lemma t6U_eq (h : T6Hyp A B Ar Br κ) {s : ℂ} (hs : s ∈ twStrip) :
    t6U A s = s ^ 7 * Ar s + 24 * s ^ 2 * Complex.exp (κ * s) := by
  have hf : AnalyticOnNhd ℂ (t6U A) twStrip :=
    (differentiableOn_t6U h).analyticOnNhd isOpen_twStrip
  have hgd : DifferentiableOn ℂ (fun s => s ^ 7 * Ar s + 24 * s ^ 2 * Complex.exp (κ * s))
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
  have e : z ^ 7 / z ^ 5 = z ^ 2 := by
    rw [div_eq_iff (pow_ne_zero 5 hz0)]; ring
  show t6U A z = z ^ 7 * Ar z + 24 * z ^ 2 * Complex.exp (κ * z)
  rw [t6U, t6Uhat_eq z (A z), hr, hp]
  linear_combination (24 * Complex.exp (κ * z)) * e

lemma t6V_eq (h : T6Hyp A B Ar Br κ) {s : ℂ} (hs : s ∈ twStrip) :
    t6V B s = s ^ 7 * Br (-s) - 720 * Complex.exp (-(κ * s)) := by
  have hf : AnalyticOnNhd ℂ (t6V B) twStrip :=
    (differentiableOn_t6V h).analyticOnNhd isOpen_twStrip
  have hgd : DifferentiableOn ℂ (fun s => s ^ 7 * Br (-s) - 720 * Complex.exp (-(κ * s)))
      twStrip := by
    have h1 := h.diffBr'
    have h3 : DifferentiableOn ℂ (fun s : ℂ => s ^ 7) twStrip := by fun_prop
    have h4 : DifferentiableOn ℂ (fun s : ℂ => 720 * Complex.exp (-(κ * s))) twStrip := by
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
  have e7 : (-z) ^ 7 = -(z ^ 7) := by ring
  have e : z ^ 7 / -(z ^ 7) = -1 := by
    rw [div_neg, div_self (pow_ne_zero 7 hz0)]
  show t6V B z = z ^ 7 * Br (-z) - 720 * Complex.exp (-(κ * z))
  rw [t6V, t6Vhat_eq z (B (-z)), hr, hp, e7, mul_neg]
  linear_combination (720 * Complex.exp (-(κ * z))) * e

/-- `Û V̂ = s⁷ H - 4!·6! s²`: the exponentials cancel. -/
lemma t6U_mul_t6V (h : T6Hyp A B Ar Br κ) {s : ℂ} (hs : s ∈ twStrip) :
    t6U A s * t6V B s = s ^ 7 * t6H Ar Br κ s - 17280 * s ^ 2 := by
  rw [t6U_eq h hs, t6V_eq h hs, t6H, t6Hval]
  have he : Complex.exp (κ * s) * Complex.exp (-(κ * s)) = 1 := by
    rw [← Complex.exp_add]; simp
  linear_combination (-17280 * s ^ 2) * he

/-! ## The two halves of the strip and the period -/

lemma t6G_right (h : T6Hyp A B Ar Br κ) {s : ℂ} (hs : s ∈ twStrip) (hs0 : 0 < s.re) :
    t6Cr A B s + t6H Ar Br κ s = t6C A B s + 17280 / s ^ 5 := by
  have hs' : s ≠ 0 := by
    rintro rfl
    simp at hs0
  have h1 := t6Cas_right s (A s) (A (s + 2)) (A (s + 4)) (A (s + 6)) (B (-s + 2))
    (B (-s + 4)) (B (-s + 6)) (h.recA s hs0)
  have h2 := t6U_mul_t6V h hs
  simp only [t6U, t6V] at h2
  rw [h2] at h1
  have key : t6Cr A B s + t6H Ar Br κ s - t6C A B s = 17280 / s ^ 5 := by
    rw [eq_div_iff (pow_ne_zero 5 hs')]
    have h3 : s ^ 2 * ((t6Cr A B s + t6H Ar Br κ s - t6C A B s) * s ^ 5) = s ^ 2 * 17280 := by
      simp only [t6C, t6Cr]
      linear_combination (-1 : ℂ) * h1
    exact mul_left_cancel₀ (pow_ne_zero 2 hs') h3
  linear_combination key

lemma t6C_shift (A B : ℂ → ℂ) (s : ℂ) :
    t6C A B (s + 2) = t6Cas (s + 2) (A (s + 2)) (A (s + 4)) (A (s + 6)) (B (-s))
      (B (-s + 2)) (B (-s + 4)) := by
  simp only [t6C]
  rw [show s + 2 + 2 = s + 4 by ring, show s + 2 + 4 = s + 6 by ring,
    show -(s + 2) + 2 = -s by ring, show -(s + 2) + 4 = -s + 2 by ring,
    show -(s + 2) + 6 = -s + 4 by ring]

lemma t6G_left (h : T6Hyp A B Ar Br κ) {s : ℂ} (hs : s ∈ twStrip) (hs0 : s.re < 0) :
    t6Cr A B s + t6H Ar Br κ s = t6C A B (s + 2) + 17280 / s ^ 5 := by
  have hs' : s ≠ 0 := by
    rintro rfl
    simp at hs0
  have hneg : 0 < (-s).re := by
    simp only [Complex.neg_re]
    exact neg_pos.mpr hs0
  have h1 := t6Cas_left s (A (s + 2)) (A (s + 4)) (A (s + 6)) (B (-s)) (B (-s + 2))
    (B (-s + 4)) (B (-s + 6)) (h.recB (-s) hneg)
  have h2 := t6U_mul_t6V h hs
  simp only [t6U, t6V] at h2
  rw [h2] at h1
  have key : t6Cr A B s + t6H Ar Br κ s - t6C A B (s + 2) = 17280 / s ^ 5 := by
    rw [eq_div_iff (pow_ne_zero 5 hs')]
    have h3 : s ^ 2 * ((t6Cr A B s + t6H Ar Br κ s - t6C A B (s + 2)) * s ^ 5)
        = s ^ 2 * 17280 := by
      rw [t6C_shift]
      simp only [t6Cr]
      linear_combination (-1 : ℂ) * h1
    exact mul_left_cancel₀ (pow_ne_zero 2 hs') h3
  linear_combination key

/-- The function `t6G` has period `2`. -/
lemma t6G_periodic (h : T6Hyp A B Ar Br κ) {s : ℂ} (hs1 : -(3 / 2 : ℝ) < s.re)
    (hs2 : s.re < -(1 / 2 : ℝ)) : t6G A B Ar Br κ (s + 2) = t6G A B Ar Br κ s := by
  have hs : s ∈ twStrip := ⟨hs1, by linarith⟩
  have hre : (s + 2).re = s.re + 2 := by simp
  have hs' : s + 2 ∈ twStrip := ⟨by rw [hre]; linarith, by rw [hre]; linarith⟩
  have hR := t6G_right h hs' (by rw [hre]; linarith)
  have hL := t6G_left h hs (by linarith)
  have hlat := t6Lat_shift hs hs'
  simp only [t6G]
  rw [hR, hL]
  linear_combination (17280 : ℂ) * hlat

/-! ## Decay -/

lemma t6G_decay (h : T6Hyp A B Ar Br κ) :
    ∃ K : ℝ, ∀ s : ℂ, |s.re| ≤ 1 → 1 ≤ |s.im| → ‖t6G A B Ar Br κ s‖ * |s.im| ≤ K := by
  obtain ⟨c, hc0, hc⟩ := t6P_bound
  obtain ⟨CA0, hCA0⟩ := h.bddA 1 19 one_pos
  obtain ⟨CB0, hCB0⟩ := h.bddB 1 19 one_pos
  obtain ⟨CF, hCF⟩ := t6Lat_decay
  have hA2 := t6_boot h.recA hc0 hc (N := 0) (σ := 13) (C := CA0) (by norm_num)
    (fun w h1 h2 _ => by simpa using hCA0 w h1 (by linarith))
  have hA4 := t6_boot h.recA hc0 hc (N := 2) (σ := 7) (C := 3 * c * CA0) (by norm_num)
    (fun w h1 h2 h3 => hA2 w h1 (by linarith) h3)
  have hB2 := t6_boot h.recB hc0 hc (N := 0) (σ := 13) (C := CB0) (by norm_num)
    (fun w h1 h2 _ => by simpa using hCB0 w h1 (by linarith))
  have hB4 := t6_boot h.recB hc0 hc (N := 2) (σ := 7) (C := 3 * c * CB0) (by norm_num)
    (fun w h1 h2 h3 => hB2 w h1 (by linarith) h3)
  set CA : ℝ := 3 * c * (3 * c * CA0) with hCA
  set CB : ℝ := 3 * c * (3 * c * CB0) with hCB
  refine ⟨3 * (c * CA * CB) + 9 * (c * CA) * (c * CB) + 17280 * CF, fun s hre him => ?_⟩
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
      ‖t6P1 (s - k)‖ ≤ c * |s.im| ^ 5 ∧ ‖t6P2 (s - k)‖ ≤ c * |s.im| ^ 5 ∧
      ‖t6P3 (s - k)‖ ≤ c * |s.im| ^ 5 := by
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
  have t5 : 0 ≤ |s.im| ^ 5 := by positivity
  have hle3 : |s.im| ≤ |s.im| ^ 3 := le_self_pow₀ him (by norm_num)
  have q3 : ∀ (P a b : ℂ), ‖P‖ ≤ c * |s.im| ^ 5 → ‖a‖ * |s.im| ^ 4 ≤ CA →
      ‖b‖ * |s.im| ^ 4 ≤ CB → ‖P * a * b‖ * |s.im| ≤ c * CA * CB := by
    intro P a b hP ha hb
    have h1 : ‖P * a * b‖ * |s.im| ^ 3 * |s.im| ^ 5
        = ‖P‖ * (‖a‖ * |s.im| ^ 4) * (‖b‖ * |s.im| ^ 4) := by
      rw [norm_mul, norm_mul]; ring
    have h2 : ‖P‖ * (‖a‖ * |s.im| ^ 4) * (‖b‖ * |s.im| ^ 4) ≤ (c * |s.im| ^ 5) * CA * CB :=
      mul_le_mul (mul_le_mul hP ha (by positivity) (mul_nonneg hc0 t5)) hb (by positivity)
        (mul_nonneg (mul_nonneg hc0 t5) hCA0')
    have h3 : ‖P * a * b‖ * |s.im| ^ 3 * |s.im| ^ 5 ≤ c * CA * CB * |s.im| ^ 5 := by
      rw [h1]; linarith
    have h4 : ‖P * a * b‖ * |s.im| ^ 3 ≤ c * CA * CB :=
      le_of_mul_le_mul_right h3 (pow_pos ht0 5)
    exact (mul_le_mul_of_nonneg_left hle3 (norm_nonneg _)).trans h4
  have q2 : ∀ (P a : ℂ) (D : ℝ), ‖P‖ ≤ c * |s.im| ^ 5 → ‖a‖ * |s.im| ^ 4 ≤ D →
      ‖P * a‖ * |s.im| ^ 4 ≤ c * D * |s.im| ^ 5 := by
    intro P a D hP ha
    calc ‖P * a‖ * |s.im| ^ 4 = ‖P‖ * (‖a‖ * |s.im| ^ 4) := by rw [norm_mul]; ring
      _ ≤ (c * |s.im| ^ 5) * D := mul_le_mul hP ha (by positivity) (mul_nonneg hc0 t5)
      _ = c * D * |s.im| ^ 5 := by ring
  have hCr : ‖t6Cr A B s‖ * |s.im| ≤ 3 * (c * CA * CB) := by
    have e : t6Cr A B s = t6P2 (s - 2) * A (s + 2) * B (-s + 2)
        + t6P3 (s - 2) * A (s + 4) * B (-s + 2) + t6P3 (s - 4) * A (s + 2) * B (-s + 4) := by
      simp only [t6Cr, t6CasReg]
    have n1 := q3 _ _ _ p22 a1 b1
    have n2 := q3 _ _ _ p32 a2 b1
    have n3 := q3 _ _ _ p34 a1 b2
    have tri := norm_add₃_le (a := t6P2 (s - 2) * A (s + 2) * B (-s + 2))
      (b := t6P3 (s - 2) * A (s + 4) * B (-s + 2)) (c := t6P3 (s - 4) * A (s + 2) * B (-s + 4))
    rw [e]
    linarith [mul_le_mul_of_nonneg_right tri ht0.le]
  have hU : ‖t6U A s‖ * |s.im| ^ 4 ≤ 3 * (c * CA * |s.im| ^ 5) := by
    have e : t6U A s = t6P1 s * A (s + 2) + t6P2 s * A (s + 4) + t6P3 s * A (s + 6) := by
      simp only [t6U, t6Uhat]
    have n1 := q2 _ _ _ p10 a1
    have n2 := q2 _ _ _ p20 a2
    have n3 := q2 _ _ _ p30 a3
    have tri := norm_add₃_le (a := t6P1 s * A (s + 2)) (b := t6P2 s * A (s + 4))
      (c := t6P3 s * A (s + 6))
    rw [e]
    linarith [mul_le_mul_of_nonneg_right tri t4]
  have hV : ‖t6V B s‖ * |s.im| ^ 4 ≤ 3 * (c * CB * |s.im| ^ 5) := by
    have e : t6V B s = t6P1 (s - 2) * B (-s + 2) + t6P2 (s - 4) * B (-s + 4)
        + t6P3 (s - 6) * B (-s + 6) := by
      simp only [t6V, t6Vhat]
    have n1 := q2 _ _ _ p12 b1
    have n2 := q2 _ _ _ p24 b2
    have n3 := q2 _ _ _ p36 b3
    have tri := norm_add₃_le (a := t6P1 (s - 2) * B (-s + 2)) (b := t6P2 (s - 4) * B (-s + 4))
      (c := t6P3 (s - 6) * B (-s + 6))
    rw [e]
    linarith [mul_le_mul_of_nonneg_right tri t4]
  have hUV : ‖t6U A s * t6V B s / s ^ 7‖ * |s.im| ≤ 9 * (c * CA) * (c * CB) := by
    have hn7 : |s.im| ^ 7 ≤ ‖s‖ ^ 7 := pow_le_pow_left₀ ht0.le (Complex.abs_im_le_norm s) 7
    have h1 : ‖t6U A s * t6V B s / s ^ 7‖ * ‖s‖ ^ 7 = ‖t6U A s‖ * ‖t6V B s‖ := by
      rw [norm_div, norm_mul, norm_pow, div_mul_cancel₀ _ (pow_ne_zero 7 hsn)]
    have h2 : (‖t6U A s‖ * |s.im| ^ 4) * (‖t6V B s‖ * |s.im| ^ 4)
        ≤ (3 * (c * CA * |s.im| ^ 5)) * (3 * (c * CB * |s.im| ^ 5)) :=
      mul_le_mul hU hV (by positivity)
        (by have := mul_nonneg (mul_nonneg hc0 hCA0') t5; linarith)
    have h3 : ‖t6U A s * t6V B s / s ^ 7‖ * |s.im| ^ 7 ≤ ‖t6U A s‖ * ‖t6V B s‖ := by
      rw [← h1]
      exact mul_le_mul_of_nonneg_left hn7 (norm_nonneg _)
    have h4 : ‖t6U A s * t6V B s / s ^ 7‖ * |s.im| ^ 5 * |s.im| ^ 10
        ≤ 9 * (c * CA) * (c * CB) * |s.im| ^ 10 := by
      calc ‖t6U A s * t6V B s / s ^ 7‖ * |s.im| ^ 5 * |s.im| ^ 10
          = (‖t6U A s * t6V B s / s ^ 7‖ * |s.im| ^ 7) * |s.im| ^ 8 := by ring
        _ ≤ (‖t6U A s‖ * ‖t6V B s‖) * |s.im| ^ 8 :=
            mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = (‖t6U A s‖ * |s.im| ^ 4) * (‖t6V B s‖ * |s.im| ^ 4) := by ring
        _ ≤ (3 * (c * CA * |s.im| ^ 5)) * (3 * (c * CB * |s.im| ^ 5)) := h2
        _ = 9 * (c * CA) * (c * CB) * |s.im| ^ 10 := by ring
    have h5 : ‖t6U A s * t6V B s / s ^ 7‖ * |s.im| ^ 5 ≤ 9 * (c * CA) * (c * CB) :=
      le_of_mul_le_mul_right h4 (pow_pos ht0 10)
    have h6 : |s.im| ≤ |s.im| ^ 5 := le_self_pow₀ him (by norm_num)
    calc ‖t6U A s * t6V B s / s ^ 7‖ * |s.im| ≤ ‖t6U A s * t6V B s / s ^ 7‖ * |s.im| ^ 5 :=
          mul_le_mul_of_nonneg_left h6 (norm_nonneg _)
      _ ≤ 9 * (c * CA) * (c * CB) := h5
  have hG : t6G A B Ar Br κ s = t6Cr A B s + t6U A s * t6V B s / s ^ 7
      + 17280 * ((s ^ 5)⁻¹ + t6Lat s) := by
    have h2 := t6U_mul_t6V h hs
    have e5 : (s ^ 5)⁻¹ * s ^ 7 = s ^ 2 := by
      rw [inv_mul_eq_div, div_eq_iff (pow_ne_zero 5 hs0)]; ring
    have e7 : (s ^ 7 * t6H Ar Br κ s - 17280 * s ^ 2) / s ^ 7
        = t6H Ar Br κ s - 17280 * (s ^ 5)⁻¹ := by
      rw [div_eq_iff (pow_ne_zero 7 hs0)]
      linear_combination (17280 : ℂ) * e5
    simp only [t6G]
    rw [h2, e7]
    ring
  have hF := hCF s hre him
  rw [hG]
  have tri := norm_add₃_le (a := t6Cr A B s) (b := t6U A s * t6V B s / s ^ 7)
    (c := 17280 * ((s ^ 5)⁻¹ + t6Lat s))
  have e3 : ‖(17280 : ℂ) * ((s ^ 5)⁻¹ + t6Lat s)‖ = 17280 * ‖(s ^ 5)⁻¹ + t6Lat s‖ := by
    rw [norm_mul]; simp
  rw [e3] at tri
  linarith [mul_le_mul_of_nonneg_right tri ht0.le]

/-! ## The maximum modulus principle -/

/-- The function `t6G` vanishes on the closed strip `|Re s| ≤ 1`. -/
theorem t6G_eq_zero_of_abs_re_le (h : T6Hyp A B Ar Br κ) {s₁ : ℂ} (hs₁ : |s₁.re| ≤ 1) :
    t6G A B Ar Br κ s₁ = 0 := by
  by_contra h0
  have hd := differentiableOn_t6G h
  obtain ⟨K, hK⟩ := t6G_decay h
  have hε : 0 < ‖t6G A B Ar Br κ s₁‖ := norm_pos_iff.mpr h0
  set ε := ‖t6G A B Ar Br κ s₁‖ with hεdef
  set T : ℝ := 1 + |K| / ε + |s₁.im| with hT
  have hKε : 0 ≤ |K| / ε := div_nonneg (abs_nonneg K) hε.le
  have hT1 : 1 ≤ T := by
    have := abs_nonneg s₁.im
    linarith
  -- far from the real axis the function is smaller than at `s₁`
  have hfar : ∀ s : ℂ, |s.re| ≤ 1 → T < |s.im| → ‖t6G A B Ar Br κ s‖ < ε := by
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
    have h4 : ‖t6G A B Ar Br κ s‖ * |s.im| < ε * |s.im| :=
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
  have h00 : ε ≤ ‖t6G A B Ar Br κ s₀‖ := hs₀' s₁ hR1
  -- it is a maximum on the closed strip `|Re s| ≤ 1`
  have hclosed : ∀ s : ℂ, |s.re| ≤ 1 → ‖t6G A B Ar Br κ s‖ ≤ ‖t6G A B Ar Br κ s₀‖ := by
    intro s hre
    by_cases him : |s.im| ≤ T
    · refine hs₀' s ?_
      rw [Complex.mem_reProdIm]
      exact ⟨abs_le.mp hre, abs_le.mp him⟩
    · exact ((hfar s hre (not_le.mp him)).trans_le h00).le
  -- and on the open strip, by periodicity
  have hopen : ∀ s ∈ twStrip, ‖t6G A B Ar Br κ s‖ ≤ ‖t6G A B Ar Br κ s₀‖ := by
    intro s hs
    by_cases h1 : 1 < s.re
    · have hre : (s - 2).re = s.re - 2 := by simp
      have hper := t6G_periodic h (s := s - 2) (by rw [hre]; linarith) (by rw [hre]; linarith [hs.2])
      rw [sub_add_cancel] at hper
      rw [hper]
      exact hclosed (s - 2) (by rw [hre, abs_le]; constructor <;> linarith [hs.2])
    · by_cases h2 : s.re < -1
      · have hre : (s + 2).re = s.re + 2 := by simp
        have hper := t6G_periodic h (s := s) hs.1 (by linarith)
        rw [← hper]
        exact hclosed (s + 2) (by rw [hre, abs_le]; constructor <;> linarith [hs.1])
      · exact hclosed s (by rw [abs_le]; constructor <;> linarith)
  have hs₀S : s₀ ∈ twStrip := hRsub hs₀R
  have hmax : IsMaxOn (norm ∘ t6G A B Ar Br κ) twStrip s₀ := isMaxOn_iff.mpr hopen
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

/-- The function `t6G` vanishes on the strip `|Re s| < 3/2`. -/
theorem t6G_eq_zero (h : T6Hyp A B Ar Br κ) {s : ℂ} (hs : s ∈ twStrip) :
    t6G A B Ar Br κ s = 0 := by
  by_cases h1 : 1 < s.re
  · have hre : (s - 2).re = s.re - 2 := by simp
    have hper := t6G_periodic h (s := s - 2) (by rw [hre]; linarith) (by rw [hre]; linarith [hs.2])
    rw [sub_add_cancel] at hper
    rw [hper]
    exact t6G_eq_zero_of_abs_re_le h (by rw [hre, abs_le]; constructor <;> linarith [hs.2])
  · by_cases h2 : s.re < -1
    · have hre : (s + 2).re = s.re + 2 := by simp
      have hper := t6G_periodic h (s := s) hs.1 (by linarith)
      rw [← hper]
      exact t6G_eq_zero_of_abs_re_le h (by rw [hre, abs_le]; constructor <;> linarith [hs.1])
    · exact t6G_eq_zero_of_abs_re_le h (by rw [abs_le]; constructor <;> linarith)

theorem t6G_zero (h : T6Hyp A B Ar Br κ) : t6G A B Ar Br κ 0 = 0 :=
  t6G_eq_zero_of_abs_re_le h (by simp)

/-- **The Casoratian identity for six factors.**  For `0 < Re s < 3/2`,
`∑_{1 ≤ m ≤ l ≤ 3} Pₗ(s - 2m) A(s + 2l - 2m) B(2m - s) = -4!·6! ∑_{m ∈ ℤ} (s + 2m)⁻⁵`;
the lattice sum is written as its central term plus `t6Lat`. -/
theorem t6C_eq (h : T6Hyp A B Ar Br κ) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 3 / 2) :
    t6C A B s = -17280 * ((s ^ 5)⁻¹ + t6Lat s) := by
  have hs : s ∈ twStrip := ⟨by linarith, hs1⟩
  have hG := t6G_eq_zero h hs
  have hR := t6G_right h hs hs0
  simp only [t6G] at hG
  linear_combination hG - hR

/-- **The constant term of the Casoratian identity.** -/
theorem t6CasReg_zero_eq (h : T6Hyp A B Ar Br κ) :
    720 * Ar 0 = t6CasReg 0 (A 2) (A 4) (B 2) (B 4) := by
  have h0 := t6G_zero h
  have e : t6G A B Ar Br κ 0 = t6CasReg 0 (A 2) (A 4) (B 2) (B 4) - 720 * Ar 0 := by
    simp only [t6G, t6Cr, t6H, t6Hval, t6Lat_zero, zero_add, neg_zero, mul_zero, Complex.exp_zero]
    ring
  rw [e] at h0
  linear_combination (-1 : ℂ) * h0

/-- **The quadratic relation for six factors, abstractly.**  For `A`, `B` the Mellin transforms of `I₀²K₀⁴` and
`K₀⁶` this is `R₆,₂ = (16/5) (B(2) A(4) - B(4) A(2))`. -/
theorem t6_det_abstract (h : T6Hyp A B Ar Br κ) :
    Ar 0 = 16 / 5 * (B 2 * A 4 - B 4 * A 2) := by
  have h1 := t6CasReg_zero_eq h
  rw [t6CasReg_zero] at h1
  linear_combination h1 / 720

end core

end Tower.C6
