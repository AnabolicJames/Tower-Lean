import Mathlib
import Tower.C6.PMInst

/-!
# Wave C6-L144: `RI₁(lE₄(x)) = 0`

The distribution relation `lc₄(0, y) + lc₄(1/2, y) = 2 lc₄(0, 2y)` (`lc_six_relations`) gives
`lE₄(1/2)(y) = 2 lE₄(0)(2y) - lE₄(0)(y)` (`lE4_half_eq`).  Hence (`rp_lE4_half`)
`rp lE₄(1/2) (y) = rp lE₄(0) (2y) - rp lE₄(0) (y)`, and since `y ↦ 2y` keeps constant terms
(`HasCTtop.comp_mul`, `HasCTzero.comp_mul`), `RI1_lE4_half`: `RI₁(lE₄(1/2)) = 0`.  With `RI1_lE_const` (L130):
`RI1_lE4_zero`: `RI₁(lE₄(x)) = 0` for `x ∈ (0,1)`; with L131: `RI1_lE4_zero_pt`: `RI₁(lE₄(0)) = F̃₂(0)`.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

theorem HasCTtop.comp_mul {F : ℝ → ℝ} {c a : ℝ} (hF : HasCTtop F c) (ha : 0 < a) :
    HasCTtop (fun Y => F (a * Y)) c := by
  obtain ⟨p, hp0, hp⟩ := hF
  refine ⟨p.comp (Polynomial.C a * Polynomial.X), ?_, ?_⟩
  · rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, mul_zero, ← Polynomial.coeff_zero_eq_eval_zero, hp0]
  · have h := hp.comp (tendsto_id.const_mul_atTop ha)
    refine h.congr (fun Y => ?_)
    simp only [Function.comp_apply, id_eq, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]

theorem HasCTzero.comp_mul {F : ℝ → ℝ} {c a : ℝ} (hF : HasCTzero F c) (ha : 0 < a) :
    HasCTzero (fun y => F (a * y)) c := by
  have h := HasCTtop.comp_mul (F := fun Y => F Y⁻¹) hF (inv_pos.mpr ha)
  refine h.congr' (Eventually.of_forall (fun Y => ?_))
  show F (a⁻¹ * Y)⁻¹ = F (a * Y⁻¹)
  rw [mul_inv, inv_inv]

theorem lE4_half_eq {y : ℝ} (hy : 0 < y) : lE 4 (1 / 2) y = 2 * lE 4 0 (2 * y) + (-1) * lE 4 0 y := by
  have h := (lc_six_relations 4 hy).1
  unfold lE
  linarith

theorem rp_lE4_half {y : ℝ} (hy : 0 < y) :
    rp (lE 4 (1 / 2)) y = rp (lE 4 0) (2 * y) - rp (lE 4 0) y := by
  have hf := isPP_lE_four_zero
  have hc : ContinuousOn (lE 4 0) (Ioi 0) := hf.continuousOn
  have hint : ∀ a b : ℝ, 0 < a → 0 < b → IntervalIntegrable (lE 4 0) volume a b := by
    intro a b ha hb
    refine (hc.mono ?_).intervalIntegrable
    intro t ht
    rcases Set.mem_uIcc.mp ht with h | h
    · exact lt_of_lt_of_le ha h.1
    · exact lt_of_lt_of_le hb h.1
  have hsplit : ∀ Y : ℝ, 0 < Y → ∫ t in (1 : ℝ)..Y, lE 4 (1 / 2) t
      = (∫ t in (1 : ℝ)..2 * Y, lE 4 0 t) - (∫ t in (1 : ℝ)..2, lE 4 0 t) - ∫ t in (1 : ℝ)..Y, lE 4 0 t := by
    intro Y hY
    have e1 : ∫ t in (1 : ℝ)..Y, lE 4 (1 / 2) t = ∫ t in (1 : ℝ)..Y, (2 * lE 4 0 (2 * t) + (-1) * lE 4 0 t) :=
      intervalIntegral.integral_congr (fun t ht => lE4_half_eq (uIcc_one_subset hY ht))
    have hcY : ContinuousOn (fun t => lE 4 0 (2 * t)) (uIcc 1 Y) :=
      hc.comp (continuousOn_const.mul continuousOn_id) (fun t ht => by
        have h0 : (0 : ℝ) < t := uIcc_one_subset hY ht
        exact Set.mem_Ioi.mpr (by linarith))
    have i1 : IntervalIntegrable (fun t => 2 * lE 4 0 (2 * t)) volume 1 Y := hcY.intervalIntegrable.const_mul 2
    have i2 : IntervalIntegrable (fun t => (-1) * lE 4 0 t) volume 1 Y := (hint 1 Y one_pos hY).const_mul (-1)
    have e2 : ∫ t in (1 : ℝ)..Y, lE 4 0 (2 * t) = 2⁻¹ * ∫ t in (2 : ℝ) * 1..2 * Y, lE 4 0 t := by
      rw [intervalIntegral.integral_comp_mul_left (lE 4 0) two_ne_zero, smul_eq_mul]
    have e3 : ∫ t in (2 : ℝ) * 1..2 * Y, lE 4 0 t = (∫ t in (1 : ℝ)..2 * Y, lE 4 0 t) - ∫ t in (1 : ℝ)..2, lE 4 0 t := by
      rw [show (2 : ℝ) * 1 = 2 by norm_num]
      exact (intervalIntegral.integral_interval_sub_left (hint 1 (2 * Y) one_pos (by positivity))
        (hint 1 2 one_pos two_pos)).symm
    rw [e1, intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, e2, e3]
    ring
  have hT : CTtop (fun Y => ∫ t in (1 : ℝ)..Y, lE 4 (1 / 2) t)
      = CTtop (fun Y => ∫ t in (1 : ℝ)..Y, lE 4 0 t) + -(∫ t in (1 : ℝ)..2, lE 4 0 t)
        + -1 * CTtop (fun Y => ∫ t in (1 : ℝ)..Y, lE 4 0 t) := by
    have h1 := hf.hasCTtop_integral
    have h2 := h1.comp_mul two_pos
    have h3 := (h2.add (HasCTtop.of_tendsto (tendsto_const_nhds (x := -(∫ t in (1 : ℝ)..2, lE 4 0 t))))).add
      (h1.const_mul (-1))
    rw [CTtop_eq h1]
    refine CTtop_eq (h3.congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with Y hY
    rw [hsplit Y hY]
    ring
  unfold rp
  rw [hT, hsplit y hy]
  ring

theorem RI1_lE4_half : RI1 (lE 4 (1 / 2)) = 0 := by
  obtain ⟨c, hc⟩ := isLetter_lE_four_zero.hasPP_rp.hasCTzero
  have h2 := hc.comp_mul two_pos
  have h3 := h2.add (hc.const_mul (-1))
  have hpt : ∀ y, 0 < y → rp (lE 4 (1 / 2)) y = rp (lE 4 0) (2 * y) + -1 * rp (lE 4 0) y := fun y hy => by
    rw [rp_lE4_half hy]
    ring
  unfold RI1
  exact (CTzero_congr hpt).trans ((CTzero_eq h3).trans (by ring))

/-- **`RI₁(lE₄(x)) = 0`** for `x ∈ (0,1)`. -/
theorem RI1_lE4_zero {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : RI1 (lE 4 x) = 0 := by
  rw [RI1_lE_const (k := 4) (by norm_num) (⟨2, rfl⟩ : Even 4) (x0 := 1 / 2) (by norm_num) (by norm_num) hx0 hx1]
  exact RI1_lE4_half

theorem RI1_lE4_zero_pt : RI1 (lE 4 0) = Fbt 2 0 := by
  have h := RI1_lE4_jump (x := 1 / 2) (by norm_num) (by norm_num)
  rw [RI1_lE4_half] at h
  linarith

end Tower.C6
