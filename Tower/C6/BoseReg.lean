import Mathlib
import Tower.C6.BoseLin

/-!
# Bose chains IV: the depth-two regularisation and the bridges to `Jb` and `Tb`

* The depth-two analogue of the per-`u` relation, integrated with weight one, is the **regularised depth-two relation**
  `BC2((x+y)ᵇ - yᵇ) = b!/(b+1)! · F̃_{b+1}(0)` (**`reg1`**, `b ≥ 1`);
* **`Jb_bridge`**: `J(b,c) = ∫ Vᵇ S(V) F̃_c(V)` is the chain integral `BC2(xᵇ (x+y)ᶜ)`;
* **`Tb_bridge`**: `T = ∫ S(V) G(V)²` is `2 BC3(x² (x+y)²)`, from `G(V)² = 2∫₀^V u² S(u) G(u) du` (**`Gb2_sq_eq`**) and two
  triangle interchanges.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory
open scoped ENNReal

/-! ### The regularised depth-two relation -/

noncomputable def B1J (b : ℕ) : ℝ≥0∞ := ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ b * Sb t)

noncomputable def B1Phi (b : ℕ) (u : ℝ) : ℝ≥0∞ := ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ b * Sb (t + u))

noncomputable def B1Psi (b : ℕ) (u : ℝ) : ℝ≥0∞ := ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ b * (Sb t * Sb (t + u)))

noncomputable def B1A (b : ℕ) (u : ℝ) : ℝ≥0∞ := ∫⁻ t in Ioo (0 : ℝ) u, ENNReal.ofReal (t ^ b * Sb t)

noncomputable def B1D (b : ℕ) (u : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (((t + u) ^ b - t ^ b) * Sb (t + u))

theorem perU1_stuffle (b : ℕ) {u : ℝ} (hu : 0 < u) :
    ENNReal.ofReal (Sb u) * B1J b = ENNReal.ofReal (Sb u) * B1Phi b u + B1Phi b u + B1Psi b u := by
  have hS := measurable_Sb
  have hpt : ∀ t ∈ Ioi (0 : ℝ), ENNReal.ofReal (Sb u) * ENNReal.ofReal (t ^ b * Sb t)
      = ENNReal.ofReal (Sb u) * ENNReal.ofReal (t ^ b * Sb (t + u)) + ENNReal.ofReal (t ^ b * Sb (t + u))
        + ENNReal.ofReal (t ^ b * (Sb t * Sb (t + u))) := by
    intro t ht
    have ht' : 0 < t := ht
    have hu' := (Sb_pos hu).le
    have p1 := (Sb_pos ht').le
    have p2 := (Sb_pos (add_pos ht' hu)).le
    have hb := pow_nonneg ht'.le b
    have q1 : 0 ≤ Sb u * (t ^ b * Sb (t + u)) := by positivity
    have q2 : 0 ≤ t ^ b * Sb (t + u) := by positivity
    have q3 : 0 ≤ t ^ b * (Sb t * Sb (t + u)) := by positivity
    have e := Sb_mul hu ht'
    rw [← ENNReal.ofReal_mul hu', ← ENNReal.ofReal_mul hu', ← ENNReal.ofReal_add q1 q2,
      ← ENNReal.ofReal_add (add_nonneg q1 q2) q3]
    congr 1
    linear_combination (t ^ b) * e
  have m1 : Measurable fun t : ℝ => ENNReal.ofReal (Sb u) * ENNReal.ofReal (t ^ b * Sb (t + u)) := by fun_prop
  have m2 : Measurable fun t : ℝ => ENNReal.ofReal (t ^ b * Sb (t + u)) := by fun_prop
  calc ENNReal.ofReal (Sb u) * B1J b
      = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Sb u) * ENNReal.ofReal (t ^ b * Sb t) :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ = ∫⁻ t in Ioi (0 : ℝ), (ENNReal.ofReal (Sb u) * ENNReal.ofReal (t ^ b * Sb (t + u))
          + ENNReal.ofReal (t ^ b * Sb (t + u)) + ENNReal.ofReal (t ^ b * (Sb t * Sb (t + u)))) :=
        setLIntegral_congr_fun measurableSet_Ioi hpt
    _ = (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Sb u) * ENNReal.ofReal (t ^ b * Sb (t + u)))
          + (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ b * Sb (t + u)))
          + ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ b * (Sb t * Sb (t + u))) := by
        have m12 : Measurable fun t : ℝ => ENNReal.ofReal (Sb u) * ENNReal.ofReal (t ^ b * Sb (t + u))
            + ENNReal.ofReal (t ^ b * Sb (t + u)) := by fun_prop
        rw [lintegral_add_left m12, lintegral_add_left m1]
    _ = ENNReal.ofReal (Sb u) * B1Phi b u + B1Phi b u + B1Psi b u := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        rfl

theorem perU1_split (b : ℕ) {u : ℝ} (hu : 0 < u) : B1J b = B1A b u + B1Phi b u + B1D b u := by
  have hS := measurable_Sb
  unfold B1J
  rw [lint_split (fun t => ENNReal.ofReal (t ^ b * Sb t)) hu]
  have hpt : ∀ t ∈ Ioi (0 : ℝ), ENNReal.ofReal ((t + u) ^ b * Sb (t + u))
      = ENNReal.ofReal (t ^ b * Sb (t + u)) + ENNReal.ofReal (((t + u) ^ b - t ^ b) * Sb (t + u)) := by
    intro t ht
    have ht' : 0 < t := ht
    have p2 := (Sb_pos (add_pos ht' hu)).le
    have hb := pow_nonneg ht'.le b
    have hd : 0 ≤ (t + u) ^ b - t ^ b := sub_nonneg.mpr (pow_le_pow_left₀ ht'.le (by linarith) b)
    have q1 : 0 ≤ t ^ b * Sb (t + u) := by positivity
    have q2 : 0 ≤ ((t + u) ^ b - t ^ b) * Sb (t + u) := mul_nonneg hd p2
    rw [← ENNReal.ofReal_add q1 q2]
    congr 1
    ring
  have m2 : Measurable fun t : ℝ => ENNReal.ofReal (t ^ b * Sb (t + u)) := by fun_prop
  rw [setLIntegral_congr_fun measurableSet_Ioi hpt, lintegral_add_left m2, add_assoc]
  rfl

theorem B1Phi_ne_top (b : ℕ) {u : ℝ} (hu : 0 < u) : B1Phi b u ≠ ∞ := by
  unfold B1Phi
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Gb_integrand b hu)]
  · exact ENNReal.ofReal_ne_top
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv' : 0 < v := hv
    exact mul_nonneg (pow_nonneg hv'.le b) (Sb_pos (add_pos hv' hu)).le

theorem perU1_rel (b : ℕ) {u : ℝ} (hu : 0 < u) :
    ENNReal.ofReal (Sb u) * B1A b u + ENNReal.ofReal (Sb u) * B1D b u = B1Phi b u + B1Psi b u := by
  have h1 := perU1_stuffle b hu
  have h2 := perU1_split b hu
  have hfin : ENNReal.ofReal (Sb u) * B1Phi b u ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (B1Phi_ne_top b hu)
  have key : (ENNReal.ofReal (Sb u) * B1A b u + ENNReal.ofReal (Sb u) * B1D b u) + ENNReal.ofReal (Sb u) * B1Phi b u
      = (B1Phi b u + B1Psi b u) + ENNReal.ofReal (Sb u) * B1Phi b u := by
    calc (ENNReal.ofReal (Sb u) * B1A b u + ENNReal.ofReal (Sb u) * B1D b u) + ENNReal.ofReal (Sb u) * B1Phi b u
        = ENNReal.ofReal (Sb u) * (B1A b u + B1Phi b u + B1D b u) := by ring
      _ = ENNReal.ofReal (Sb u) * B1J b := by rw [h2]
      _ = ENNReal.ofReal (Sb u) * B1Phi b u + B1Phi b u + B1Psi b u := h1
      _ = (B1Phi b u + B1Psi b u) + ENNReal.ofReal (Sb u) * B1Phi b u := by ring
  exact (ENNReal.add_left_inj hfin).mp key

theorem conv1_A (b : ℕ) :
    ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Sb u) * B1A b u = BC2 (fun x _ => x ^ b) := by
  have hS := measurable_Sb
  have hm : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (Sb p.1) * ENNReal.ofReal (p.2 ^ b * Sb p.2) := by fun_prop
  calc ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Sb u) * B1A b u
      = ∫⁻ u in Ioi (0 : ℝ), ∫⁻ t in Ioo (0 : ℝ) u, ENNReal.ofReal (Sb u) * ENNReal.ofReal (t ^ b * Sb t) := by
        refine lintegral_congr (fun u => ?_)
        unfold B1A
        exact (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Sb (s + t)) * ENNReal.ofReal (t ^ b * Sb t) :=
        tri_swap (fun u t => ENNReal.ofReal (Sb u) * ENNReal.ofReal (t ^ b * Sb t)) hm
    _ = BC2 (fun x _ => x ^ b) := by
        unfold BC2
        refine setLIntegral_congr_fun measurableSet_Ioi (fun t ht => setLIntegral_congr_fun measurableSet_Ioi
          (fun s hs => ?_))
        have ht' : 0 < t := ht
        have hs' : 0 < s := hs
        show ENNReal.ofReal (Sb (s + t)) * ENNReal.ofReal (t ^ b * Sb t) = ENNReal.ofReal (t ^ b * (Sb t * Sb (t + s)))
        have h0 : 0 ≤ Sb (s + t) := (Sb_pos (add_pos hs' ht')).le
        rw [← ENNReal.ofReal_mul h0, add_comm s t]
        congr 1
        ring

theorem conv1_D (b : ℕ) :
    ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Sb u) * B1D b u = BC2 (fun x y => (x + y) ^ b - y ^ b) := by
  unfold BC2
  refine setLIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
  have hx' : 0 < x := hx
  show ENNReal.ofReal (Sb x) * B1D b x
    = ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (((x + y) ^ b - y ^ b) * (Sb x * Sb (x + y)))
  unfold B1D
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi (fun y _ => ?_)
  show ENNReal.ofReal (Sb x) * ENNReal.ofReal (((y + x) ^ b - y ^ b) * Sb (y + x))
    = ENNReal.ofReal (((x + y) ^ b - y ^ b) * (Sb x * Sb (x + y)))
  rw [← ENNReal.ofReal_mul (Sb_pos hx').le, add_comm y x]
  congr 1
  ring

theorem conv1_Psi (b : ℕ) : ∫⁻ u in Ioi (0 : ℝ), B1Psi b u = BC2 (fun x _ => x ^ b) := by
  have hS := measurable_Sb
  have hm : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (p.2 ^ b * (Sb p.2 * Sb (p.2 + p.1))) := by fun_prop
  unfold B1Psi BC2
  rw [lintegral_lintegral_swap (f := fun u t => ENNReal.ofReal (t ^ b * (Sb t * Sb (t + u)))) hm.aemeasurable]
  try rfl

theorem conv1_Phi (b : ℕ) (hb : 1 ≤ b) :
    ∫⁻ u in Ioi (0 : ℝ), B1Phi b u
      = ENNReal.ofReal ((b.factorial : ℝ) / ((b + 1).factorial : ℝ) * Fbt (b + 1) 0) := by
  have hS := measurable_Sb
  have hm : Measurable fun p : ℝ × ℝ => ENNReal.ofReal ((p.1 - p.2) ^ b * Sb p.1) := by fun_prop
  have hc : 0 ≤ (b.factorial : ℝ) / ((b + 1).factorial : ℝ) := by positivity
  calc ∫⁻ u in Ioi (0 : ℝ), B1Phi b u
      = ∫⁻ u in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((t + u - u) ^ b * Sb (t + u)) := by
        unfold B1Phi
        refine lintegral_congr (fun u => lintegral_congr (fun t => ?_))
        rw [add_sub_cancel_right]
    _ = ∫⁻ v in Ioi (0 : ℝ), ∫⁻ u in Ioo (0 : ℝ) v, ENNReal.ofReal ((v - u) ^ b * Sb v) :=
        (tri_swap (fun v u => ENNReal.ofReal ((v - u) ^ b * Sb v)) hm).symm
    _ = ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal ((b.factorial : ℝ) / ((b + 1).factorial : ℝ) * (v ^ (b + 1) * Sb v)) := by
        refine setLIntegral_congr_fun measurableSet_Ioi (fun v hv => ?_)
        have hv' : 0 < v := hv
        show ∫⁻ u in Ioo (0 : ℝ) v, ENNReal.ofReal ((v - u) ^ b * Sb v)
          = ENNReal.ofReal ((b.factorial : ℝ) / ((b + 1).factorial : ℝ) * (v ^ (b + 1) * Sb v))
        have hpt : ∀ u ∈ Ioo (0 : ℝ) v, ENNReal.ofReal ((v - u) ^ b * Sb v)
            = ENNReal.ofReal (u ^ 0 * (v - u) ^ b) * ENNReal.ofReal (Sb v) := by
          intro u hu
          have h1 : 0 ≤ u ^ 0 * (v - u) ^ b := by
            rw [pow_zero, one_mul]
            exact pow_nonneg (by linarith [hu.2]) b
          rw [← ENNReal.ofReal_mul h1]
          congr 1
          ring
        rw [setLIntegral_congr_fun measurableSet_Ioo hpt, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
        have hcont : Continuous fun u : ℝ => u ^ 0 * (v - u) ^ b := by fun_prop
        rw [lint_Ioo_eq_ofReal hcont hv'.le (fun u hu => by
          rw [pow_zero, one_mul]; exact pow_nonneg (by linarith [hu.2]) b), beta_int 0 b v]
        have hB : 0 ≤ ((Nat.factorial 0 : ℝ) * (b.factorial : ℝ)) / ((0 + b + 1).factorial : ℝ) * v ^ (0 + b + 1) := by
          positivity
        rw [← ENNReal.ofReal_mul hB]
        congr 1
        rw [Nat.factorial_zero, show 0 + b + 1 = b + 1 by omega]
        push_cast
        ring
    _ = ENNReal.ofReal ((b.factorial : ℝ) / ((b + 1).factorial : ℝ) * Fbt (b + 1) 0) := by
        have hI : IntegrableOn (fun v => (b.factorial : ℝ) / ((b + 1).factorial : ℝ) * (v ^ (b + 1) * Sb v)) (Ioi 0) :=
          (integrableOn_pow_mul_Sb (b + 1) (by omega)).const_mul _
        rw [← ofReal_integral_eq_lintegral_ofReal hI, integral_const_mul]
        · rfl
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
          have hv' : 0 < v := hv
          exact mul_nonneg hc (mul_nonneg (pow_nonneg hv'.le _) (Sb_pos hv').le)

/-- **The regularised depth-two relation** `BC2((x+y)ᵇ - yᵇ) = b!/(b+1)! F̃_{b+1}(0)`. -/
theorem reg1 (b : ℕ) (hb : 1 ≤ b) :
    BC2 (fun x y => (x + y) ^ b - y ^ b)
      = ENNReal.ofReal ((b.factorial : ℝ) / ((b + 1).factorial : ℝ) * Fbt (b + 1) 0) := by
  have hS := measurable_Sb
  have mD : Measurable (B1D b) := by
    unfold B1D
    have h : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (((p.2 + p.1) ^ b - p.2 ^ b) * Sb (p.2 + p.1)) := by fun_prop
    exact h.lintegral_prod_right'
  have mPsi : Measurable (B1Psi b) := by
    unfold B1Psi
    have h : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (p.2 ^ b * (Sb p.2 * Sb (p.2 + p.1))) := by fun_prop
    exact h.lintegral_prod_right'
  have mD' : Measurable fun u : ℝ => ENNReal.ofReal (Sb u) * B1D b u := by fun_prop
  have key : ∫⁻ u in Ioi (0 : ℝ), (ENNReal.ofReal (Sb u) * B1A b u + ENNReal.ofReal (Sb u) * B1D b u)
      = ∫⁻ u in Ioi (0 : ℝ), (B1Phi b u + B1Psi b u) :=
    setLIntegral_congr_fun measurableSet_Ioi (fun u hu => perU1_rel b (show (0 : ℝ) < u from hu))
  rw [lintegral_add_right _ mD', lintegral_add_right _ mPsi, conv1_A, conv1_D, conv1_Phi b hb, conv1_Psi] at key
  have hfin : BC2 (fun x _ => x ^ b) ≠ ∞ := by
    have e : BC2 (fun x _ => x ^ b) = BC2m b 0 := by
      unfold BC2m
      congr 1
      funext x y
      ring
    rw [e]
    exact BC2m_fin hb
  rw [add_comm (ENNReal.ofReal _) _] at key
  exact (ENNReal.add_right_inj hfin).mp key

/-! ### The bridge to `Jb` -/

/-- **`J(b,c)` is a depth-two chain integral.** -/
theorem Jb_bridge (b c : ℕ) (hb : 1 ≤ b) (hc : 1 ≤ c) : ENNReal.ofReal (Jb b c) = BC2 (gw b c) := by
  unfold Jb BC2
  rw [ofReal_integral_eq_lintegral_ofReal (integrableOn_Jb b c hb hc)]
  · refine setLIntegral_congr_fun measurableSet_Ioi (fun V hV => ?_)
    have hV' : 0 < V := hV
    show ENNReal.ofReal (V ^ b * Sb V * Fbt c V)
      = ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (gw b c V y * (Sb V * Sb (V + y)))
    have h0 : 0 ≤ V ^ b * Sb V := mul_nonneg (pow_nonneg hV'.le b) (Sb_pos hV').le
    have hF : ENNReal.ofReal (Fbt c V) = ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal ((V + y) ^ c * Sb (V + y)) := by
      unfold Fbt
      rw [ofReal_integral_eq_lintegral_ofReal (integrableOn_pow_mul_Sb_Ioi c hV')]
      · rw [← lint_shift (fun v => ENNReal.ofReal (v ^ c * Sb v)) V]
        refine setLIntegral_congr_fun measurableSet_Ioi (fun y _ => ?_)
        show ENNReal.ofReal ((y + V) ^ c * Sb (y + V)) = ENNReal.ofReal ((V + y) ^ c * Sb (V + y))
        rw [add_comm y V]
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
        have hv' : V < v := hv
        exact mul_nonneg (pow_nonneg (by linarith) c) (Sb_pos (by linarith)).le
    rw [ENNReal.ofReal_mul h0, hF, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi (fun y _ => ?_)
    show ENNReal.ofReal (V ^ b * Sb V) * ENNReal.ofReal ((V + y) ^ c * Sb (V + y))
      = ENNReal.ofReal (gw b c V y * (Sb V * Sb (V + y)))
    rw [← ENNReal.ofReal_mul h0]
    congr 1
    unfold gw
    ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with V hV
    have hV' : 0 < V := hV
    exact mul_nonneg (mul_nonneg (pow_nonneg hV'.le b) (Sb_pos hV').le) (Fbt_nonneg c hV'.le)

/-! ### The bridge to `Tb` -/

/-- `G(V)² = 2 ∫₀^V u² S(u) G(u) du`. -/
theorem Gb2_sq_eq {V : ℝ} (hV : 0 ≤ V) : Gb2 V ^ 2 = 2 * ∫ u in (0 : ℝ)..V, u ^ 2 * Sb u * Gb2 u := by
  have hcG : ContinuousOn Gb2 (Icc 0 V) := by
    intro u hu
    rcases eq_or_lt_of_le hu.1 with h | h
    · subst h
      exact (continuousWithinAt_const.sub (continuousWithinAt_Fbt 2 (by norm_num))).mono Icc_subset_Ici_self
    · exact (continuousOn_Gb2.continuousAt (Ioi_mem_nhds h)).continuousWithinAt
  have hd : ∀ u ∈ Ioo (0 : ℝ) V, HasDerivAt (fun u => Gb2 u ^ 2) (2 * (u ^ 2 * Sb u * Gb2 u)) u := by
    intro u hu
    have h1 : HasDerivAt Gb2 (u ^ 2 * Sb u) u := by
      have h := (hasDerivAt_const u (Fbt 2 0)).sub (hasDerivAt_Fbt 2 (by norm_num) hu.1)
      exact h.congr_deriv (by ring)
    exact (h1.pow 2).congr_deriv (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)
  have hint : IntervalIntegrable (fun u => 2 * (u ^ 2 * Sb u * Gb2 u)) volume 0 V := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hV]
    exact ((integrableOn_Sb_pow_Gb2 1).mono_set Ioc_subset_Ioi_self).const_mul 2
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hV (hcG.pow 2) hd hint
  have hG0 : Gb2 0 = 0 := by
    unfold Gb2
    ring
  rw [intervalIntegral.integral_const_mul] at h
  simp only [Pi.pow_apply, hG0] at h
  rw [h]
  ring

theorem ofReal_Gb2 {u : ℝ} (hu : 0 < u) :
    ENNReal.ofReal (Gb2 u) = ∫⁻ t in Ioo (0 : ℝ) u, ENNReal.ofReal (t ^ 2 * Sb t) := by
  rw [Gb2_eq hu.le, integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal ((integrableOn_pow_mul_Sb 2 (by norm_num)).mono_set Ioo_subset_Ioi_self)]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact mul_nonneg (pow_nonneg ht.1.le 2) (Sb_pos ht.1).le

/-- `L(u) = ∫₀^u t² S(t)` in `ℝ≥0∞`. -/
noncomputable def BL (u : ℝ) : ℝ≥0∞ := ∫⁻ t in Ioo (0 : ℝ) u, ENNReal.ofReal (t ^ 2 * Sb t)

theorem measurable_BL : Measurable BL := by
  refine Monotone.measurable (fun u u' huu' => ?_)
  exact lintegral_mono_set (Ioo_subset_Ioo_right huu')

/-- `K(u) = ∫₀^∞ S(s+u) ds` in `ℝ≥0∞`. -/
noncomputable def BK (u : ℝ) : ℝ≥0∞ := ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Sb (s + u))

theorem measurable_BK : Measurable BK := by
  have hS := measurable_Sb
  have h : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (Sb (p.2 + p.1)) := by fun_prop
  exact h.lintegral_prod_right'

set_option maxHeartbeats 1000000 in
/-- **`T` is a depth-three chain integral**: `T = 2 BC3(x² (x+y)²)`. -/
theorem Tb_bridge : ENNReal.ofReal Tb = ENNReal.ofReal 2 * BC3 (fun x y _ => x ^ 2 * (x + y) ^ 2) := by
  have hS := measurable_Sb
  have mL := measurable_BL
  have mK := measurable_BK
  have mf : Measurable fun t : ℝ => ENNReal.ofReal (t ^ 2 * Sb t) := by fun_prop
  -- step 1: T as a lintegral with `G² = 2 ∫ u² S G`
  have s1 : ENNReal.ofReal Tb = ENNReal.ofReal 2 * ∫⁻ V in Ioi (0 : ℝ), ∫⁻ u in Ioo (0 : ℝ) V,
      ENNReal.ofReal (Sb V) * (ENNReal.ofReal (u ^ 2 * Sb u) * BL u) := by
    unfold Tb
    rw [ofReal_integral_eq_lintegral_ofReal integrableOn_Sb_Gb2_sq]
    · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioi (fun V hV => ?_)
      have hV' : 0 < V := hV
      show ENNReal.ofReal (Sb V * Gb2 V ^ 2) = ENNReal.ofReal 2 * ∫⁻ u in Ioo (0 : ℝ) V,
        ENNReal.ofReal (Sb V) * (ENNReal.ofReal (u ^ 2 * Sb u) * BL u)
      have hSV := (Sb_pos hV').le
      have hI : IntegrableOn (fun u => u ^ 2 * Sb u * Gb2 u) (Ioo 0 V) :=
        (integrableOn_Sb_pow_Gb2 1).mono_set Ioo_subset_Ioi_self
      rw [Gb2_sq_eq hV'.le, ENNReal.ofReal_mul hSV, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        intervalIntegral.integral_of_le hV'.le, integral_Ioc_eq_integral_Ioo,
        ofReal_integral_eq_lintegral_ofReal hI]
      · calc ENNReal.ofReal (Sb V) * (ENNReal.ofReal 2
              * ∫⁻ u in Ioo (0 : ℝ) V, ENNReal.ofReal (u ^ 2 * Sb u * Gb2 u))
            = ENNReal.ofReal 2 * (ENNReal.ofReal (Sb V)
              * ∫⁻ u in Ioo (0 : ℝ) V, ENNReal.ofReal (u ^ 2 * Sb u * Gb2 u)) := by ring
          _ = ENNReal.ofReal 2 * ∫⁻ u in Ioo (0 : ℝ) V,
              ENNReal.ofReal (Sb V) * (ENNReal.ofReal (u ^ 2 * Sb u) * BL u) := by
            congr 1
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine setLIntegral_congr_fun measurableSet_Ioo (fun u hu => ?_)
            show ENNReal.ofReal (Sb V) * ENNReal.ofReal (u ^ 2 * Sb u * Gb2 u)
              = ENNReal.ofReal (Sb V) * (ENNReal.ofReal (u ^ 2 * Sb u) * BL u)
            have h0 : 0 ≤ u ^ 2 * Sb u := mul_nonneg (pow_nonneg hu.1.le 2) (Sb_pos hu.1).le
            rw [ENNReal.ofReal_mul h0, ofReal_Gb2 hu.1]
            rfl
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        exact mul_nonneg (mul_nonneg (pow_nonneg hu.1.le 2) (Sb_pos hu.1).le) (Gb2_nonneg hu.1.le)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with V hV
      have hV' : 0 < V := hV
      exact mul_nonneg (Sb_pos hV').le (pow_nonneg (Gb2_nonneg hV'.le) 2)
  -- step 2: the outer triangle interchange
  have hm1 : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (Sb p.1) * (ENNReal.ofReal (p.2 ^ 2 * Sb p.2) * BL p.2) := by
    fun_prop
  have s2 := tri_swap (fun V u => ENNReal.ofReal (Sb V) * (ENNReal.ofReal (u ^ 2 * Sb u) * BL u)) hm1
  -- step 3: pull `K(u)` out and the inner integral in
  have s3 : ∫⁻ u in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ),
        ENNReal.ofReal (Sb (s + u)) * (ENNReal.ofReal (u ^ 2 * Sb u) * BL u)
      = ∫⁻ u in Ioi (0 : ℝ), ∫⁻ t in Ioo (0 : ℝ) u,
        BK u * ENNReal.ofReal (u ^ 2 * Sb u) * ENNReal.ofReal (t ^ 2 * Sb t) := by
    refine lintegral_congr (fun u => ?_)
    have mf2 : Measurable fun s : ℝ => ENNReal.ofReal (Sb (s + u)) := by fun_prop
    rw [lintegral_mul_const _ mf2]
    unfold BL
    rw [← mul_assoc, ← lintegral_const_mul _ mf]
    rfl
  -- step 4: the inner triangle interchange
  have hm2 : Measurable fun p : ℝ × ℝ => BK p.1 * ENNReal.ofReal (p.1 ^ 2 * Sb p.1) * ENNReal.ofReal (p.2 ^ 2 * Sb p.2) := by
    fun_prop
  have s4 := tri_swap (fun u t => BK u * ENNReal.ofReal (u ^ 2 * Sb u) * ENNReal.ofReal (t ^ 2 * Sb t)) hm2
  -- step 5: expand `K` and match the chain integral
  have s5 : ∫⁻ t in Ioi (0 : ℝ), ∫⁻ r in Ioi (0 : ℝ),
        BK (r + t) * ENNReal.ofReal ((r + t) ^ 2 * Sb (r + t)) * ENNReal.ofReal (t ^ 2 * Sb t)
      = BC3 (fun x y _ => x ^ 2 * (x + y) ^ 2) := by
    unfold BC3
    refine setLIntegral_congr_fun measurableSet_Ioi (fun t ht => setLIntegral_congr_fun measurableSet_Ioi
      (fun r hr => ?_))
    have ht' : 0 < t := ht
    have hr' : 0 < r := hr
    show BK (r + t) * ENNReal.ofReal ((r + t) ^ 2 * Sb (r + t)) * ENNReal.ofReal (t ^ 2 * Sb t)
      = ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (t ^ 2 * (t + r) ^ 2 * (Sb t * Sb (t + r) * Sb (t + r + s)))
    unfold BK
    rw [mul_assoc, ← lintegral_mul_const' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
    refine setLIntegral_congr_fun measurableSet_Ioi (fun s hs => ?_)
    have hs' : 0 < s := hs
    show ENNReal.ofReal (Sb (s + (r + t))) * (ENNReal.ofReal ((r + t) ^ 2 * Sb (r + t)) * ENNReal.ofReal (t ^ 2 * Sb t))
      = ENNReal.ofReal (t ^ 2 * (t + r) ^ 2 * (Sb t * Sb (t + r) * Sb (t + r + s)))
    have p1 := (Sb_pos (add_pos hs' (add_pos hr' ht'))).le
    have p2 : 0 ≤ (r + t) ^ 2 * Sb (r + t) := mul_nonneg (pow_nonneg (by linarith) 2) (Sb_pos (by linarith)).le
    rw [← ENNReal.ofReal_mul p2, ← ENNReal.ofReal_mul p1, show s + (r + t) = t + r + s by ring, add_comm r t]
    congr 1
    ring
  rw [s1]
  congr 1
  exact s2.trans (s3.trans (s4.trans s5))

end Tower.C6
