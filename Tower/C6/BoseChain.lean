import Mathlib
import Tower.C6.PairGroupsD

/-!
# Bose chains I: the five-term identity and the per-`u` depth-three relation

The triple group of `f_L` carries the depth-three Bose constant `T = ∫₀^∞ S G²` (`Tb`), a weight-seven multiple zeta value.  Its value
follows from the double shuffle relations of the Bose integrals together with their regularisation, all of which come from one
algebraic fact.  With `S(v) = 1/(e^{2πv} - 1)` and two applications of `Sb_mul`:

**`Sb_five`**: `S(u) S(t) S(t+y) = S(u) S(t+u) S(t+u+y) + S(t+u) S(t+u+y) + S(t) S(t+u) S(t+u+y) + S(t) S(t+y+u) + S(t) S(t+y) S(t+y+u)`

(every term on the right is a product of `S` at the partial sums of a chain).  Integrated over `(t, y)` against `g(t,y) = tᵇ(t+y)ᶜ`
(in `ℝ≥0∞`, so no integrability conditions arise) it gives, for each `u > 0`, the per-`u` stuffle
`S(u)·J = S(u)Φ(u) + Φ(u) + Ψ₃(u) + Ψ₄(u) + Ψ₅(u)` (**`perU_stuffle`**), and splitting `t` at `u`,
`J = A(u) + Φ(u) + D(u)` (**`perU_split`**).  `Φ(u)` is finite for `u > 0` (**`BPhi_ne_top`**), so the two combine to the
**per-`u` relation** (**`perU_rel`**) `S(u)A(u) + S(u)D(u) = Φ(u) + Ψ₃(u) + Ψ₄(u) + Ψ₅(u)`, which holds for every `u > 0` without any
divergent term; integrated against `uᵃ` it is the double shuffle relation for `a ≥ 1` and its regularisation for `a = 0`.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory
open scoped ENNReal

/-! ### The five-term identity -/

/-- **The five-term Bose identity.** -/
theorem Sb_five {u t y : ℝ} (hu : 0 < u) (ht : 0 < t) (hy : 0 < y) :
    Sb u * Sb t * Sb (t + y) = Sb u * Sb (t + u) * Sb (t + u + y) + Sb (t + u) * Sb (t + u + y)
      + Sb t * Sb (t + u) * Sb (t + u + y) + Sb t * Sb (t + (y + u)) + Sb t * Sb (t + y) * Sb (t + y + u) := by
  have h1 := Sb_mul hu ht
  have h2 := Sb_mul hu (add_pos ht hy)
  have e1 : Sb (t + u + y) = Sb (t + y + u) := by congr 1; ring
  have e2 : Sb (t + (y + u)) = Sb (t + y + u) := by congr 1; ring
  rw [e1, e2]
  linear_combination (Sb t) * h2 + (Sb (t + y + u)) * h1

/-! ### Lebesgue integrals over the positive half-line -/

theorem lint_shift (f : ℝ → ℝ≥0∞) (c : ℝ) : ∫⁻ x in Ioi (0 : ℝ), f (x + c) = ∫⁻ y in Ioi c, f y := by
  have h := (measurePreserving_add_right (volume : Measure ℝ) c).setLIntegral_comp_preimage_emb
    (measurableEmbedding_addRight c) f (Ioi c)
  rw [preimage_add_const_Ioi, sub_self] at h
  exact h

theorem dl_congr {F G : ℝ → ℝ → ℝ≥0∞} (h : ∀ t, 0 < t → ∀ y, 0 < y → F t y = G t y) :
    ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), F t y = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), G t y :=
  setLIntegral_congr_fun measurableSet_Ioi (fun t ht =>
    setLIntegral_congr_fun measurableSet_Ioi (fun y hy => h t ht y hy))

theorem dl_add (F G : ℝ → ℝ → ℝ≥0∞) (hF : Measurable fun p : ℝ × ℝ => F p.1 p.2) :
    ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), (F t y + G t y)
      = (∫⁻ t in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), F t y) + ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), G t y := by
  have h1 : ∀ t : ℝ, ∫⁻ y in Ioi (0 : ℝ), (F t y + G t y)
      = (∫⁻ y in Ioi (0 : ℝ), F t y) + ∫⁻ y in Ioi (0 : ℝ), G t y := by
    intro t
    have ht : Measurable fun y : ℝ => F t y := hF.comp measurable_prodMk_left
    exact lintegral_add_left ht _
  have h2 : Measurable fun t => ∫⁻ y in Ioi (0 : ℝ), F t y := hF.lintegral_prod_right'
  rw [show (fun t => ∫⁻ y in Ioi (0 : ℝ), (F t y + G t y))
      = (fun t => (∫⁻ y in Ioi (0 : ℝ), F t y) + ∫⁻ y in Ioi (0 : ℝ), G t y) from funext h1]
  exact lintegral_add_left h2 _

theorem dl_add5 (F1 F2 F3 F4 F5 : ℝ → ℝ → ℝ≥0∞) (h1 : Measurable fun p : ℝ × ℝ => F1 p.1 p.2)
    (h2 : Measurable fun p : ℝ × ℝ => F2 p.1 p.2) (h3 : Measurable fun p : ℝ × ℝ => F3 p.1 p.2)
    (h4 : Measurable fun p : ℝ × ℝ => F4 p.1 p.2) :
    ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), (F1 t y + F2 t y + F3 t y + F4 t y + F5 t y)
      = (∫⁻ t in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), F1 t y) + (∫⁻ t in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), F2 t y)
        + (∫⁻ t in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), F3 t y) + (∫⁻ t in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), F4 t y)
        + ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), F5 t y := by
  rw [dl_add (fun t y => F1 t y + F2 t y + F3 t y + F4 t y) F5 (((h1.add h2).add h3).add h4),
    dl_add (fun t y => F1 t y + F2 t y + F3 t y) F4 ((h1.add h2).add h3),
    dl_add (fun t y => F1 t y + F2 t y) F3 (h1.add h2), dl_add F1 F2 h1]

theorem dl_const_mul (r : ℝ≥0∞) (hr : r ≠ ∞) (F : ℝ → ℝ → ℝ≥0∞) :
    ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), r * F t y = r * ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), F t y := by
  rw [← lintegral_const_mul' r _ hr]
  congr 1
  funext t
  exact lintegral_const_mul' r _ hr

theorem lint_split (f : ℝ → ℝ≥0∞) {c : ℝ} (hc : 0 < c) :
    ∫⁻ x in Ioi (0 : ℝ), f x = (∫⁻ x in Ioo (0 : ℝ) c, f x) + ∫⁻ x in Ioi (0 : ℝ), f (x + c) := by
  rw [lint_shift f c, setLIntegral_congr (Ioi_ae_eq_Ici (a := c) (μ := volume)), ← Ioo_union_Ici_eq_Ioi hc]
  exact lintegral_union measurableSet_Ici (Set.disjoint_left.mpr (fun x hx hx' => by
    have h1 := hx.2
    have h2 : c ≤ x := hx'
    linarith))

/-! ### The objects of the per-`u` relation -/

/-- The weight `tᵇ (t+y)ᶜ` of the depth-two Bose integral `J(b,c)`. -/
noncomputable def gw (b c : ℕ) (t y : ℝ) : ℝ := t ^ b * (t + y) ^ c

theorem gw_nonneg (b c : ℕ) {t y : ℝ} (ht : 0 ≤ t) (hy : 0 ≤ y) : 0 ≤ gw b c t y := by
  unfold gw
  positivity

theorem gw_mono (b c : ℕ) {t y u : ℝ} (ht : 0 ≤ t) (hy : 0 ≤ y) (hu : 0 ≤ u) : gw b c t y ≤ gw b c (t + u) y := by
  unfold gw
  have h1 : t ^ b ≤ (t + u) ^ b := pow_le_pow_left₀ ht (by linarith) b
  have h2 : (t + y) ^ c ≤ (t + u + y) ^ c := pow_le_pow_left₀ (by linarith) (by linarith) c
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

/-- `J = ∫∫ g(t,y) S(t) S(t+y)`. -/
noncomputable def BJ (b c : ℕ) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (gw b c t y * (Sb t * Sb (t + y)))

/-- `Φ(u) = ∫∫ g(t,y) S(t+u) S(t+u+y)`. -/
noncomputable def BPhi (b c : ℕ) (u : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (gw b c t y * (Sb (t + u) * Sb (t + u + y)))

/-- `Ψ₃(u) = ∫∫ g(t,y) S(t) S(t+u) S(t+u+y)`. -/
noncomputable def BPsi3 (b c : ℕ) (u : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (gw b c t y * (Sb t * Sb (t + u) * Sb (t + u + y)))

/-- `Ψ₄(u) = ∫∫ g(t,y) S(t) S(t+(y+u))`. -/
noncomputable def BPsi4 (b c : ℕ) (u : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (gw b c t y * (Sb t * Sb (t + (y + u))))

/-- `Ψ₅(u) = ∫∫ g(t,y) S(t) S(t+y) S(t+y+u)`. -/
noncomputable def BPsi5 (b c : ℕ) (u : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (gw b c t y * (Sb t * Sb (t + y) * Sb (t + y + u)))

/-- `A(u)`: the part of `J` with `t < u`. -/
noncomputable def BA (b c : ℕ) (u : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioo (0 : ℝ) u, ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (gw b c t y * (Sb t * Sb (t + y)))

/-- `D(u)`: the excess of the weight after the shift `t ↦ t + u`. -/
noncomputable def BD (b c : ℕ) (u : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ),
    ENNReal.ofReal ((gw b c (t + u) y - gw b c t y) * (Sb (t + u) * Sb (t + u + y)))

/-! ### The per-`u` stuffle -/

theorem perU_stuffle (b c : ℕ) {u : ℝ} (hu : 0 < u) :
    ENNReal.ofReal (Sb u) * BJ b c
      = ENNReal.ofReal (Sb u) * BPhi b c u + BPhi b c u + BPsi3 b c u + BPsi4 b c u + BPsi5 b c u := by
  have hS := measurable_Sb
  -- the pointwise splitting
  have hpt : ∀ t, 0 < t → ∀ y, 0 < y →
      ENNReal.ofReal (Sb u) * ENNReal.ofReal (gw b c t y * (Sb t * Sb (t + y)))
        = ENNReal.ofReal (Sb u) * ENNReal.ofReal (gw b c t y * (Sb (t + u) * Sb (t + u + y)))
          + ENNReal.ofReal (gw b c t y * (Sb (t + u) * Sb (t + u + y)))
          + ENNReal.ofReal (gw b c t y * (Sb t * Sb (t + u) * Sb (t + u + y)))
          + ENNReal.ofReal (gw b c t y * (Sb t * Sb (t + (y + u))))
          + ENNReal.ofReal (gw b c t y * (Sb t * Sb (t + y) * Sb (t + y + u))) := by
    intro t ht y hy
    have hu' := (Sb_pos hu).le
    have hg0 := gw_nonneg b c ht.le hy.le
    have p1 := (Sb_pos (add_pos ht hu)).le
    have p2 := (Sb_pos (add_pos (add_pos ht hu) hy)).le
    have p3 := (Sb_pos ht).le
    have p4 := (Sb_pos (add_pos ht (add_pos hy hu))).le
    have p5 := (Sb_pos (add_pos ht hy)).le
    have p6 := (Sb_pos (add_pos (add_pos ht hy) hu)).le
    have q1 : 0 ≤ Sb u * (gw b c t y * (Sb (t + u) * Sb (t + u + y))) := by positivity
    have q2 : 0 ≤ gw b c t y * (Sb (t + u) * Sb (t + u + y)) := by positivity
    have q3 : 0 ≤ gw b c t y * (Sb t * Sb (t + u) * Sb (t + u + y)) := by positivity
    have q4 : 0 ≤ gw b c t y * (Sb t * Sb (t + (y + u))) := by positivity
    have q5 : 0 ≤ gw b c t y * (Sb t * Sb (t + y) * Sb (t + y + u)) := by positivity
    have e := Sb_five hu ht hy
    rw [← ENNReal.ofReal_mul hu', ← ENNReal.ofReal_mul hu', ← ENNReal.ofReal_add q1 q2,
      ← ENNReal.ofReal_add (add_nonneg q1 q2) q3, ← ENNReal.ofReal_add (add_nonneg (add_nonneg q1 q2) q3) q4,
      ← ENNReal.ofReal_add (add_nonneg (add_nonneg (add_nonneg q1 q2) q3) q4) q5]
    congr 1
    linear_combination (gw b c t y) * e
  have hL : ENNReal.ofReal (Sb u) * BJ b c = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ),
      ENNReal.ofReal (Sb u) * ENNReal.ofReal (gw b c t y * (Sb t * Sb (t + y))) :=
    (dl_const_mul _ ENNReal.ofReal_ne_top (fun t y => ENNReal.ofReal (gw b c t y * (Sb t * Sb (t + y))))).symm
  rw [hL, dl_congr hpt]
  rw [dl_add5 (fun t y => ENNReal.ofReal (Sb u) * ENNReal.ofReal (gw b c t y * (Sb (t + u) * Sb (t + u + y))))
    (fun t y => ENNReal.ofReal (gw b c t y * (Sb (t + u) * Sb (t + u + y))))
    (fun t y => ENNReal.ofReal (gw b c t y * (Sb t * Sb (t + u) * Sb (t + u + y))))
    (fun t y => ENNReal.ofReal (gw b c t y * (Sb t * Sb (t + (y + u)))))
    (fun t y => ENNReal.ofReal (gw b c t y * (Sb t * Sb (t + y) * Sb (t + y + u))))
    (by unfold gw; fun_prop) (by unfold gw; fun_prop) (by unfold gw; fun_prop) (by unfold gw; fun_prop)]
  rw [dl_const_mul _ ENNReal.ofReal_ne_top (fun t y => ENNReal.ofReal (gw b c t y * (Sb (t + u) * Sb (t + u + y))))]
  rfl

/-! ### The split of `J` at `u` -/

theorem perU_split (b c : ℕ) {u : ℝ} (hu : 0 < u) : BJ b c = BA b c u + BPhi b c u + BD b c u := by
  have hS := measurable_Sb
  unfold BJ
  rw [lint_split (fun t => ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (gw b c t y * (Sb t * Sb (t + y)))) hu]
  have hpt : ∀ t, 0 < t → ∀ y, 0 < y →
      ENNReal.ofReal (gw b c (t + u) y * (Sb (t + u) * Sb (t + u + y)))
        = ENNReal.ofReal (gw b c t y * (Sb (t + u) * Sb (t + u + y)))
          + ENNReal.ofReal ((gw b c (t + u) y - gw b c t y) * (Sb (t + u) * Sb (t + u + y))) := by
    intro t ht y hy
    have hg0 := gw_nonneg b c ht.le hy.le
    have hd := sub_nonneg.mpr (gw_mono b c ht.le hy.le hu.le)
    have p1 := (Sb_pos (add_pos ht hu)).le
    have p2 := (Sb_pos (add_pos (add_pos ht hu) hy)).le
    have q1 : 0 ≤ gw b c t y * (Sb (t + u) * Sb (t + u + y)) := by positivity
    have q2 : 0 ≤ (gw b c (t + u) y - gw b c t y) * (Sb (t + u) * Sb (t + u + y)) := by positivity
    rw [← ENNReal.ofReal_add q1 q2]
    congr 1
    ring
  have hR : ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (gw b c (t + u) y * (Sb (t + u) * Sb (t + u + y)))
      = BPhi b c u + BD b c u := by
    rw [dl_congr hpt, dl_add (fun t y => ENNReal.ofReal (gw b c t y * (Sb (t + u) * Sb (t + u + y))))
      (fun t y => ENNReal.ofReal ((gw b c (t + u) y - gw b c t y) * (Sb (t + u) * Sb (t + u + y))))
      (by unfold gw; fun_prop)]
    rfl
  rw [hR, add_assoc]
  rfl

/-! ### Finiteness of `Φ(u)` -/

theorem lint_pow_exp_lt_top (n : ℕ) {c : ℝ} (hc : 0 < c) :
    ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (x ^ n * Real.exp (-(c * x))) < ∞ :=
  (integrableOn_pow_mul_exp_neg hc n).lintegral_lt_top

set_option maxHeartbeats 1000000 in
theorem BPhi_ne_top (b c : ℕ) {u : ℝ} (hu : 0 < u) : BPhi b c u ≠ ∞ := by
  have hpi := Real.pi_pos
  have hc : 0 < 2 * π := by positivity
  -- bound the integrand by a product
  have hbd : ∀ t, 0 < t → ∀ y, 0 < y →
      ENNReal.ofReal (gw b c t y * (Sb (t + u) * Sb (t + u + y)))
        ≤ ENNReal.ofReal (Sb u * Sb u) * (ENNReal.ofReal (t ^ b * Real.exp (-(2 * π * t)))
          * ENNReal.ofReal ((t + y) ^ c * Real.exp (-(2 * π * (t + y))))) := by
    intro t ht y hy
    have hu' := (Sb_pos hu).le
    have q1 : Sb (t + u) ≤ Sb u * Real.exp (-(2 * π * t)) := Sb_add_le hu ht.le
    have q2 : Sb (t + u + y) ≤ Sb u * Real.exp (-(2 * π * (t + y))) := by
      have h := Sb_add_le hu (add_pos ht hy).le
      rw [show t + y + u = t + u + y by ring] at h
      exact h
    have p2 := (Sb_pos (add_pos (add_pos ht hu) hy)).le
    have e1 := (Real.exp_pos (-(2 * π * t))).le
    have e2 := (Real.exp_pos (-(2 * π * (t + y)))).le
    have hA : 0 ≤ t ^ b * Real.exp (-(2 * π * t)) := by positivity
    have hK : 0 ≤ Sb u * Sb u := by positivity
    rw [← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul hK]
    refine ENNReal.ofReal_le_ofReal ?_
    have hprod : Sb (t + u) * Sb (t + u + y)
        ≤ (Sb u * Real.exp (-(2 * π * t))) * (Sb u * Real.exp (-(2 * π * (t + y)))) :=
      mul_le_mul q1 q2 p2 (by positivity)
    have hg0 : 0 ≤ gw b c t y := gw_nonneg b c ht.le hy.le
    have e : gw b c t y = t ^ b * (t + y) ^ c := rfl
    calc gw b c t y * (Sb (t + u) * Sb (t + u + y))
        ≤ gw b c t y * ((Sb u * Real.exp (-(2 * π * t))) * (Sb u * Real.exp (-(2 * π * (t + y))))) :=
          mul_le_mul_of_nonneg_left hprod hg0
      _ = Sb u * Sb u * (t ^ b * Real.exp (-(2 * π * t)) * ((t + y) ^ c * Real.exp (-(2 * π * (t + y))))) := by
          rw [e]
          ring
  -- the inner integral is bounded by the full moment
  have hin : ∀ t, 0 < t → ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal ((t + y) ^ c * Real.exp (-(2 * π * (t + y))))
      ≤ ∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal (w ^ c * Real.exp (-(2 * π * w))) := by
    intro t ht
    have h := lint_shift (fun w => ENNReal.ofReal (w ^ c * Real.exp (-(2 * π * w)))) t
    have e : ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal ((t + y) ^ c * Real.exp (-(2 * π * (t + y))))
        = ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal ((y + t) ^ c * Real.exp (-(2 * π * (y + t)))) := by
      refine setLIntegral_congr_fun measurableSet_Ioi (fun y _ => ?_)
      rw [add_comm t y]
    rw [e, h]
    exact lintegral_mono_set (Ioi_subset_Ioi ht.le)
  obtain ⟨M, hM⟩ : ∃ M, M = ∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal (w ^ c * Real.exp (-(2 * π * w))) := ⟨_, rfl⟩
  have hMt : M < ∞ := by rw [hM]; exact lint_pow_exp_lt_top c hc
  obtain ⟨K, hK⟩ : ∃ K, K = ENNReal.ofReal (Sb u * Sb u) := ⟨_, rfl⟩
  have hKt : K ≠ ∞ := by rw [hK]; exact ENNReal.ofReal_ne_top
  have step1 : BPhi b c u ≤ ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), K
      * (ENNReal.ofReal (t ^ b * Real.exp (-(2 * π * t)))
        * ENNReal.ofReal ((t + y) ^ c * Real.exp (-(2 * π * (t + y))))) := by
    unfold BPhi
    refine setLIntegral_mono' measurableSet_Ioi (fun t ht => ?_)
    refine setLIntegral_mono' measurableSet_Ioi (fun y hy => ?_)
    rw [hK]
    exact hbd t ht y hy
  have step2 : ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), K
      * (ENNReal.ofReal (t ^ b * Real.exp (-(2 * π * t)))
        * ENNReal.ofReal ((t + y) ^ c * Real.exp (-(2 * π * (t + y)))))
      = K * ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ b * Real.exp (-(2 * π * t)))
          * ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal ((t + y) ^ c * Real.exp (-(2 * π * (t + y)))) := by
    rw [dl_const_mul K hKt (fun t y => ENNReal.ofReal (t ^ b * Real.exp (-(2 * π * t)))
      * ENNReal.ofReal ((t + y) ^ c * Real.exp (-(2 * π * (t + y)))))]
    congr 1
    refine setLIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have step3 : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ b * Real.exp (-(2 * π * t)))
          * ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal ((t + y) ^ c * Real.exp (-(2 * π * (t + y))))
      ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ b * Real.exp (-(2 * π * t))) * M := by
    refine setLIntegral_mono' measurableSet_Ioi (fun t ht => ?_)
    refine mul_le_mul_right ?_ _
    rw [hM]
    exact hin t ht
  have step4 : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ b * Real.exp (-(2 * π * t))) * M
      = (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ b * Real.exp (-(2 * π * t)))) * M :=
    lintegral_mul_const' _ _ hMt.ne
  have hfin : K * ((∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ b * Real.exp (-(2 * π * t)))) * M) ≠ ∞ :=
    ENNReal.mul_ne_top hKt (ENNReal.mul_ne_top (lint_pow_exp_lt_top b hc).ne hMt.ne)
  refine ne_top_of_le_ne_top hfin ?_
  calc BPhi b c u ≤ _ := step1
    _ = _ := step2
    _ ≤ K * ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ b * Real.exp (-(2 * π * t))) * M := mul_le_mul_right step3 _
    _ = _ := by rw [step4]

/-! ### The per-`u` relation -/

/-- **The per-`u` relation**: `S(u)A(u) + S(u)D(u) = Φ(u) + Ψ₃(u) + Ψ₄(u) + Ψ₅(u)` for every `u > 0`. -/
theorem perU_rel (b c : ℕ) {u : ℝ} (hu : 0 < u) :
    ENNReal.ofReal (Sb u) * BA b c u + ENNReal.ofReal (Sb u) * BD b c u
      = BPhi b c u + BPsi3 b c u + BPsi4 b c u + BPsi5 b c u := by
  have h1 := perU_stuffle b c hu
  have h2 := perU_split b c hu
  have hfin : ENNReal.ofReal (Sb u) * BPhi b c u ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (BPhi_ne_top b c hu)
  have key : (ENNReal.ofReal (Sb u) * BA b c u + ENNReal.ofReal (Sb u) * BD b c u) + ENNReal.ofReal (Sb u) * BPhi b c u
      = (BPhi b c u + BPsi3 b c u + BPsi4 b c u + BPsi5 b c u) + ENNReal.ofReal (Sb u) * BPhi b c u := by
    calc (ENNReal.ofReal (Sb u) * BA b c u + ENNReal.ofReal (Sb u) * BD b c u) + ENNReal.ofReal (Sb u) * BPhi b c u
        = ENNReal.ofReal (Sb u) * (BA b c u + BPhi b c u + BD b c u) := by ring
      _ = ENNReal.ofReal (Sb u) * BJ b c := by rw [h2]
      _ = ENNReal.ofReal (Sb u) * BPhi b c u + BPhi b c u + BPsi3 b c u + BPsi4 b c u + BPsi5 b c u := h1
      _ = (BPhi b c u + BPsi3 b c u + BPsi4 b c u + BPsi5 b c u) + ENNReal.ofReal (Sb u) * BPhi b c u := by ring
  exact (ENNReal.add_left_inj hfin).mp key

end Tower.C6
