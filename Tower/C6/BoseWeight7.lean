import Mathlib
import Tower.C6.BoseStuffle

/-!
# Wave C6-L116: the weight-7 depth-2 Bose values

The fL side of the anchor, step 8 (design v3, A5).  `G_b(u) = ∫_u^∞ (w-u)^b S(w) dw` (**`Gb_eq_shift`**), hence
`G_b(u) = Σ_j C(b,j) (-u)^{b-j} F̃_j(u)` (**`Gb_expand`**).  In the combinations `u²G_3 + u³G_2` and `u G_4 + u⁴ G_1` the
`F̃_0` terms cancel, so the raw stuffle relation, the Fubini swap and the moments of the tails give

* `M3 M4 = M7/60 + J(2,3) - 2J(3,2) + J(4,1)` (**`stuffle_23`**),
* `M2 M5 = M7/30 + J(1,4) - 4J(2,3) + 6J(3,2) - 3J(4,1)` (**`stuffle_14`**),

and with the shuffle relations (`M(n) = F̃_{n-1}(0)`):
**`Jb_two_three`** `J(2,3) = 3M3M4 - M7/20`, **`Jb_three_two`** `J(3,2) = M7/20 - 2M3M4`,
**`Jb_four_one`** `J(4,1) = (2/15)M7 - 6M3M4`, **`Jb_one_four`** `J(1,4) = M2M5 + 6M3M4 - (2/15)M7`.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

theorem Gb_eq_shift (b : ℕ) (u : ℝ) : Gb b u = ∫ w in Ioi u, (w - u) ^ b * Sb w := by
  have h := (measurePreserving_add_right (volume : Measure ℝ) u).setIntegral_preimage_emb
    (measurableEmbedding_addRight u) (fun w => (w - u) ^ b * Sb w) (Ioi u)
  rw [preimage_add_const_Ioi, sub_self] at h
  calc Gb b u = ∫ x in Ioi (0 : ℝ), (fun w => (w - u) ^ b * Sb w) ((fun x => x + u) x) := by
        unfold Gb
        refine setIntegral_congr_fun measurableSet_Ioi (fun v _ => ?_)
        simp only [add_sub_cancel_right]
    _ = ∫ w in Ioi u, (w - u) ^ b * Sb w := h

/-- **`G_b(u) = Σ_j C(b,j) (-u)^{b-j} F̃_j(u)`**. -/
theorem Gb_expand (b : ℕ) {u : ℝ} (hu : 0 < u) :
    Gb b u = ∑ j ∈ Finset.range (b + 1), (b.choose j : ℝ) * (-u) ^ (b - j) * Fbt j u := by
  rw [Gb_eq_shift]
  have e : ∀ w : ℝ, (w - u) ^ b * Sb w
      = ∑ j ∈ Finset.range (b + 1), (b.choose j : ℝ) * (-u) ^ (b - j) * (w ^ j * Sb w) := by
    intro w
    rw [sub_eq_add_neg, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  simp_rw [e]
  have hint : ∀ j ∈ Finset.range (b + 1),
      Integrable (fun w => (b.choose j : ℝ) * (-u) ^ (b - j) * (w ^ j * Sb w)) (volume.restrict (Ioi u)) :=
    fun j _ => (integrableOn_pow_mul_Sb_Ioi j hu).const_mul _
  rw [integral_finset_sum _ hint]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  unfold Fbt
  rw [integral_const_mul]

theorem comb23 {u : ℝ} (hu : 0 < u) :
    u ^ 2 * Gb 3 u + u ^ 3 * Gb 2 u = u ^ 2 * Fbt 3 u - 2 * (u ^ 3 * Fbt 2 u) + u ^ 4 * Fbt 1 u := by
  have c30 : Nat.choose 3 0 = 1 := by decide
  have c31 : Nat.choose 3 1 = 3 := by decide
  have c32 : Nat.choose 3 2 = 3 := by decide
  have c33 : Nat.choose 3 3 = 1 := by decide
  have c20 : Nat.choose 2 0 = 1 := by decide
  have c21 : Nat.choose 2 1 = 2 := by decide
  have c22 : Nat.choose 2 2 = 1 := by decide
  rw [Gb_expand 3 hu, Gb_expand 2 hu]
  norm_num [Finset.sum_range_succ, c30, c31, c32, c33, c20, c21, c22] <;> ring

theorem comb14 {u : ℝ} (hu : 0 < u) :
    u ^ 1 * Gb 4 u + u ^ 4 * Gb 1 u
      = u ^ 1 * Fbt 4 u - 4 * (u ^ 2 * Fbt 3 u) + 6 * (u ^ 3 * Fbt 2 u) - 3 * (u ^ 4 * Fbt 1 u) := by
  have c40 : Nat.choose 4 0 = 1 := by decide
  have c41 : Nat.choose 4 1 = 4 := by decide
  have c42 : Nat.choose 4 2 = 6 := by decide
  have c43 : Nat.choose 4 3 = 4 := by decide
  have c44 : Nat.choose 4 4 = 1 := by decide
  have c10 : Nat.choose 1 0 = 1 := by decide
  have c11 : Nat.choose 1 1 = 1 := by decide
  rw [Gb_expand 4 hu, Gb_expand 1 hu]
  norm_num [Finset.sum_range_succ, c40, c41, c42, c43, c44, c10, c11] <;> ring

theorem integral_comb3 {f g h : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) (hg : IntegrableOn g (Ioi 0))
    (hh : IntegrableOn h (Ioi 0)) (α β γ : ℝ) :
    ∫ u in Ioi (0 : ℝ), (α * f u + β * g u + γ * h u)
      = α * (∫ u in Ioi (0 : ℝ), f u) + β * (∫ u in Ioi (0 : ℝ), g u) + γ * ∫ u in Ioi (0 : ℝ), h u := by
  have h1 : IntegrableOn (fun u => α * f u) (Ioi 0) := hf.const_mul α
  have h2 : IntegrableOn (fun u => β * g u) (Ioi 0) := hg.const_mul β
  have h3 : IntegrableOn (fun u => γ * h u) (Ioi 0) := hh.const_mul γ
  have h12 : IntegrableOn (fun u => α * f u + β * g u) (Ioi 0) := h1.add h2
  rw [integral_add h12 h3, integral_add h1 h2, integral_const_mul, integral_const_mul, integral_const_mul]

theorem integral_comb4 {f g h k : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) (hg : IntegrableOn g (Ioi 0))
    (hh : IntegrableOn h (Ioi 0)) (hk : IntegrableOn k (Ioi 0)) (α β γ δ : ℝ) :
    ∫ u in Ioi (0 : ℝ), (α * f u + β * g u + γ * h u + δ * k u)
      = α * (∫ u in Ioi (0 : ℝ), f u) + β * (∫ u in Ioi (0 : ℝ), g u) + γ * (∫ u in Ioi (0 : ℝ), h u)
        + δ * ∫ u in Ioi (0 : ℝ), k u := by
  have h1 : IntegrableOn (fun u => α * f u) (Ioi 0) := hf.const_mul α
  have h2 : IntegrableOn (fun u => β * g u) (Ioi 0) := hg.const_mul β
  have h3 : IntegrableOn (fun u => γ * h u) (Ioi 0) := hh.const_mul γ
  have h4 : IntegrableOn (fun u => δ * k u) (Ioi 0) := hk.const_mul δ
  have h12 : IntegrableOn (fun u => α * f u + β * g u) (Ioi 0) := h1.add h2
  have h123 : IntegrableOn (fun u => α * f u + β * g u + γ * h u) (Ioi 0) := h12.add h3
  rw [integral_add h123 h4, integral_add h12 h3, integral_add h1 h2, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul]

/-- **`M3 M4 = M7/60 + J(2,3) - 2J(3,2) + J(4,1)`**. -/
theorem stuffle_23 : Fbt 2 0 * Fbt 3 0 = Fbt 6 0 / 60 + Jb 2 3 - 2 * Jb 3 2 + Jb 4 1 := by
  have hraw := stuffle_raw 2 3 (by norm_num) (by norm_num)
  have hswap := integral_pow_mul_Gb_swap 2 3 (by norm_num)
  have m1 : ∫ V in Ioi (0 : ℝ), V ^ 2 * Fbt 3 V = Fbt 6 0 / 3 := by
    rw [integral_pow_mul_Fbt 2 3 (by norm_num)]; norm_num
  have m2 : ∫ V in Ioi (0 : ℝ), V ^ 3 * Fbt 2 V = Fbt 6 0 / 4 := by
    rw [integral_pow_mul_Fbt 3 2 (by norm_num)]; norm_num
  have m3 : ∫ V in Ioi (0 : ℝ), V ^ 4 * Fbt 1 V = Fbt 6 0 / 5 := by
    rw [integral_pow_mul_Fbt 4 1 (by norm_num)]; norm_num
  have hG : (∫ u in Ioi (0 : ℝ), u ^ 2 * Gb 3 u) + (∫ u in Ioi (0 : ℝ), u ^ 3 * Gb 2 u)
      = 1 * (∫ u in Ioi (0 : ℝ), u ^ 2 * Fbt 3 u) + (-2) * (∫ u in Ioi (0 : ℝ), u ^ 3 * Fbt 2 u)
        + 1 * ∫ u in Ioi (0 : ℝ), u ^ 4 * Fbt 1 u := by
    rw [← integral_add (integrableOn_pow_mul_Gb 2 3 (by norm_num)) (integrableOn_pow_mul_Gb 3 2 (by norm_num))]
    calc ∫ u in Ioi (0 : ℝ), (u ^ 2 * Gb 3 u + u ^ 3 * Gb 2 u)
        = ∫ u in Ioi (0 : ℝ), (1 * (u ^ 2 * Fbt 3 u) + (-2) * (u ^ 3 * Fbt 2 u) + 1 * (u ^ 4 * Fbt 1 u)) := by
          refine setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
          rw [comb23 hu]
          ring
      _ = _ := integral_comb3 (integrableOn_pow_mul_Fbt 2 3 (by norm_num))
            (integrableOn_pow_mul_Fbt 3 2 (by norm_num)) (integrableOn_pow_mul_Fbt 4 1 (by norm_num)) 1 (-2) 1
  have hS : (∫ u in Ioi (0 : ℝ), u ^ 2 * Sb u * Gb 3 u) + (∫ u in Ioi (0 : ℝ), u ^ 3 * Sb u * Gb 2 u)
      = 1 * (∫ u in Ioi (0 : ℝ), u ^ 2 * Sb u * Fbt 3 u) + (-2) * (∫ u in Ioi (0 : ℝ), u ^ 3 * Sb u * Fbt 2 u)
        + 1 * ∫ u in Ioi (0 : ℝ), u ^ 4 * Sb u * Fbt 1 u := by
    rw [← integral_add (integrableOn_pow_mul_Sb_mul_Gb 2 3 (by norm_num) (by norm_num))
      (integrableOn_pow_mul_Sb_mul_Gb 3 2 (by norm_num) (by norm_num))]
    calc ∫ u in Ioi (0 : ℝ), (u ^ 2 * Sb u * Gb 3 u + u ^ 3 * Sb u * Gb 2 u)
        = ∫ u in Ioi (0 : ℝ), (1 * (u ^ 2 * Sb u * Fbt 3 u) + (-2) * (u ^ 3 * Sb u * Fbt 2 u)
            + 1 * (u ^ 4 * Sb u * Fbt 1 u)) := by
          refine setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
          have h := comb23 hu
          linear_combination Sb u * h
      _ = _ := integral_comb3 (integrableOn_Jb 2 3 (by norm_num) (by norm_num))
            (integrableOn_Jb 3 2 (by norm_num) (by norm_num)) (integrableOn_Jb 4 1 (by norm_num) (by norm_num)) 1 (-2) 1
  unfold Jb
  linarith

/-- **`M2 M5 = M7/30 + J(1,4) - 4J(2,3) + 6J(3,2) - 3J(4,1)`**. -/
theorem stuffle_14 :
    Fbt 1 0 * Fbt 4 0 = Fbt 6 0 / 30 + Jb 1 4 - 4 * Jb 2 3 + 6 * Jb 3 2 - 3 * Jb 4 1 := by
  have hraw := stuffle_raw 1 4 (by norm_num) (by norm_num)
  have hswap := integral_pow_mul_Gb_swap 1 4 (by norm_num)
  have m0 : ∫ V in Ioi (0 : ℝ), V ^ 1 * Fbt 4 V = Fbt 6 0 / 2 := by
    rw [integral_pow_mul_Fbt 1 4 (by norm_num)]; norm_num
  have m1 : ∫ V in Ioi (0 : ℝ), V ^ 2 * Fbt 3 V = Fbt 6 0 / 3 := by
    rw [integral_pow_mul_Fbt 2 3 (by norm_num)]; norm_num
  have m2 : ∫ V in Ioi (0 : ℝ), V ^ 3 * Fbt 2 V = Fbt 6 0 / 4 := by
    rw [integral_pow_mul_Fbt 3 2 (by norm_num)]; norm_num
  have m3 : ∫ V in Ioi (0 : ℝ), V ^ 4 * Fbt 1 V = Fbt 6 0 / 5 := by
    rw [integral_pow_mul_Fbt 4 1 (by norm_num)]; norm_num
  have hG : (∫ u in Ioi (0 : ℝ), u ^ 1 * Gb 4 u) + (∫ u in Ioi (0 : ℝ), u ^ 4 * Gb 1 u)
      = 1 * (∫ u in Ioi (0 : ℝ), u ^ 1 * Fbt 4 u) + (-4) * (∫ u in Ioi (0 : ℝ), u ^ 2 * Fbt 3 u)
        + 6 * (∫ u in Ioi (0 : ℝ), u ^ 3 * Fbt 2 u) + (-3) * ∫ u in Ioi (0 : ℝ), u ^ 4 * Fbt 1 u := by
    rw [← integral_add (integrableOn_pow_mul_Gb 1 4 (by norm_num)) (integrableOn_pow_mul_Gb 4 1 (by norm_num))]
    calc ∫ u in Ioi (0 : ℝ), (u ^ 1 * Gb 4 u + u ^ 4 * Gb 1 u)
        = ∫ u in Ioi (0 : ℝ), (1 * (u ^ 1 * Fbt 4 u) + (-4) * (u ^ 2 * Fbt 3 u) + 6 * (u ^ 3 * Fbt 2 u)
            + (-3) * (u ^ 4 * Fbt 1 u)) := by
          refine setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
          rw [comb14 hu]
          ring
      _ = _ := integral_comb4 (integrableOn_pow_mul_Fbt 1 4 (by norm_num))
            (integrableOn_pow_mul_Fbt 2 3 (by norm_num)) (integrableOn_pow_mul_Fbt 3 2 (by norm_num))
            (integrableOn_pow_mul_Fbt 4 1 (by norm_num)) 1 (-4) 6 (-3)
  have hS : (∫ u in Ioi (0 : ℝ), u ^ 1 * Sb u * Gb 4 u) + (∫ u in Ioi (0 : ℝ), u ^ 4 * Sb u * Gb 1 u)
      = 1 * (∫ u in Ioi (0 : ℝ), u ^ 1 * Sb u * Fbt 4 u) + (-4) * (∫ u in Ioi (0 : ℝ), u ^ 2 * Sb u * Fbt 3 u)
        + 6 * (∫ u in Ioi (0 : ℝ), u ^ 3 * Sb u * Fbt 2 u) + (-3) * ∫ u in Ioi (0 : ℝ), u ^ 4 * Sb u * Fbt 1 u := by
    rw [← integral_add (integrableOn_pow_mul_Sb_mul_Gb 1 4 (by norm_num) (by norm_num))
      (integrableOn_pow_mul_Sb_mul_Gb 4 1 (by norm_num) (by norm_num))]
    calc ∫ u in Ioi (0 : ℝ), (u ^ 1 * Sb u * Gb 4 u + u ^ 4 * Sb u * Gb 1 u)
        = ∫ u in Ioi (0 : ℝ), (1 * (u ^ 1 * Sb u * Fbt 4 u) + (-4) * (u ^ 2 * Sb u * Fbt 3 u)
            + 6 * (u ^ 3 * Sb u * Fbt 2 u) + (-3) * (u ^ 4 * Sb u * Fbt 1 u)) := by
          refine setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
          have h := comb14 hu
          linear_combination Sb u * h
      _ = _ := integral_comb4 (integrableOn_Jb 1 4 (by norm_num) (by norm_num))
            (integrableOn_Jb 2 3 (by norm_num) (by norm_num)) (integrableOn_Jb 3 2 (by norm_num) (by norm_num))
            (integrableOn_Jb 4 1 (by norm_num) (by norm_num)) 1 (-4) 6 (-3)
  unfold Jb
  linarith

/-- **`J(2,3) = 3 M3 M4 - M7/20`**. -/
theorem Jb_two_three : Jb 2 3 = 3 * (Fbt 2 0 * Fbt 3 0) - Fbt 6 0 / 20 := by
  have hA := stuffle_23
  have hB := stuffle_14
  have hs1 := Jb_shuffle 2 3 (by norm_num) (by norm_num)
  have hs2 := Jb_shuffle 1 4 (by norm_num) (by norm_num)
  linarith

/-- **`J(3,2) = M7/20 - 2 M3 M4`**. -/
theorem Jb_three_two : Jb 3 2 = Fbt 6 0 / 20 - 2 * (Fbt 2 0 * Fbt 3 0) := by
  have h := Jb_two_three
  have hs1 := Jb_shuffle 2 3 (by norm_num) (by norm_num)
  linarith

/-- **`J(4,1) = (2/15) M7 - 6 M3 M4`**. -/
theorem Jb_four_one : Jb 4 1 = 2 * Fbt 6 0 / 15 - 6 * (Fbt 2 0 * Fbt 3 0) := by
  have hA := stuffle_23
  have h1 := Jb_two_three
  have h2 := Jb_three_two
  linarith

/-- **`J(1,4) = M2 M5 + 6 M3 M4 - (2/15) M7`**. -/
theorem Jb_one_four : Jb 1 4 = Fbt 1 0 * Fbt 4 0 + 6 * (Fbt 2 0 * Fbt 3 0) - 2 * Fbt 6 0 / 15 := by
  have h := Jb_four_one
  have hs2 := Jb_shuffle 1 4 (by norm_num) (by norm_num)
  linarith

end Tower.C6
