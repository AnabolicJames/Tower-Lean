import Mathlib
import Tower.C6.C3Reduce

/-!
# The Gram rung, C3 step 3: the even letters at `0, 1/6, 1/3, 1/2` as Eisenstein `q`-series

Written by `tools/gen_c3letters.py` (the head by hand).

* `degK0` … `degK4`: the limits `Z → ∞` of `deg0` … `deg4`; `kap_solved`: `κ₂ = -1/4 - κ₁²`, `κ₃ = 2κ₁κ₂`, `κ₄ = 2κ₂² - 2κ₁κ₃`,
  `κ₅ = 6κ₂κ₃ + 2κ₁κ₄`, `κ₆ = -6κ₃² + 8κ₂κ₄ - 2κ₁κ₅`; with `κ₁ = cot(πx)/2`: `(κ₂, κ₄, κ₆) = (-1, 5, -91)` at `1/6`, `(-1/3, 1/3, -13/9)`
  at `1/3`, `(-1/4, 1/8, -1/4)` at `1/2`.
* **`qc_distribution`**: `Σ_{j<d} qc_{a,b}(j/d, Z) = d^{a+1} qc_{a,b}(0, dZ)`, hence `qc_half`, `qc_third`, `qc_sixth`.
* `qc_zero_sig`: `qc_{a,0}(0, Z) = Σ σ_a(n) e^{-2πnZ}`.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

/-! ### `κ₁` at `1/6`, `1/3`, `1/2` -/

theorem kap1_sixth_sq : kap 1 (1 / 6) ^ 2 = 3 / 4 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have e : Real.sqrt 3 / 2 / (1 / 2) / 2 = Real.sqrt 3 / 2 := by ring
  rw [kap_one, show π * (1 / 6) = π / 6 by ring, Real.cot_eq_cos_div_sin, Real.cos_pi_div_six, Real.sin_pi_div_six,
    e, div_pow, h3]
  norm_num

theorem kap1_third_sq : kap 1 (1 / 3) ^ 2 = 1 / 12 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  have e : (1 : ℝ) / 2 / (Real.sqrt 3 / 2) / 2 = 1 / (2 * Real.sqrt 3) := by
    first | (field_simp; done) | (field_simp; ring)
  rw [kap_one, show π * (1 / 3) = π / 3 by ring, Real.cot_eq_cos_div_sin, Real.cos_pi_div_three, Real.sin_pi_div_three,
    e, div_pow, mul_pow, h3]
  norm_num

theorem kap1_half_sq : kap 1 (1 / 2) ^ 2 = 0 := by
  rw [kap_one, show π * (1 / 2) = π / 2 by ring, Real.cot_eq_cos_div_sin, Real.cos_pi_div_two]
  simp

/-! ### The distribution relation of `qc` -/

/-- **The distribution relation**: `Σ_{j<d} qc_{a,b}(j/d, Z) = d^{a+1} qc_{a,b}(0, d Z)`. -/
theorem qc_distribution (a b : ℕ) {d : ℕ} (hd : 0 < d) {Z : ℝ} (hZ : 0 < Z) :
    ∑ j ∈ Finset.range d, qc a b ((j : ℝ) / d) Z = (d : ℝ) ^ (a + 1) * qc a b 0 (d * Z) := by
  have hsw : ∑ j ∈ Finset.range d, qc a b ((j : ℝ) / d) Z
      = ∑' p : ℕ × ℕ, ((p.1 : ℝ) + 1) ^ a * ((p.2 : ℝ) + 1) ^ b * ew Z p
          * ∑ j ∈ Finset.range d, Real.cos (2 * π * ((p.1 : ℝ) + 1) * ((j : ℝ) / d)) := by
    unfold qc
    rw [← Summable.tsum_finsetSum (s := Finset.range d)
      (fun (j : ℕ) _ => summable_qc_term a b hZ ((j : ℝ) / d))]
    refine tsum_congr (fun p => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  rw [hsw]
  simp only [sum_cos_div hd]
  have hinj : Function.Injective (fun c : ℕ × ℕ => (d * c.1 + (d - 1), c.2)) := by
    intro x y h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hd (Nat.add_right_cancel h1)) h2
  have hsupp : Function.support
      (fun p : ℕ × ℕ => ((p.1 : ℝ) + 1) ^ a * ((p.2 : ℝ) + 1) ^ b * ew Z p * (if d ∣ p.1 + 1 then (d : ℝ) else 0))
      ⊆ Set.range (fun c : ℕ × ℕ => (d * c.1 + (d - 1), c.2)) := by
    intro p hp
    rw [Function.mem_support] at hp
    by_cases h : d ∣ p.1 + 1
    · obtain ⟨c, hc⟩ := h
      have hc1 : 1 ≤ c := by
        rcases Nat.eq_zero_or_pos c with h0 | h0
        · rw [h0, mul_zero] at hc
          omega
        · exact h0
      refine ⟨(c - 1, p.2), Prod.ext ?_ rfl⟩
      show d * (c - 1) + (d - 1) = p.1
      have h4 : d * (c - 1) + d = d * c := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hc1]
      omega
    · exfalso
      exact hp (by simp [h])
  rw [← hinj.tsum_eq hsupp]
  unfold qc
  rw [← tsum_mul_left]
  refine tsum_congr (fun c => ?_)
  have hdiv : d ∣ d * c.1 + (d - 1) + 1 := ⟨c.1 + 1, by
    have := Nat.sub_add_cancel (show 1 ≤ d by omega)
    rw [Nat.mul_add, mul_one]
    omega⟩
  have h1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_one]
  have hcast : ((d * c.1 + (d - 1) : ℕ) : ℝ) + 1 = (d : ℝ) * ((c.1 : ℝ) + 1) := by
    push_cast [h1]
    ring
  unfold ew
  dsimp only
  rw [if_pos hdiv, hcast, mul_zero, Real.cos_zero, mul_pow,
    show 2 * π * ((d : ℝ) * ((c.1 : ℝ) + 1)) * ((c.2 : ℝ) + 1) * Z
      = 2 * π * ((c.1 : ℝ) + 1) * ((c.2 : ℝ) + 1) * ((d : ℝ) * Z) by ring]
  ring

theorem qc_half (a b : ℕ) {Z : ℝ} (hZ : 0 < Z) :
    qc a b (1 / 2) Z = 2 ^ (a + 1) * qc a b 0 (2 * Z) - qc a b 0 Z := by
  have h := qc_distribution a b (d := 2) (by norm_num) hZ
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_div,
    zero_add] at h
  linarith

theorem qc_third (a b : ℕ) {Z : ℝ} (hZ : 0 < Z) :
    qc a b (1 / 3) Z = (3 ^ (a + 1) * qc a b 0 (3 * Z) - qc a b 0 Z) / 2 := by
  have h := qc_distribution a b (d := 3) (by norm_num) hZ
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_div,
    zero_add] at h
  have hp := qc_one_sub a b (1 / 3) Z
  rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num] at hp
  linarith

theorem qc_sixth (a b : ℕ) {Z : ℝ} (hZ : 0 < Z) :
    qc a b (1 / 6) Z = (6 ^ (a + 1) * qc a b 0 (6 * Z) - 3 ^ (a + 1) * qc a b 0 (3 * Z)
      - 2 ^ (a + 1) * qc a b 0 (2 * Z) + qc a b 0 Z) / 2 := by
  have h := qc_distribution a b (d := 6) (by norm_num) hZ
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_div,
    zero_add] at h
  rw [show (2 : ℝ) / 6 = 1 / 3 by norm_num, show (3 : ℝ) / 6 = 1 / 2 by norm_num,
    show (4 : ℝ) / 6 = 1 - 1 / 3 by norm_num, show (5 : ℝ) / 6 = 1 - 1 / 6 by norm_num,
    qc_one_sub, qc_one_sub] at h
  have h2 := qc_half a b hZ
  have h3 := qc_third a b hZ
  linarith

/-- `qc_{a,0}(0, Z) = Σ_n σ_a(n) e^{-2πnZ}`. -/
theorem qc_zero_sig (a : ℕ) {Z : ℝ} (hZ : 0 < Z) : qc a 0 0 Z = RV6.qa (RV6.sig a) Z := by
  have hsw : qc a 0 0 Z = lc (a + 1) 0 Z := by
    unfold qc lc
    rw [← (Equiv.prodComm ℕ ℕ).tsum_eq]
    refine tsum_congr (fun p => ?_)
    have he : ew Z ((Equiv.prodComm ℕ ℕ) p) = ew Z p := by
      unfold ew
      simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
      congr 1
      ring
    rw [he]
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, mul_zero, Real.cos_zero, pow_zero,
      Nat.add_sub_cancel]
    ring
  rw [hsw, ← tsum_sig_eq_lc a hZ, RV6.qa_eq_shift (RV6.sig_zero a) (RV6.summable_qa (RV6.sig_abs_le a) hZ)]

/-! ### The limits of the degenerate Fay identities, and the values of `κ` -/

/-- **degK0**: the limit `Z → ∞` of `deg0`. -/
theorem degK0 {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    (1 : ℝ) * (kap 1 a * kap 1 a) + (1 : ℝ) * kap 2 a + ((1 : ℝ) / 4) = 0 := by
  have tH1 : Tendsto (fun Z => Ht 1 a Z) atTop (𝓝 (kap 1 a)) := tendsto_Ht 0 a
  have tH2 : Tendsto (fun Z => Ht 2 a Z) atTop (𝓝 (kap 2 a)) := tendsto_Ht 1 a
  have tqc0 : Tendsto (fun Z => qc 0 1 a Z) atTop (𝓝 0) := tendsto_qc 0 1 a
  have tqc00 : Tendsto (fun Z => qc 0 1 0 Z) atTop (𝓝 0) := tendsto_qc 0 1 0
  have hT := ((((((tH1.mul tH1).const_mul (1 : ℝ)).add (tH2.const_mul (1 : ℝ))).add (tqc00.const_mul (-2 : ℝ))).add (tqc0.const_mul (-4 : ℝ))).add (tendsto_const_nhds : Tendsto (fun _ : ℝ => ((1 : ℝ) / 4)) atTop (𝓝 ((1 : ℝ) / 4))))
  have hev : (fun Z => (1 : ℝ) * (Ht 1 a Z * Ht 1 a Z) + (1 : ℝ) * Ht 2 a Z + (-2 : ℝ) * qc 0 1 0 Z + (-4 : ℝ) * qc 0 1 a Z + ((1 : ℝ) / 4)) =ᶠ[atTop] (fun _ => (0 : ℝ)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Z hZ
    linear_combination deg0 ha0 ha1 hZ
  have hlim := tendsto_nhds_unique (hT.congr' hev) tendsto_const_nhds
  linear_combination hlim

/-- **degK1**: the limit `Z → ∞` of `deg1`. -/
theorem degK1 {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    (2 : ℝ) * (kap 1 a * kap 2 a) + (-1 : ℝ) * kap 3 a = 0 := by
  have tH1 : Tendsto (fun Z => Ht 1 a Z) atTop (𝓝 (kap 1 a)) := tendsto_Ht 0 a
  have tH2 : Tendsto (fun Z => Ht 2 a Z) atTop (𝓝 (kap 2 a)) := tendsto_Ht 1 a
  have tH3 : Tendsto (fun Z => Ht 3 a Z) atTop (𝓝 (kap 3 a)) := tendsto_Ht 2 a
  have tqs1 : Tendsto (fun Z => qs 1 1 a Z) atTop (𝓝 0) := tendsto_qs 1 1 a
  have hT := ((((tH1.mul tH2).const_mul (2 : ℝ)).add (tH3.const_mul (-1 : ℝ))).add (tqs1.const_mul (4 : ℝ)))
  have hev : (fun Z => (2 : ℝ) * (Ht 1 a Z * Ht 2 a Z) + (-1 : ℝ) * Ht 3 a Z + (4 : ℝ) * qs 1 1 a Z) =ᶠ[atTop] (fun _ => (0 : ℝ)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Z hZ
    linear_combination deg1 ha0 ha1 hZ
  have hlim := tendsto_nhds_unique (hT.congr' hev) tendsto_const_nhds
  linear_combination hlim

/-- **degK2**: the limit `Z → ∞` of `deg2`. -/
theorem degK2 {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    (2 : ℝ) * (kap 2 a * kap 2 a) + (-2 : ℝ) * (kap 1 a * kap 3 a) + (-1 : ℝ) * kap 4 a = 0 := by
  have tH1 : Tendsto (fun Z => Ht 1 a Z) atTop (𝓝 (kap 1 a)) := tendsto_Ht 0 a
  have tH2 : Tendsto (fun Z => Ht 2 a Z) atTop (𝓝 (kap 2 a)) := tendsto_Ht 1 a
  have tH3 : Tendsto (fun Z => Ht 3 a Z) atTop (𝓝 (kap 3 a)) := tendsto_Ht 2 a
  have tH4 : Tendsto (fun Z => Ht 4 a Z) atTop (𝓝 (kap 4 a)) := tendsto_Ht 3 a
  have tqc2 : Tendsto (fun Z => qc 2 1 a Z) atTop (𝓝 0) := tendsto_qc 2 1 a
  have hT := (((((tH2.mul tH2).const_mul (2 : ℝ)).add ((tH1.mul tH3).const_mul (-2 : ℝ))).add (tH4.const_mul (-1 : ℝ))).add (tqc2.const_mul (4 : ℝ)))
  have hev : (fun Z => (2 : ℝ) * (Ht 2 a Z * Ht 2 a Z) + (-2 : ℝ) * (Ht 1 a Z * Ht 3 a Z) + (-1 : ℝ) * Ht 4 a Z + (4 : ℝ) * qc 2 1 a Z) =ᶠ[atTop] (fun _ => (0 : ℝ)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Z hZ
    linear_combination deg2 ha0 ha1 hZ
  have hlim := tendsto_nhds_unique (hT.congr' hev) tendsto_const_nhds
  linear_combination hlim

/-- **degK3**: the limit `Z → ∞` of `deg3`. -/
theorem degK3 {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    (-6 : ℝ) * (kap 2 a * kap 3 a) + (-2 : ℝ) * (kap 1 a * kap 4 a) + (1 : ℝ) * kap 5 a = 0 := by
  have tH1 : Tendsto (fun Z => Ht 1 a Z) atTop (𝓝 (kap 1 a)) := tendsto_Ht 0 a
  have tH2 : Tendsto (fun Z => Ht 2 a Z) atTop (𝓝 (kap 2 a)) := tendsto_Ht 1 a
  have tH3 : Tendsto (fun Z => Ht 3 a Z) atTop (𝓝 (kap 3 a)) := tendsto_Ht 2 a
  have tH4 : Tendsto (fun Z => Ht 4 a Z) atTop (𝓝 (kap 4 a)) := tendsto_Ht 3 a
  have tH5 : Tendsto (fun Z => Ht 5 a Z) atTop (𝓝 (kap 5 a)) := tendsto_Ht 4 a
  have tqs3 : Tendsto (fun Z => qs 3 1 a Z) atTop (𝓝 0) := tendsto_qs 3 1 a
  have hT := (((((tH2.mul tH3).const_mul (-6 : ℝ)).add ((tH1.mul tH4).const_mul (-2 : ℝ))).add (tH5.const_mul (1 : ℝ))).add (tqs3.const_mul (-4 : ℝ)))
  have hev : (fun Z => (-6 : ℝ) * (Ht 2 a Z * Ht 3 a Z) + (-2 : ℝ) * (Ht 1 a Z * Ht 4 a Z) + (1 : ℝ) * Ht 5 a Z + (-4 : ℝ) * qs 3 1 a Z) =ᶠ[atTop] (fun _ => (0 : ℝ)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Z hZ
    linear_combination deg3 ha0 ha1 hZ
  have hlim := tendsto_nhds_unique (hT.congr' hev) tendsto_const_nhds
  linear_combination hlim

/-- **degK4**: the limit `Z → ∞` of `deg4`. -/
theorem degK4 {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    (6 : ℝ) * (kap 3 a * kap 3 a) + (-8 : ℝ) * (kap 2 a * kap 4 a) + (2 : ℝ) * (kap 1 a * kap 5 a) + (1 : ℝ) * kap 6 a = 0 := by
  have tH1 : Tendsto (fun Z => Ht 1 a Z) atTop (𝓝 (kap 1 a)) := tendsto_Ht 0 a
  have tH2 : Tendsto (fun Z => Ht 2 a Z) atTop (𝓝 (kap 2 a)) := tendsto_Ht 1 a
  have tH3 : Tendsto (fun Z => Ht 3 a Z) atTop (𝓝 (kap 3 a)) := tendsto_Ht 2 a
  have tH4 : Tendsto (fun Z => Ht 4 a Z) atTop (𝓝 (kap 4 a)) := tendsto_Ht 3 a
  have tH5 : Tendsto (fun Z => Ht 5 a Z) atTop (𝓝 (kap 5 a)) := tendsto_Ht 4 a
  have tH6 : Tendsto (fun Z => Ht 6 a Z) atTop (𝓝 (kap 6 a)) := tendsto_Ht 5 a
  have tqc4 : Tendsto (fun Z => qc 4 1 a Z) atTop (𝓝 0) := tendsto_qc 4 1 a
  have hT := ((((((tH3.mul tH3).const_mul (6 : ℝ)).add ((tH2.mul tH4).const_mul (-8 : ℝ))).add ((tH1.mul tH5).const_mul (2 : ℝ))).add (tH6.const_mul (1 : ℝ))).add (tqc4.const_mul (-4 : ℝ)))
  have hev : (fun Z => (6 : ℝ) * (Ht 3 a Z * Ht 3 a Z) + (-8 : ℝ) * (Ht 2 a Z * Ht 4 a Z) + (2 : ℝ) * (Ht 1 a Z * Ht 5 a Z) + (1 : ℝ) * Ht 6 a Z + (-4 : ℝ) * qc 4 1 a Z) =ᶠ[atTop] (fun _ => (0 : ℝ)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Z hZ
    linear_combination deg4 ha0 ha1 hZ
  have hlim := tendsto_nhds_unique (hT.congr' hev) tendsto_const_nhds
  linear_combination hlim

/-- The `κ`'s in terms of `κ₁`. -/
theorem kap_solved {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    kap 2 a = -1 / 4 - kap 1 a * kap 1 a ∧ kap 3 a = 2 * kap 1 a * kap 2 a
      ∧ kap 4 a = 2 * kap 2 a * kap 2 a - 2 * kap 1 a * kap 3 a
      ∧ kap 5 a = 6 * kap 2 a * kap 3 a + 2 * kap 1 a * kap 4 a
      ∧ kap 6 a = -6 * kap 3 a * kap 3 a + 8 * kap 2 a * kap 4 a - 2 * kap 1 a * kap 5 a := by
  have e0 := degK0 ha0 ha1
  have e1 := degK1 ha0 ha1
  have e2 := degK2 ha0 ha1
  have e3 := degK3 ha0 ha1
  have e4 := degK4 ha0 ha1
  refine ⟨by linear_combination e0, by linear_combination -e1, by linear_combination -e2, by linear_combination e3,
    by linear_combination e4⟩

theorem kap2_sixth : kap 2 (1 / 6) = (-1 : ℝ) := by
  obtain ⟨h2, h3, h4, h5, h6⟩ := kap_solved (a := (1 / 6)) (by norm_num) (by norm_num)
  have hs := kap1_sixth_sq
  rw [h2]
  linear_combination ((-1 : ℝ)) * hs

theorem kap4_sixth : kap 4 (1 / 6) = (5 : ℝ) := by
  obtain ⟨h2, h3, h4, h5, h6⟩ := kap_solved (a := (1 / 6)) (by norm_num) (by norm_num)
  have hs := kap1_sixth_sq
  rw [h4, h3, h2]
  linear_combination ((6 : ℝ) * kap 1 (1 / 6) ^ 2 + ((13 : ℝ) / 2)) * hs

theorem kap6_sixth : kap 6 (1 / 6) = (-91 : ℝ) := by
  obtain ⟨h2, h3, h4, h5, h6⟩ := kap_solved (a := (1 / 6)) (by norm_num) (by norm_num)
  have hs := kap1_sixth_sq
  rw [h6, h5, h4, h3, h2]
  linear_combination ((-120 : ℝ) * kap 1 (1 / 6) ^ 4 + (-150 : ℝ) * kap 1 (1 / 6) ^ 2 + (-121 : ℝ)) * hs

theorem kap2_third : kap 2 (1 / 3) = ((-1 : ℝ) / 3) := by
  obtain ⟨h2, h3, h4, h5, h6⟩ := kap_solved (a := (1 / 3)) (by norm_num) (by norm_num)
  have hs := kap1_third_sq
  rw [h2]
  linear_combination ((-1 : ℝ)) * hs

theorem kap4_third : kap 4 (1 / 3) = ((1 : ℝ) / 3) := by
  obtain ⟨h2, h3, h4, h5, h6⟩ := kap_solved (a := (1 / 3)) (by norm_num) (by norm_num)
  have hs := kap1_third_sq
  rw [h4, h3, h2]
  linear_combination ((6 : ℝ) * kap 1 (1 / 3) ^ 2 + ((5 : ℝ) / 2)) * hs

theorem kap6_third : kap 6 (1 / 3) = ((-13 : ℝ) / 9) := by
  obtain ⟨h2, h3, h4, h5, h6⟩ := kap_solved (a := (1 / 3)) (by norm_num) (by norm_num)
  have hs := kap1_third_sq
  rw [h6, h5, h4, h3, h2]
  linear_combination ((-120 : ℝ) * kap 1 (1 / 3) ^ 4 + (-70 : ℝ) * kap 1 (1 / 3) ^ 2 + ((-43 : ℝ) / 3)) * hs

theorem kap2_half : kap 2 (1 / 2) = ((-1 : ℝ) / 4) := by
  obtain ⟨h2, h3, h4, h5, h6⟩ := kap_solved (a := (1 / 2)) (by norm_num) (by norm_num)
  have hs := kap1_half_sq
  rw [h2]
  linear_combination ((-1 : ℝ)) * hs

theorem kap4_half : kap 4 (1 / 2) = ((1 : ℝ) / 8) := by
  obtain ⟨h2, h3, h4, h5, h6⟩ := kap_solved (a := (1 / 2)) (by norm_num) (by norm_num)
  have hs := kap1_half_sq
  rw [h4, h3, h2]
  linear_combination ((6 : ℝ) * kap 1 (1 / 2) ^ 2 + (2 : ℝ)) * hs

theorem kap6_half : kap 6 (1 / 2) = ((-1 : ℝ) / 4) := by
  obtain ⟨h2, h3, h4, h5, h6⟩ := kap_solved (a := (1 / 2)) (by norm_num) (by norm_num)
  have hs := kap1_half_sq
  rw [h6, h5, h4, h3, h2]
  linear_combination ((-120 : ℝ) * kap 1 (1 / 2) ^ 4 + (-60 : ℝ) * kap 1 (1 / 2) ^ 2 + ((-17 : ℝ) / 2)) * hs

end Tower.C6
