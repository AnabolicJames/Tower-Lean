import Mathlib
import Tower.C6.FayLimit

/-!
# The Gram rung, step 9 (part 4): the coefficients `cF k q`: bounds and radial limits

* `hv` (the Heaviside coefficients `1`, `1/2`, `0` for `m > 0`, `m = 0`, `m < 0`): `BS hv z = 1/2 + z/(1-z)`
  (`hasSum_hv`), with radial limit `1/2 + e(x)/(1 - e(x))` when `e(x) ≠ 1` (`radLim_hv`).
* For `m ≠ 0`, with `P = q^{|m|}` and `v = 1/(1-P)`: `1 ≤ v ≤ 1/(1-q)`, `v - 1 = P v` (`vq_facts`), `u(m) = v` for `m > 0`
  and `u(m) = 1 - v` for `m < 0` (`uq_of_pos`, `uq_of_neg`); hence `u(u-1) = P v²` and `|u| ≤ 1/(1-q)`.
* `cFd q m = cF 1 q m - hv m` decays (`decay_cFd`); for `k ≠ 1`, `p_k(u) = u (u-1) s_k(u)` and `cF k q` decays
  (`decay_cF`); every `cF k q` is tame (`tame_cF`).
* `LamC k q x`, the radial limit of the bilateral series of `cF k q` at `e(x)`: **`radLim_cF`** (for `k ≠ 1`, or
  `e(x) ≠ 1`).
-/

namespace Tower.C6

open Real Filter Topology

theorem Tame.add {q : ℝ} {f g : ℤ → ℝ} (hf : Tame q f) (hg : Tame q g) : Tame q (fun m => f m + g m) := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  refine ⟨C + D, fun m => ?_⟩
  show |f m + g m| ≤ (C + D) * min 1 (q ^ (-m))
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hC m) (hD m))

theorem Tame.BS_add {q : ℝ} (hq0 : 0 < q) {f g : ℤ → ℝ} (hf : Tame q f) (hg : Tame q g) {z : ℂ}
    (hz1 : q < ‖z‖) (hz2 : ‖z‖ < 1) : BS (fun m => f m + g m) z = BS f z + BS g z := by
  have h := (hf.hasSum_BS hq0 hz1 hz2).add (hg.hasSum_BS hq0 hz1 hz2)
  have e : (fun m : ℤ => ((f m + g m : ℝ) : ℂ) * z ^ m)
      = fun m : ℤ => (f m : ℂ) * z ^ m + (g m : ℂ) * z ^ m := by
    funext m
    rw [Complex.ofReal_add, add_mul]
  show ∑' m : ℤ, ((f m + g m : ℝ) : ℂ) * z ^ m = BS f z + BS g z
  rw [e]
  exact h.tsum_eq

/-- The Heaviside coefficients: `1` for `m > 0`, `1/2` at `m = 0`, `0` for `m < 0`. -/
noncomputable def hv (m : ℤ) : ℝ := if 0 < m then 1 else if m = 0 then 1 / 2 else 0

theorem hv_of_pos {m : ℤ} (hm : 0 < m) : hv m = 1 := by
  unfold hv
  rw [if_pos hm]

theorem hv_zero : hv 0 = 1 / 2 := by
  unfold hv
  rw [if_neg (lt_irrefl (0 : ℤ)), if_pos rfl]

theorem hv_of_neg {m : ℤ} (hm : m < 0) : hv m = 0 := by
  unfold hv
  rw [if_neg (not_lt.mpr hm.le), if_neg hm.ne]

theorem tame_hv {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : Tame q hv := by
  refine ⟨1, fun m => ?_⟩
  rw [one_mul]
  rcases lt_trichotomy m 0 with hm | hm | hm
  · rw [hv_of_neg hm, abs_zero]
    exact le_min zero_le_one (zpow_nonneg hq0.le _)
  · rw [hm, hv_zero, neg_zero, zpow_zero, min_self, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  · rw [hv_of_pos hm, abs_one]
    refine le_min le_rfl ?_
    rw [zpow_neg]
    exact (one_le_inv₀ (zpow_pos hq0 m)).mpr (zpow_le_one₀ hq0 hq1.le hm.le)

/-- `Σ_m hv(m) z^m = 1/2 + z/(1-z)` for `0 < |z| < 1`. -/
theorem hasSum_hv {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ < 1) :
    HasSum (fun m : ℤ => (hv m : ℂ) * z ^ m) (1 / 2 + z * (1 - z)⁻¹) := by
  have h1 : HasSum (fun n : ℕ => (hv ((n : ℤ) + 1) : ℂ) * z ^ ((n : ℤ) + 1)) (z * (1 - z)⁻¹) := by
    have hg := (hasSum_geometric_of_norm_lt_one hz).mul_left z
    have e : (fun n : ℕ => (hv ((n : ℤ) + 1) : ℂ) * z ^ ((n : ℤ) + 1)) = fun n : ℕ => z * z ^ n := by
      funext n
      have hpos : (0 : ℤ) < (n : ℤ) + 1 := by omega
      rw [hv_of_pos hpos, Complex.ofReal_one, one_mul, zpow_add_one₀ hz0, zpow_natCast, mul_comm]
    rw [e]
    exact hg
  have h2 : HasSum (fun n : ℕ => (hv (-((n : ℤ) + 1)) : ℂ) * z ^ (-((n : ℤ) + 1))) 0 := by
    have e : (fun n : ℕ => (hv (-((n : ℤ) + 1)) : ℂ) * z ^ (-((n : ℤ) + 1))) = fun _ : ℕ => (0 : ℂ) := by
      funext n
      have hneg : -((n : ℤ) + 1) < 0 := by omega
      rw [hv_of_neg hneg, Complex.ofReal_zero, zero_mul]
    rw [e]
    exact hasSum_zero
  have h : HasSum (fun m : ℤ => (hv m : ℂ) * z ^ m)
      (z * (1 - z)⁻¹ + (hv 0 : ℂ) * z ^ (0 : ℤ) + 0) :=
    HasSum.of_add_one_of_neg_add_one (f := fun m : ℤ => (hv m : ℂ) * z ^ m) h1 h2
  have hval : z * (1 - z)⁻¹ + (hv 0 : ℂ) * z ^ (0 : ℤ) + 0 = 1 / 2 + z * (1 - z)⁻¹ := by
    rw [hv_zero, zpow_zero, mul_one, add_zero]
    push_cast
    ring
  rw [hval] at h
  exact h

/-- The radial limit of the Heaviside series: `1/2 + e(x)/(1 - e(x))` for `e(x) ≠ 1`. -/
theorem radLim_hv {x : ℝ} (hx : eC x ≠ 1) : RadLim hv x (1 / 2 + eC x * (1 - eC x)⁻¹) := by
  have h1 : ContinuousAt (fun r : ℝ => (r : ℂ) * eC x) 1 :=
    (Complex.continuous_ofReal.mul continuous_const).continuousAt
  have h2 : ContinuousAt (fun r : ℝ => 1 - (r : ℂ) * eC x) 1 := continuousAt_const.sub h1
  have hne : (1 : ℂ) - ((1 : ℝ) : ℂ) * eC x ≠ 0 := by
    rw [Complex.ofReal_one, one_mul]
    exact sub_ne_zero.mpr (Ne.symm hx)
  have h3 : ContinuousAt (fun r : ℝ => (1 - (r : ℂ) * eC x)⁻¹) 1 := h2.inv₀ hne
  have hc : ContinuousAt (fun r : ℝ => (1 / 2 : ℂ) + (r : ℂ) * eC x * (1 - (r : ℂ) * eC x)⁻¹) 1 :=
    continuousAt_const.add (h1.mul h3)
  have h4 : Tendsto (fun r : ℝ => (1 / 2 : ℂ) + (r : ℂ) * eC x * (1 - (r : ℂ) * eC x)⁻¹) (𝓝[<] 1)
      (𝓝 ((1 / 2 : ℂ) + ((1 : ℝ) : ℂ) * eC x * (1 - ((1 : ℝ) : ℂ) * eC x)⁻¹)) :=
    hc.tendsto.mono_left nhdsWithin_le_nhds
  rw [Complex.ofReal_one, one_mul] at h4
  show Tendsto (fun r : ℝ => BS hv ((r : ℂ) * eC x)) (𝓝[<] 1) (𝓝 (1 / 2 + eC x * (1 - eC x)⁻¹))
  refine h4.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 from one_pos)] with r hr
  have hn : ‖(r : ℂ) * eC x‖ = r := norm_ofReal_mul_eC hr.1 x
  have hz0 : (r : ℂ) * eC x ≠ 0 := by
    rw [← norm_pos_iff, hn]
    exact hr.1
  have hz1 : ‖(r : ℂ) * eC x‖ < 1 := by
    rw [hn]
    exact hr.2
  exact (hasSum_hv hz0 hz1).tsum_eq.symm

/-- With `P = q^N` (`N ≠ 0`) and `v = 1/(1-P)`: `1 ≤ v ≤ 1/(1-q)` and `v - 1 = P v`. -/
theorem vq_facts {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {N : ℕ} (hN : N ≠ 0) :
    1 ≤ (1 - q ^ N)⁻¹ ∧ (1 - q ^ N)⁻¹ ≤ (1 - q)⁻¹ ∧ (1 - q ^ N)⁻¹ - 1 = q ^ N * (1 - q ^ N)⁻¹ := by
  have hP0 : 0 < q ^ N := pow_pos hq0 N
  have hPq : q ^ N ≤ q := pow_le_of_le_one hq0.le hq1.le hN
  have h1 : 0 < 1 - q := by linarith
  have h2 : 0 < 1 - q ^ N := by linarith
  have e : (1 - q ^ N) * (1 - q ^ N)⁻¹ = 1 := mul_inv_cancel₀ h2.ne'
  exact ⟨(one_le_inv₀ h2).mpr (by linarith), inv_anti₀ h1 (by linarith), by linear_combination e⟩

theorem uq_of_pos {q : ℝ} {m : ℤ} (hm : 0 < m) : uq q m = (1 - q ^ m.natAbs)⁻¹ := by
  unfold uq
  rw [← zpow_natCast q m.natAbs, Int.natAbs_of_nonneg hm.le]

theorem uq_of_neg {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {m : ℤ} (hm : m < 0) :
    uq q m = 1 - (1 - q ^ m.natAbs)⁻¹ := by
  have h1 : uq q (-(-m)) = 1 - uq q (-m) := uq_neg hq0 hq1 (by omega)
  rw [neg_neg] at h1
  rw [h1, uq_of_pos (by omega : 0 < -m), Int.natAbs_neg]

/-- The decaying part of the weight-one coefficients. -/
noncomputable def cFd (q : ℝ) (m : ℤ) : ℝ := cF 1 q m - hv m

theorem decay_cFd {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : Decay q (cFd q) := by
  have hU : 0 ≤ (1 - q)⁻¹ := inv_nonneg.mpr (by linarith)
  refine ⟨(1 - q)⁻¹, fun m => ?_⟩
  rcases lt_trichotomy m 0 with hm | hm | hm
  · have hN : m.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hm.ne
    obtain ⟨v1, v2, v3⟩ := vq_facts hq0 hq1 hN
    have hP : 0 ≤ q ^ m.natAbs := pow_nonneg hq0.le _
    have hc : cFd q m = -(q ^ m.natAbs * (1 - q ^ m.natAbs)⁻¹) := by
      unfold cFd
      rw [cF_of_ne hm.ne, pk_one, uq_of_neg hq0 hq1 hm, hv_of_neg hm]
      linear_combination (-1 : ℝ) * v3
    rw [hc, abs_neg, abs_of_nonneg (mul_nonneg hP (by linarith))]
    calc q ^ m.natAbs * (1 - q ^ m.natAbs)⁻¹ ≤ q ^ m.natAbs * (1 - q)⁻¹ := mul_le_mul_of_nonneg_left v2 hP
      _ = (1 - q)⁻¹ * q ^ m.natAbs := mul_comm _ _
  · have hc : cFd q m = 0 := by
      unfold cFd
      rw [hm, cF_zero, c0_one, hv_zero, sub_self]
    rw [hc, abs_zero]
    exact mul_nonneg hU (pow_nonneg hq0.le _)
  · have hN : m.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hm.ne'
    obtain ⟨v1, v2, v3⟩ := vq_facts hq0 hq1 hN
    have hP : 0 ≤ q ^ m.natAbs := pow_nonneg hq0.le _
    have hc : cFd q m = q ^ m.natAbs * (1 - q ^ m.natAbs)⁻¹ := by
      unfold cFd
      rw [cF_of_ne hm.ne', pk_one, uq_of_pos hm, hv_of_pos hm]
      exact v3
    rw [hc, abs_of_nonneg (mul_nonneg hP (by linarith))]
    calc q ^ m.natAbs * (1 - q ^ m.natAbs)⁻¹ ≤ q ^ m.natAbs * (1 - q)⁻¹ := mul_le_mul_of_nonneg_left v2 hP
      _ = (1 - q)⁻¹ * q ^ m.natAbs := mul_comm _ _

theorem abs_poly4_le (a0 a1 a2 a3 a4 : ℝ) {u U : ℝ} (hu : |u| ≤ U) :
    |a0 + a1 * u + a2 * u ^ 2 + a3 * u ^ 3 + a4 * u ^ 4|
      ≤ |a0| + |a1| * U + |a2| * U ^ 2 + |a3| * U ^ 3 + |a4| * U ^ 4 := by
  have t : ∀ (a : ℝ) (j : ℕ), |a * u ^ j| ≤ |a| * U ^ j := fun a j => by
    rw [abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg u) hu j) (abs_nonneg a)
  have t1 : |a1 * u| ≤ |a1| * U := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hu (abs_nonneg a1)
  have e1 := abs_add_le (a0 + a1 * u + a2 * u ^ 2 + a3 * u ^ 3) (a4 * u ^ 4)
  have e2 := abs_add_le (a0 + a1 * u + a2 * u ^ 2) (a3 * u ^ 3)
  have e3 := abs_add_le (a0 + a1 * u) (a2 * u ^ 2)
  have e4 := abs_add_le a0 (a1 * u)
  linarith [t a2 2, t a3 3, t a4 4, t1]

/-- If `p_k(u) = u (u-1) s(u)` with `s` of degree at most four, then `cF k q` decays. -/
theorem decay_of_factor {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {k : ℕ} (a0 a1 a2 a3 a4 : ℝ)
    (hfac : ∀ u : ℝ, pk k u = u * (u - 1) * (a0 + a1 * u + a2 * u ^ 2 + a3 * u ^ 3 + a4 * u ^ 4)) :
    Decay q (cF k q) := by
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = (1 - q)⁻¹ := ⟨_, rfl⟩
  have hU0 : 0 ≤ U := by
    rw [hU]
    exact inv_nonneg.mpr (by linarith)
  have hS0 : 0 ≤ |a0| + |a1| * U + |a2| * U ^ 2 + |a3| * U ^ 3 + |a4| * U ^ 4 :=
    add_nonneg (add_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) hU0))
      (mul_nonneg (abs_nonneg _) (pow_nonneg hU0 2))) (mul_nonneg (abs_nonneg _) (pow_nonneg hU0 3)))
      (mul_nonneg (abs_nonneg _) (pow_nonneg hU0 4))
  refine ⟨|c0 k| + U ^ 2 * (|a0| + |a1| * U + |a2| * U ^ 2 + |a3| * U ^ 3 + |a4| * U ^ 4), fun m => ?_⟩
  by_cases hm : m = 0
  · rw [hm, cF_zero, Int.natAbs_zero, pow_zero, mul_one]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg U) hS0)
  · have hN : m.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hm
    obtain ⟨v1, v2, v3⟩ := vq_facts hq0 hq1 hN
    rw [← hU] at v2
    have key : uq q m * (uq q m - 1) = q ^ m.natAbs * ((1 - q ^ m.natAbs)⁻¹) ^ 2 ∧ |uq q m| ≤ U := by
      rcases lt_or_gt_of_ne hm with h | h
      · rw [uq_of_neg hq0 hq1 h]
        refine ⟨by linear_combination ((1 - q ^ m.natAbs)⁻¹) * v3, ?_⟩
        rw [abs_le]
        constructor <;> linarith
      · rw [uq_of_pos h]
        refine ⟨by linear_combination ((1 - q ^ m.natAbs)⁻¹) * v3, ?_⟩
        rw [abs_le]
        constructor <;> linarith
    obtain ⟨k1, k2⟩ := key
    have hs := abs_poly4_le a0 a1 a2 a3 a4 k2
    have hP : 0 ≤ q ^ m.natAbs := pow_nonneg hq0.le _
    have hv0 : 0 ≤ (1 - q ^ m.natAbs)⁻¹ := by linarith
    have hv2 : ((1 - q ^ m.natAbs)⁻¹) ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ hv0 v2 2
    rw [cF_of_ne hm, hfac, abs_mul, k1, abs_of_nonneg (mul_nonneg hP (sq_nonneg _))]
    calc q ^ m.natAbs * ((1 - q ^ m.natAbs)⁻¹) ^ 2
          * |a0 + a1 * uq q m + a2 * uq q m ^ 2 + a3 * uq q m ^ 3 + a4 * uq q m ^ 4|
        ≤ q ^ m.natAbs * U ^ 2 * (|a0| + |a1| * U + |a2| * U ^ 2 + |a3| * U ^ 3 + |a4| * U ^ 4) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hv2 hP) hs (abs_nonneg _) (mul_nonneg hP (sq_nonneg U))
      _ = U ^ 2 * (|a0| + |a1| * U + |a2| * U ^ 2 + |a3| * U ^ 3 + |a4| * U ^ 4) * q ^ m.natAbs := by ring
      _ ≤ (|c0 k| + U ^ 2 * (|a0| + |a1| * U + |a2| * U ^ 2 + |a3| * U ^ 3 + |a4| * U ^ 4)) * q ^ m.natAbs :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _)) hP

theorem pk_zero (u : ℝ) : pk 0 u = 0 := rfl

theorem pk_eq_zero_of_seven_le {k : ℕ} (hk : 7 ≤ k) (u : ℝ) : pk k u = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  first
    | rfl
    | simp [pk]
    | (unfold pk; split <;> first | rfl | omega)

/-- For `k ≠ 1` the coefficients `cF k q` decay. -/
theorem decay_cF {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {k : ℕ} (hk : k ≠ 1) : Decay q (cF k q) := by
  by_cases h7 : 7 ≤ k
  · exact decay_of_factor hq0 hq1 0 0 0 0 0 (fun u => by rw [pk_eq_zero_of_seven_le h7]; ring)
  · have hcases : k = 0 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact decay_of_factor hq0 hq1 0 0 0 0 0 (fun u => by rw [pk_zero]; ring)
    · exact decay_of_factor hq0 hq1 1 0 0 0 0 (fun u => by rw [pk_two]; ring)
    · exact decay_of_factor hq0 hq1 (-1) 2 0 0 0 (fun u => by rw [pk_three]; ring)
    · exact decay_of_factor hq0 hq1 1 (-6) 6 0 0 (fun u => by rw [pk_four]; ring)
    · exact decay_of_factor hq0 hq1 (-1) 14 (-36) 24 0 (fun u => by rw [pk_five]; ring)
    · exact decay_of_factor hq0 hq1 1 (-30) 150 (-240) 120 (fun u => by rw [pk_six]; ring)

/-- Every `cF k q` is tame. -/
theorem tame_cF {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k : ℕ) : Tame q (cF k q) := by
  by_cases hk : k = 1
  · have h := (tame_hv hq0 hq1).add ((decay_cFd hq0 hq1).tame hq0 hq1)
    have e : (fun m => hv m + cFd q m) = cF k q := by
      funext m
      rw [hk]
      unfold cFd
      ring
    rw [e] at h
    exact h
  · exact (decay_cF hq0 hq1 hk).tame hq0 hq1

/-- The radial limit of the bilateral series of `cF k q` at `e(x)`: the line letter `Λ_k(x)`. -/
noncomputable def LamC (k : ℕ) (q : ℝ) (x : ℝ) : ℂ :=
  if k = 1 then 1 / 2 + eC x * (1 - eC x)⁻¹ + BS (cFd q) (eC x) else BS (cF k q) (eC x)

theorem LamC_one (q x : ℝ) : LamC 1 q x = 1 / 2 + eC x * (1 - eC x)⁻¹ + BS (cFd q) (eC x) := by
  unfold LamC
  rw [if_pos rfl]

theorem LamC_of_ne_one {k : ℕ} (hk : k ≠ 1) (q x : ℝ) : LamC k q x = BS (cF k q) (eC x) := by
  unfold LamC
  rw [if_neg hk]

theorem radLim_cF_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x : ℝ} (hx : eC x ≠ 1) :
    RadLim (cF 1 q) x (LamC 1 q x) := by
  have h1 := radLim_hv hx
  have h2 := (decay_cFd hq0 hq1).radLim hq0 hq1 x
  have h3 : Tendsto (fun r : ℝ => BS hv ((r : ℂ) * eC x) + BS (cFd q) ((r : ℂ) * eC x)) (𝓝[<] 1)
      (𝓝 (1 / 2 + eC x * (1 - eC x)⁻¹ + BS (cFd q) (eC x))) := h1.tendsto.add h2.tendsto
  show Tendsto (fun r : ℝ => BS (cF 1 q) ((r : ℂ) * eC x)) (𝓝[<] 1) (𝓝 (LamC 1 q x))
  rw [LamC_one]
  refine h3.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hq1] with r hr
  have hr0 : 0 < r := hq0.trans hr.1
  have hn : ‖(r : ℂ) * eC x‖ = r := norm_ofReal_mul_eC hr0 x
  have hz1 : q < ‖(r : ℂ) * eC x‖ := by
    rw [hn]
    exact hr.1
  have hz2 : ‖(r : ℂ) * eC x‖ < 1 := by
    rw [hn]
    exact hr.2
  have hadd := (tame_hv hq0 hq1).BS_add hq0 ((decay_cFd hq0 hq1).tame hq0 hq1) hz1 hz2
  have efun : (fun m => hv m + cFd q m) = cF 1 q := by
    funext m
    unfold cFd
    ring
  rw [efun] at hadd
  exact hadd.symm

/-- **The radial limits of the coefficient series**: `BS (cF k q) (r e(x)) → LamC k q x` as `r → 1⁻`, for `k ≠ 1` or
`e(x) ≠ 1`. -/
theorem radLim_cF {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {k : ℕ} {x : ℝ} (h : k ≠ 1 ∨ eC x ≠ 1) :
    RadLim (cF k q) x (LamC k q x) := by
  by_cases hk : k = 1
  · rcases h with h | h
    · exact absurd hk h
    · rw [hk]
      exact radLim_cF_one hq0 hq1 h
  · rw [LamC_of_ne_one hk]
    exact (decay_cF hq0 hq1 hk).radLim hq0 hq1 x

end Tower.C6
