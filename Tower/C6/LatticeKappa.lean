import Mathlib
import Tower.C6.FourierMellin

/-!
# The Gram rung, step 14 (part 3): lattice sums and `κ`

`latS n x = Σ_{J ≥ 0} [(J+x)^{-n} + (-1)^n (J+1-x)^{-n}]` (the lattice sum `Σ_{J ∈ ℤ} (J+x)^{-n}`) on `(0, 1)`:
`latS 1 = π cot(πx)` (`latS_one`, from `hasSum_cot_real`), `d/dx latS n = -n latS (n+1)` (`hasDerivAt_latS`, termwise on an interval
`[c, 1-c]`), hence by induction **`latS_eq`**: `latS (j+1) x = cl (j+1) κ_{j+1}(x)` with `cl 1 = 2π`,
`cl (n+2) = -(2π sK(n+1)/(n+1)) cl (n+1)` (both sides agree on `(0, 1)`, so their derivatives agree; `hasDerivAt_kap`).
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

/-- The lattice sum `Σ_{J ∈ ℤ} (J + x)^{-n}`, written over `J ≥ 0`. -/
noncomputable def latS (n : ℕ) (x : ℝ) : ℝ :=
  ∑' J : ℕ, (((J : ℝ) + x) ^ (-(n : ℤ)) + (-1) ^ n * ((J : ℝ) + 1 - x) ^ (-(n : ℤ)))

/-- The constants of `latS = cl · κ`. -/
noncomputable def cl : ℕ → ℝ
  | 0 => 0
  | 1 => 2 * π
  | (n + 2) => -(2 * π * sK (n + 1) / ((n + 1 : ℕ) : ℝ)) * cl (n + 1)

theorem latS_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : latS 1 x = π * Real.cot (π * x) := by
  have h := hasSum_cot_real hx0 hx1
  have e : (fun J : ℕ => ((J : ℝ) + x) ^ (-((1 : ℕ) : ℤ)) + (-1) ^ 1 * ((J : ℝ) + 1 - x) ^ (-((1 : ℕ) : ℤ)))
      = fun J : ℕ => 1 / ((J : ℝ) + x) - 1 / ((J : ℝ) + 1 - x) := by
    funext J
    simp only [Nat.cast_one, zpow_neg, zpow_one, pow_one, one_div]
    ring
  unfold latS
  rw [e]
  exact h.tsum_eq

theorem hasDerivAt_add_zpow (m : ℤ) (J : ℝ) {y : ℝ} (hy : 0 < J + y) :
    HasDerivAt (fun y => (J + y) ^ m) ((m : ℝ) * (J + y) ^ (m - 1)) y := by
  have h := (hasDerivAt_zpow m (J + y) (Or.inl hy.ne')).comp y ((hasDerivAt_id' y).const_add J)
  have e : ((fun x : ℝ => x ^ m) ∘ fun y => J + y) = fun y => (J + y) ^ m := rfl
  rw [e, mul_one] at h
  exact h

theorem hasDerivAt_sub_zpow (m : ℤ) (J : ℝ) {y : ℝ} (hy : 0 < J - y) :
    HasDerivAt (fun y => (J - y) ^ m) (-((m : ℝ) * (J - y) ^ (m - 1))) y := by
  have h := (hasDerivAt_zpow m (J - y) (Or.inl hy.ne')).comp y ((hasDerivAt_id' y).const_sub J)
  have e : ((fun x : ℝ => x ^ m) ∘ fun y => J - y) = fun y => (J - y) ^ m := rfl
  rw [e] at h
  refine h.congr_deriv ?_
  ring

theorem zpow_neg_le_of_le {a b : ℝ} (hb : 0 < b) (hab : b ≤ a) (m : ℕ) : a ^ (-(m : ℤ)) ≤ b ^ (-(m : ℤ)) := by
  rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  exact inv_anti₀ (pow_pos hb m) (pow_le_pow_left₀ hb.le hab m)

theorem zpow_neg_pos {a : ℝ} (ha : 0 < a) (m : ℕ) : 0 < a ^ (-(m : ℤ)) := zpow_pos ha _

/-- `(c (J+1))^{-m}` is summable in `J` for `m ≥ 2`. -/
theorem summable_scaled_zpow {c : ℝ} (hc : 0 < c) {m : ℕ} (hm : 2 ≤ m) :
    Summable (fun J : ℕ => (c * ((J : ℝ) + 1)) ^ (-(m : ℤ))) := by
  refine ((summable_one_div_succ_pow hm).mul_left (c ^ (-(m : ℤ)))).congr (fun J => ?_)
  rw [mul_zpow, zpow_neg ((J : ℝ) + 1), zpow_natCast, one_div]

theorem scaled_le {c y : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hcy : c ≤ y) (J : ℕ) : c * ((J : ℝ) + 1) ≤ (J : ℝ) + y := by
  have hJ : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  nlinarith

theorem summable_latS_term (n : ℕ) (hn : 1 ≤ n) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Summable (fun J : ℕ => ((J : ℝ) + x) ^ (-(n : ℤ)) + (-1) ^ n * ((J : ℝ) + 1 - x) ^ (-(n : ℤ))) := by
  rcases Nat.lt_or_ge n 2 with h | h
  · have h1 : n = 1 := by omega
    subst h1
    have hs := (hasSum_cot_real hx0 hx1).summable
    refine hs.congr (fun J => ?_)
    simp only [Nat.cast_one, zpow_neg, zpow_one, pow_one, one_div]
    ring
  · obtain ⟨c, hc0, hc1, hcx, hcx'⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ c ≤ x ∧ c ≤ 1 - x :=
      ⟨min x (1 - x), lt_min hx0 (by linarith), (min_le_left _ _).trans hx1.le, min_le_left _ _, min_le_right _ _⟩
    refine Summable.of_norm_bounded ((summable_scaled_zpow hc0 h).mul_left 2) (fun J => ?_)
    have hb : 0 < c * ((J : ℝ) + 1) := by positivity
    have ha1 := zpow_neg_le_of_le hb (scaled_le hc0 hc1 hcx J) n
    have hcx2 : c ≤ 1 - x := hcx'
    have ha2 := zpow_neg_le_of_le hb (scaled_le hc0 hc1 hcx2 J) n
    have hp1 := zpow_neg_pos (by positivity : (0 : ℝ) < (J : ℝ) + x) n
    have hp2 := zpow_neg_pos (by linarith : (0 : ℝ) < (J : ℝ) + 1 - x) n
    have hpow : |((-1 : ℝ) ^ n)| = 1 := by rw [abs_pow, abs_neg, abs_one, one_pow]
    rw [Real.norm_eq_abs]
    calc |((J : ℝ) + x) ^ (-(n : ℤ)) + (-1) ^ n * ((J : ℝ) + 1 - x) ^ (-(n : ℤ))|
        ≤ |((J : ℝ) + x) ^ (-(n : ℤ))| + |(-1) ^ n * ((J : ℝ) + 1 - x) ^ (-(n : ℤ))| := abs_add_le _ _
      _ = ((J : ℝ) + x) ^ (-(n : ℤ)) + ((J : ℝ) + 1 - x) ^ (-(n : ℤ)) := by
          rw [abs_mul, hpow, one_mul, abs_of_pos hp1, abs_of_pos hp2]
      _ ≤ 2 * (c * ((J : ℝ) + 1)) ^ (-(n : ℤ)) := by
          have e : (J : ℝ) + 1 - x = (J : ℝ) + (1 - x) := by ring
          rw [e]
          linarith

/-- `d/dx latS n = -n latS (n+1)` on `(0, 1)`, `n ≥ 1`. -/
theorem hasDerivAt_latS (n : ℕ) (hn : 1 ≤ n) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (latS n) (-(n : ℝ) * latS (n + 1) x) x := by
  have hm : 0 < min x (1 - x) := lt_min hx0 (by linarith)
  obtain ⟨c, hc0, hc1, hcx, hcx'⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ c < x ∧ x < 1 - c :=
    ⟨min x (1 - x) / 2, by linarith, by linarith [min_le_left x (1 - x)], by linarith [min_le_left x (1 - x)],
      by linarith [min_le_right x (1 - x)]⟩
  have hderiv : ∀ (J : ℕ) (y : ℝ), y ∈ Ioo c (1 - c) →
      HasDerivAt (fun y => ((J : ℝ) + y) ^ (-(n : ℤ)) + (-1) ^ n * ((J : ℝ) + 1 - y) ^ (-(n : ℤ)))
        (-(n : ℝ) * (((J : ℝ) + y) ^ (-((n + 1 : ℕ) : ℤ))
          + (-1) ^ (n + 1) * ((J : ℝ) + 1 - y) ^ (-((n + 1 : ℕ) : ℤ)))) y := by
    intro J y hy
    have hJ : (0 : ℝ) ≤ J := Nat.cast_nonneg J
    have h1 := hasDerivAt_add_zpow (-(n : ℤ)) (J : ℝ) (y := y) (by linarith [hy.1])
    have h2 := hasDerivAt_sub_zpow (-(n : ℤ)) ((J : ℝ) + 1) (y := y) (by linarith [hy.2])
    have h := h1.fun_add (h2.const_mul ((-1) ^ n))
    refine h.congr_deriv ?_
    have hexp : -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hexp]
    push_cast
    ring
  have hbound : ∀ (J : ℕ) (y : ℝ), y ∈ Ioo c (1 - c) →
      ‖-(n : ℝ) * (((J : ℝ) + y) ^ (-((n + 1 : ℕ) : ℤ))
          + (-1) ^ (n + 1) * ((J : ℝ) + 1 - y) ^ (-((n + 1 : ℕ) : ℤ)))‖
        ≤ 2 * (n : ℝ) * (c * ((J : ℝ) + 1)) ^ (-((n + 1 : ℕ) : ℤ)) := by
    intro J y hy
    have hb : 0 < c * ((J : ℝ) + 1) := by positivity
    have ha1 := zpow_neg_le_of_le hb (scaled_le hc0 hc1 hy.1.le J) (n + 1)
    have ha2 := zpow_neg_le_of_le hb (scaled_le hc0 hc1 (by linarith [hy.2] : c ≤ 1 - y) J) (n + 1)
    have hJ : (0 : ℝ) ≤ J := Nat.cast_nonneg J
    have hp1 := zpow_neg_pos (by linarith [hy.1] : (0 : ℝ) < (J : ℝ) + y) (n + 1)
    have hp2 := zpow_neg_pos (by linarith [hy.2] : (0 : ℝ) < (J : ℝ) + (1 - y)) (n + 1)
    have hpow : |((-1 : ℝ) ^ (n + 1))| = 1 := by rw [abs_pow, abs_neg, abs_one, one_pow]
    have e : (J : ℝ) + 1 - y = (J : ℝ) + (1 - y) := by ring
    rw [e, Real.norm_eq_abs, abs_mul, abs_neg, Nat.abs_cast]
    have hsum : |((J : ℝ) + y) ^ (-((n + 1 : ℕ) : ℤ)) + (-1) ^ (n + 1) * ((J : ℝ) + (1 - y)) ^ (-((n + 1 : ℕ) : ℤ))|
        ≤ 2 * (c * ((J : ℝ) + 1)) ^ (-((n + 1 : ℕ) : ℤ)) := by
      calc |((J : ℝ) + y) ^ (-((n + 1 : ℕ) : ℤ)) + (-1) ^ (n + 1) * ((J : ℝ) + (1 - y)) ^ (-((n + 1 : ℕ) : ℤ))|
          ≤ |((J : ℝ) + y) ^ (-((n + 1 : ℕ) : ℤ))| + |(-1) ^ (n + 1) * ((J : ℝ) + (1 - y)) ^ (-((n + 1 : ℕ) : ℤ))| :=
            abs_add_le _ _
        _ = ((J : ℝ) + y) ^ (-((n + 1 : ℕ) : ℤ)) + ((J : ℝ) + (1 - y)) ^ (-((n + 1 : ℕ) : ℤ)) := by
            rw [abs_mul, hpow, one_mul, abs_of_pos hp1, abs_of_pos hp2]
        _ ≤ 2 * (c * ((J : ℝ) + 1)) ^ (-((n + 1 : ℕ) : ℤ)) := by linarith
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    calc (n : ℝ) * |((J : ℝ) + y) ^ (-((n + 1 : ℕ) : ℤ)) + (-1) ^ (n + 1) * ((J : ℝ) + (1 - y)) ^ (-((n + 1 : ℕ) : ℤ))|
        ≤ (n : ℝ) * (2 * (c * ((J : ℝ) + 1)) ^ (-((n + 1 : ℕ) : ℤ))) := mul_le_mul_of_nonneg_left hsum hn0
      _ = 2 * (n : ℝ) * (c * ((J : ℝ) + 1)) ^ (-((n + 1 : ℕ) : ℤ)) := by ring
  have hu : Summable (fun J : ℕ => 2 * (n : ℝ) * (c * ((J : ℝ) + 1)) ^ (-((n + 1 : ℕ) : ℤ))) :=
    (summable_scaled_zpow hc0 (by omega : 2 ≤ n + 1)).mul_left (2 * (n : ℝ))
  have hxt : x ∈ Ioo c (1 - c) := ⟨hcx, hcx'⟩
  have key := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hderiv hbound hxt
    (summable_latS_term n hn hx0 hx1) hxt
  have key2 : HasDerivAt (latS n) (∑' J : ℕ, -(n : ℝ) * (((J : ℝ) + x) ^ (-((n + 1 : ℕ) : ℤ))
      + (-1) ^ (n + 1) * ((J : ℝ) + 1 - x) ^ (-((n + 1 : ℕ) : ℤ)))) x := key
  rw [tsum_mul_left] at key2
  exact key2

/-- **`latS (j+1) = cl (j+1) κ_{j+1}`** on `(0, 1)`. -/
theorem latS_eq (j : ℕ) : ∀ {x : ℝ}, 0 < x → x < 1 → latS (j + 1) x = cl (j + 1) * kap (j + 1) x := by
  induction j with
  | zero =>
    intro x hx0 hx1
    show latS 1 x = cl 1 * kap 1 x
    rw [latS_one hx0 hx1, kap_one]
    show π * Real.cot (π * x) = 2 * π * (Real.cot (π * x) / 2)
    ring
  | succ j ih =>
    intro x hx0 hx1
    have hF := (hasDerivAt_latS (j + 1) (by omega) hx0 hx1).fun_sub ((hasDerivAt_kap j hx0 hx1).const_mul (cl (j + 1)))
    have h0 := deriv_zero_of_eq (a := 0) (b := 1) hx0 hx1 hF (fun y hy0 hy1 => by rw [ih hy0 hy1]; ring)
    have hj : ((j : ℝ) + 1) ≠ 0 := by positivity
    have hcl : cl (j + 1 + 1) = -(2 * π * sK (j + 1) / ((j + 1 : ℕ) : ℝ)) * cl (j + 1) := rfl
    push_cast at h0
    have hL : latS (j + 1 + 1) x = -(cl (j + 1) * (sK (j + 1) * (2 * π) * kap (j + 1 + 1) x)) / ((j : ℝ) + 1) := by
      rw [eq_div_iff hj]
      linear_combination (-1 : ℝ) * h0
    rw [hL, hcl]
    push_cast
    ring

end Tower.C6
