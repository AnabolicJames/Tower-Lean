import Mathlib
import Tower.C6.RegT1three

/-!
# Wave C6-L111: the soft letters in the `S`-dual frame

The fL side of the anchor, step 3 (design v3, A3).  At the soft point `x = 1 - ε` the `S`-dual towers split off their slowest
row, a Bose kernel at scale `ε`:
`hT k ε Z = ε^{k-1} S(εZ) + hTp k ε Z` (**`hT_split`**), `S(v) = 1/(e^{2πv} - 1)` (**`hasSum_Sb`**), so that
* **`lO_soft`**: `lO k (1-ε) y = (-1)^{(k-1)/2} y^{-k} (B_k(1-ε)/k - hT k (1-ε) (1/y) + ε^{k-1} S(ε/y) + hTp k ε (1/y))`,
* **`lE_soft`**: `lE k (1-ε) y = (-1)^{k/2} y^{-k} (B_k(1-ε)/k - hT k (1-ε) (1/y) - ε^{k-1} S(ε/y) - hTp k ε (1/y))`.
The hard rests `hTp k ε` and `hT k (1-ε)` are bounded uniformly (**`hTp_le`**, **`hT_one_sub_le`**) and tend to `hT k 1` as
`ε → 0⁺` (**`tendsto_hTp`**, **`tendsto_hT_one_sub`**).
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

/-- The Bose kernel `S(v) = 1/(e^{2πv} - 1)`. -/
noncomputable def Sb (v : ℝ) : ℝ := 1 / (Real.exp (2 * π * v) - 1)

theorem hasSum_Sb {v : ℝ} (hv : 0 < v) :
    HasSum (fun m : ℕ => Real.exp (-(2 * π * ((m : ℝ) + 1) * v))) (Sb v) := by
  have hr0 : 0 ≤ Real.exp (-(2 * π * v)) := (Real.exp_pos _).le
  have hr1 : Real.exp (-(2 * π * v)) < 1 := Real.exp_lt_one_iff.mpr (by have := Real.pi_pos; nlinarith)
  have h := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (Real.exp (-(2 * π * v)))
  have e : (fun m : ℕ => Real.exp (-(2 * π * ((m : ℝ) + 1) * v)))
      = fun i : ℕ => Real.exp (-(2 * π * v)) * Real.exp (-(2 * π * v)) ^ i := by
    funext m
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  have hE : Real.exp (2 * π * v) * Real.exp (-(2 * π * v)) = 1 := by
    rw [← Real.exp_add]
    simp
  have hpos : 0 < Real.exp (2 * π * v) - 1 := by
    have : 1 < Real.exp (2 * π * v) := Real.one_lt_exp_iff.mpr (by have := Real.pi_pos; positivity)
    linarith
  have h1r : 0 < 1 - Real.exp (-(2 * π * v)) := by linarith
  have hv' : Real.exp (-(2 * π * v)) * (1 - Real.exp (-(2 * π * v)))⁻¹ = Sb v := by
    unfold Sb
    rw [← div_eq_mul_inv, div_eq_div_iff h1r.ne' hpos.ne']
    linarith
  rw [e, ← hv']
  exact h

theorem Sb_pos {v : ℝ} (hv : 0 < v) : 0 < Sb v := by
  unfold Sb
  have : 1 < Real.exp (2 * π * v) := Real.one_lt_exp_iff.mpr (by have := Real.pi_pos; positivity)
  have h : 0 < Real.exp (2 * π * v) - 1 := by linarith
  positivity

/-- `S(v) ≤ 1/(2πv)`. -/
theorem Sb_le {v : ℝ} (hv : 0 < v) : Sb v ≤ 1 / (2 * π * v) := by
  unfold Sb
  have h1 : 2 * π * v + 1 ≤ Real.exp (2 * π * v) := Real.add_one_le_exp _
  have h2 : 0 < 2 * π * v := by have := Real.pi_pos; positivity
  have h3 : 0 < Real.exp (2 * π * v) - 1 := by linarith
  exact one_div_le_one_div_of_le h2 (by linarith)

/-- The tower without its slowest row. -/
noncomputable def hTp (k : ℕ) (x Z : ℝ) : ℝ :=
  ∑' p : ℕ × ℕ, ((p.2 : ℝ) + 1 + x) ^ (k - 1) * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1 + x) * Z))

theorem summable_hTp_term (k : ℕ) {x Z : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (hZ : 0 < Z) :
    Summable fun p : ℕ × ℕ =>
      ((p.2 : ℝ) + 1 + x) ^ (k - 1) * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1 + x) * Z)) := by
  have hs := summable_hT_term k hx0 hx1 hZ
  have hinj : Function.Injective (fun p : ℕ × ℕ => (p.1, p.2 + 1)) := by
    intro a b h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (by omega)
  have h2 := hs.comp_injective hinj
  refine h2.congr (fun p => ?_)
  simp only [Function.comp, Nat.cast_add, Nat.cast_one]

theorem hT_split (k : ℕ) {x Z : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (hZ : 0 < Z) :
    hT k x Z = x ^ (k - 1) * Sb (x * Z) + hTp k x Z := by
  have hs := summable_hT_term k hx0 hx1 hZ
  set f : ℕ × ℕ → ℝ := fun p =>
    ((p.2 : ℝ) + x) ^ (k - 1) * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x) * Z)) with hf
  have hrow : ∀ m : ℕ, Summable (fun n : ℕ => f (m, n)) := fun m => hs.prod_factor m
  have hT_eq : hT k x Z = ∑' m : ℕ, ∑' n : ℕ, f (m, n) := by
    unfold hT
    exact hs.tsum_prod
  have hsplit : (fun m : ℕ => ∑' n : ℕ, f (m, n)) = fun m => f (m, 0) + ∑' n : ℕ, f (m, n + 1) :=
    funext (fun m => (hrow m).tsum_eq_zero_add)
  have hinj0 : Function.Injective (fun m : ℕ => ((m, 0) : ℕ × ℕ)) := by
    intro a b h
    simpa using h
  have hs0 : Summable (fun m : ℕ => f (m, 0)) := hs.comp_injective hinj0
  have hg := summable_hTp_term k hx0 hx1 hZ
  have hgf : ∀ p : ℕ × ℕ, ((p.2 : ℝ) + 1 + x) ^ (k - 1)
      * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1 + x) * Z)) = f (p.1, p.2 + 1) := by
    intro p
    simp only [hf, Nat.cast_add, Nat.cast_one] <;> ring_nf
  have hs1 : Summable (fun m : ℕ => ∑' n : ℕ, f (m, n + 1)) := by
    have h := hg.prod
    refine h.congr (fun m => ?_)
    exact tsum_congr (fun n => hgf (m, n))
  have hTp_eq : hTp k x Z = ∑' m : ℕ, ∑' n : ℕ, f (m, n + 1) := by
    unfold hTp
    rw [hg.tsum_prod]
    exact tsum_congr (fun m => tsum_congr (fun n => hgf (m, n)))
  have hfirst : ∑' m : ℕ, f (m, 0) = x ^ (k - 1) * Sb (x * Z) := by
    have hS := (hasSum_Sb (mul_pos hx0 hZ)).mul_left (x ^ (k - 1))
    have e : (fun m : ℕ => f (m, 0))
        = fun m : ℕ => x ^ (k - 1) * Real.exp (-(2 * π * ((m : ℝ) + 1) * (x * Z))) := by
      funext m
      simp only [hf, Nat.cast_zero, zero_add] <;> ring_nf
    rw [e]
    exact hS.tsum_eq
  rw [hT_eq, hsplit, hs0.tsum_add hs1, hfirst, hTp_eq]

/-- **`lO` at the soft point.** -/
theorem lO_soft {k : ℕ} (hk : 3 ≤ k) (ho : Odd k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {y : ℝ} (hy : 0 < y) :
    lO k (1 - ε) y = (-1) ^ ((k - 1) / 2) / y ^ k * (bernoulliFun k (1 - ε) / k - hT k (1 - ε) (1 / y)
      + (ε ^ (k - 1) * Sb (ε * (1 / y)) + hTp k ε (1 / y))) := by
  have h := sigma_map_odd hk ho (x := 1 - ε) (by linarith) (by linarith) hy
  rw [sub_sub_cancel, hT_split k hε0 hε1.le (one_div_pos.mpr hy)] at h
  unfold lO
  exact h

/-- **`lE` at the soft point.** -/
theorem lE_soft {k : ℕ} (hk : 2 ≤ k) (he : Even k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {y : ℝ} (hy : 0 < y) :
    lE k (1 - ε) y = (-1) ^ (k / 2) / y ^ k * (bernoulliFun k (1 - ε) / k - hT k (1 - ε) (1 / y)
      - (ε ^ (k - 1) * Sb (ε * (1 / y)) + hTp k ε (1 / y))) := by
  have h := sigma_map_even_two_le hk he (x := 1 - ε) (by linarith) (by linarith) hy
  rw [sub_sub_cancel, hT_split k hε0 hε1.le (one_div_pos.mpr hy)] at h
  unfold lE
  exact h

/-! ### Uniform bounds of the hard rests -/

theorem hTp_term_le (k : ℕ) {x Z : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hZ : 0 < Z) (p : ℕ × ℕ) :
    ((p.2 : ℝ) + 1 + x) ^ (k - 1) * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1 + x) * Z))
      ≤ 2 ^ (k - 1) * (((p.2 : ℝ) + 1) ^ (k - 1)
        * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) * Z))) := by
  have hn : (0 : ℝ) ≤ (p.2 : ℝ) := Nat.cast_nonneg _
  have hm : (0 : ℝ) ≤ (p.1 : ℝ) := Nat.cast_nonneg _
  have hpow : ((p.2 : ℝ) + 1 + x) ^ (k - 1) ≤ 2 ^ (k - 1) * ((p.2 : ℝ) + 1) ^ (k - 1) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  have hexp : Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1 + x) * Z))
      ≤ Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) * Z)) := by
    apply Real.exp_le_exp.mpr
    have := Real.pi_pos
    have h1 : 0 ≤ 2 * π * ((p.1 : ℝ) + 1) * x * Z := by positivity
    nlinarith
  calc ((p.2 : ℝ) + 1 + x) ^ (k - 1) * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1 + x) * Z))
      ≤ (2 ^ (k - 1) * ((p.2 : ℝ) + 1) ^ (k - 1))
          * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) * Z)) :=
        mul_le_mul hpow hexp (Real.exp_pos _).le (by positivity)
    _ = 2 ^ (k - 1) * (((p.2 : ℝ) + 1) ^ (k - 1)
        * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) * Z))) := by ring

theorem hT_one_eq (k : ℕ) (Z : ℝ) :
    hT k 1 Z = ∑' p : ℕ × ℕ, ((p.2 : ℝ) + 1) ^ (k - 1)
      * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) * Z)) := rfl

theorem hTp_nonneg (k : ℕ) {x : ℝ} (hx : 0 ≤ x) (Z : ℝ) : 0 ≤ hTp k x Z := by
  unfold hTp
  exact tsum_nonneg (fun p => mul_nonneg (pow_nonneg (by positivity) _) (Real.exp_pos _).le)

theorem hTp_le (k : ℕ) {x Z : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hZ : 0 < Z) :
    hTp k x Z ≤ 2 ^ (k - 1) * hT k 1 Z := by
  have h1 := summable_hT_term k (x := 1) one_pos le_rfl hZ
  have hb := h1.mul_left (2 ^ (k - 1))
  have hs : Summable fun p : ℕ × ℕ => ((p.2 : ℝ) + 1 + x) ^ (k - 1)
      * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1 + x) * Z)) :=
    hb.of_nonneg_of_le (fun p => mul_nonneg (pow_nonneg (by positivity) _) (Real.exp_pos _).le)
      (fun p => hTp_term_le k hx0 hx1 hZ p)
  unfold hTp
  rw [hT_one_eq, ← tsum_mul_left]
  exact hs.tsum_le_tsum (fun p => hTp_term_le k hx0 hx1 hZ p) hb

theorem hT_one_sub_term_le (k : ℕ) {ε Z : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) (hZ : 0 < Z) (p : ℕ × ℕ) :
    ((p.2 : ℝ) + (1 - ε)) ^ (k - 1) * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + (1 - ε)) * Z))
      ≤ 2 ^ (k - 1) * (((p.2 : ℝ) + 1 / 2) ^ (k - 1)
        * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1 / 2) * Z))) := by
  have hn : (0 : ℝ) ≤ (p.2 : ℝ) := Nat.cast_nonneg _
  have hm : (0 : ℝ) ≤ (p.1 : ℝ) := Nat.cast_nonneg _
  have hpow : ((p.2 : ℝ) + (1 - ε)) ^ (k - 1) ≤ 2 ^ (k - 1) * ((p.2 : ℝ) + 1 / 2) ^ (k - 1) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  have hexp : Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + (1 - ε)) * Z))
      ≤ Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1 / 2) * Z)) := by
    apply Real.exp_le_exp.mpr
    have := Real.pi_pos
    have h1 : 0 ≤ 2 * π * ((p.1 : ℝ) + 1) * (1 / 2 - ε) * Z := by
      have : 0 ≤ 1 / 2 - ε := by linarith
      positivity
    nlinarith
  calc ((p.2 : ℝ) + (1 - ε)) ^ (k - 1) * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + (1 - ε)) * Z))
      ≤ (2 ^ (k - 1) * ((p.2 : ℝ) + 1 / 2) ^ (k - 1))
          * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1 / 2) * Z)) :=
        mul_le_mul hpow hexp (Real.exp_pos _).le (by positivity)
    _ = 2 ^ (k - 1) * (((p.2 : ℝ) + 1 / 2) ^ (k - 1)
        * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1 / 2) * Z))) := by ring

theorem hT_one_sub_le (k : ℕ) {ε Z : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) (hZ : 0 < Z) :
    hT k (1 - ε) Z ≤ 2 ^ (k - 1) * hT k (1 / 2) Z := by
  have h1 := summable_hT_term k (x := 1 / 2) (by norm_num) (by norm_num) hZ
  have hb := h1.mul_left (2 ^ (k - 1))
  have hs := summable_hT_term k (x := 1 - ε) (by linarith) (by linarith) hZ
  unfold hT
  rw [← tsum_mul_left]
  exact hs.tsum_le_tsum (fun p => hT_one_sub_term_le k hε0 hε1 hZ p) hb

/-! ### Limits as `ε → 0⁺` -/

theorem tendsto_hTp (k : ℕ) {Z : ℝ} (hZ : 0 < Z) :
    Tendsto (fun ε => hTp k ε Z) (𝓝[>] 0) (𝓝 (hT k 1 Z)) := by
  have h1 := summable_hT_term k (x := 1) one_pos le_rfl hZ
  have hb := h1.mul_left (2 ^ (k - 1))
  rw [hT_one_eq]
  unfold hTp
  refine tendsto_tsum_of_dominated_convergence hb (fun p => ?_) ?_
  · have hc : Continuous (fun ε : ℝ => ((p.2 : ℝ) + 1 + ε) ^ (k - 1)
        * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1 + ε) * Z))) := by fun_prop
    have h2 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simp only [add_zero] at h2
    exact h2
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
    intro p
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (by linarith [hε.1]) _) (Real.exp_pos _).le)]
    exact hTp_term_le k hε.1.le hε.2.le hZ p

theorem tendsto_hT_one_sub (k : ℕ) {Z : ℝ} (hZ : 0 < Z) :
    Tendsto (fun ε => hT k (1 - ε) Z) (𝓝[>] 0) (𝓝 (hT k 1 Z)) := by
  have h1 := summable_hT_term k (x := 1 / 2) (by norm_num) (by norm_num) hZ
  have hb := h1.mul_left (2 ^ (k - 1))
  unfold hT
  refine tendsto_tsum_of_dominated_convergence hb (fun p => ?_) ?_
  · have hc : Continuous (fun ε : ℝ => ((p.2 : ℝ) + (1 - ε)) ^ (k - 1)
        * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + (1 - ε)) * Z))) := by fun_prop
    have h2 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simp only [sub_zero] at h2
    exact h2
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with ε hε
    intro p
    have hx : 0 ≤ (p.2 : ℝ) + (1 - ε) := by
      have : (0 : ℝ) ≤ (p.2 : ℝ) := Nat.cast_nonneg _
      linarith [hε.2]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hx _) (Real.exp_pos _).le)]
    exact hT_one_sub_term_le k hε.1.le hε.2.le hZ p

end Tower.C6
