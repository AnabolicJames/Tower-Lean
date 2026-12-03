import Mathlib
import Tower.C6.Bilateral

/-!
# The Gram rung, step 9 (part 3): the radial limit of the damped identity

`eC x = e^{2πix}`.  A function `f : ℤ → ℝ` *decays* for `q` if `|f(m)| = O(q^{|m|})` (`Decay`); then its bilateral series
converges on the unit circle and `BS f (r e(x)) → BS f (e(x))` as `r → 1⁻` (`Decay.tendsto_BS`, dominated convergence).

`RadLim f x L` says that `BS f (r e(x)) → L` as `r → 1⁻`.  **`fay_limit`**: under the hypotheses of `fay_damped` and
radial limits for all the series involved, the identity holds between the limits; the products `z₁z₂ = r² e(x₁+x₂)`
are handled by `RadLim.tendsto_sq`.
-/

namespace Tower.C6

open Real Filter Topology

/-- `e(x) = exp(2πix)`. -/
noncomputable def eC (x : ℝ) : ℂ := Complex.exp (((2 * π * x : ℝ) : ℂ) * Complex.I)

theorem norm_eC (x : ℝ) : ‖eC x‖ = 1 := Complex.norm_exp_ofReal_mul_I (2 * π * x)

theorem eC_ne_zero (x : ℝ) : eC x ≠ 0 := Complex.exp_ne_zero _

theorem eC_add (x1 x2 : ℝ) : eC (x1 + x2) = eC x1 * eC x2 := by
  unfold eC
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem norm_ofReal_mul_eC {r : ℝ} (hr : 0 < r) (x : ℝ) : ‖(r : ℂ) * eC x‖ = r := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, norm_eC, mul_one]

/-- `f : ℤ → ℝ` decays for `q`: `|f(m)| = O(q^{|m|})`. -/
def Decay (q : ℝ) (f : ℤ → ℝ) : Prop := ∃ C : ℝ, ∀ m : ℤ, |f m| ≤ C * q ^ m.natAbs

theorem Decay.tame {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {f : ℤ → ℝ} (hf : Decay q f) : Tame q f := by
  obtain ⟨C, hC⟩ := hf
  have hC0 : 0 ≤ C := by
    have h := hC 0
    rw [Int.natAbs_zero, pow_zero, mul_one] at h
    exact (abs_nonneg _).trans h
  refine ⟨C, fun m => (hC m).trans (mul_le_mul_of_nonneg_left (le_min (pow_le_one₀ hq0.le hq1.le) ?_) hC0)⟩
  rcases le_total 0 m with hm | hm
  · have h1 : (1 : ℝ) ≤ q ^ (-m) := by
      rw [zpow_neg]
      exact (one_le_inv₀ (zpow_pos hq0 m)).mpr (zpow_le_one₀ hq0 hq1.le hm)
    exact (pow_le_one₀ hq0.le hq1.le).trans h1
  · have e : -m = (m.natAbs : ℤ) := (Int.ofNat_natAbs_of_nonpos hm).symm
    exact le_of_eq (by rw [e, zpow_natCast])

theorem summable_pow_natAbs {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) : Summable (fun m : ℤ => ρ ^ m.natAbs) := by
  have hg := summable_geometric_of_lt_one h0 h1
  refine Summable.of_nat_of_neg ?_ ?_
  · have e : (fun n : ℕ => ρ ^ ((n : ℤ)).natAbs) = fun n : ℕ => ρ ^ n := by
      funext n
      rw [Int.natAbs_natCast]
    show Summable (fun n : ℕ => ρ ^ ((n : ℤ)).natAbs)
    rw [e]
    exact hg
  · have e : (fun n : ℕ => ρ ^ (-(n : ℤ)).natAbs) = fun n : ℕ => ρ ^ n := by
      funext n
      rw [Int.natAbs_neg, Int.natAbs_natCast]
    show Summable (fun n : ℕ => ρ ^ (-(n : ℤ)).natAbs)
    rw [e]
    exact hg

theorem zpow_le_inv_pow_natAbs {r r0 : ℝ} (hr0 : 0 < r0) (h1 : r0 ≤ r) (h2 : r ≤ 1) (m : ℤ) :
    r ^ m ≤ (r0 ^ m.natAbs)⁻¹ := by
  have hr : 0 < r := hr0.trans_le h1
  rcases le_total 0 m with hm | hm
  · have a1 : r ^ m ≤ 1 := zpow_le_one₀ hr h2 hm
    have a2 : (1 : ℝ) ≤ (r0 ^ m.natAbs)⁻¹ :=
      (one_le_inv₀ (pow_pos hr0 _)).mpr (pow_le_one₀ hr0.le (h1.trans h2))
    exact a1.trans a2
  · have e : -m = (m.natAbs : ℤ) := (Int.ofNat_natAbs_of_nonpos hm).symm
    have e2 : r ^ m = (r ^ m.natAbs)⁻¹ := by
      rw [← zpow_natCast, ← e, zpow_neg, inv_inv]
    rw [e2]
    exact inv_anti₀ (pow_pos hr0 _) (pow_le_pow_left₀ hr0.le h1 _)

/-- The radial limit of the bilateral series of a decaying function. -/
theorem Decay.tendsto_BS {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {f : ℤ → ℝ} (hf : Decay q f) (x : ℝ) :
    Tendsto (fun r : ℝ => BS f ((r : ℂ) * eC x)) (𝓝[<] 1) (𝓝 (BS f (eC x))) := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨r0, hr0q, hr01⟩ := exists_between hq1
  have hr0 : 0 < r0 := hq0.trans hr0q
  have hρ1 : q / r0 < 1 := (div_lt_one hr0).mpr hr0q
  have hρ0 : 0 ≤ q / r0 := (div_pos hq0 hr0).le
  have hbs : Summable (fun m : ℤ => C * (q / r0) ^ m.natAbs) := (summable_pow_natAbs hρ0 hρ1).mul_left C
  have hlim : ∀ m : ℤ, Tendsto (fun r : ℝ => (f m : ℂ) * ((r : ℂ) * eC x) ^ m) (𝓝[<] 1)
      (𝓝 ((f m : ℂ) * (eC x) ^ m)) := by
    intro m
    have h1 : ContinuousAt (fun r : ℝ => (r : ℂ) * eC x) 1 :=
      (Complex.continuous_ofReal.mul continuous_const).continuousAt
    have hz : ((1 : ℝ) : ℂ) * eC x ≠ 0 := by
      rw [Complex.ofReal_one, one_mul]
      exact eC_ne_zero x
    have h2 : ContinuousAt (fun r : ℝ => ((r : ℂ) * eC x) ^ m) 1 :=
      ContinuousAt.comp (g := fun z : ℂ => z ^ m) (f := fun r : ℝ => (r : ℂ) * eC x) (x := (1 : ℝ))
        (continuousAt_zpow₀ _ m (Or.inl hz)) h1
    have h3 : ContinuousAt (fun r : ℝ => (f m : ℂ) * ((r : ℂ) * eC x) ^ m) 1 := continuousAt_const.mul h2
    have h4 : Tendsto (fun r : ℝ => (f m : ℂ) * ((r : ℂ) * eC x) ^ m) (𝓝[<] 1)
        (𝓝 ((f m : ℂ) * (((1 : ℝ) : ℂ) * eC x) ^ m)) := h3.tendsto.mono_left nhdsWithin_le_nhds
    rw [Complex.ofReal_one, one_mul] at h4
    exact h4
  have hbound : ∀ᶠ r : ℝ in 𝓝[<] 1, ∀ m : ℤ,
      ‖(f m : ℂ) * ((r : ℂ) * eC x) ^ m‖ ≤ C * (q / r0) ^ m.natAbs := by
    filter_upwards [Ioo_mem_nhdsLT hr01] with r hr
    intro m
    have hr' : 0 < r := hr0.trans hr.1
    have hn : ‖(f m : ℂ) * ((r : ℂ) * eC x) ^ m‖ = |f m| * r ^ m := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_zpow, norm_ofReal_mul_eC hr']
    rw [hn]
    have hCq : 0 ≤ C * q ^ m.natAbs := (abs_nonneg _).trans (hC m)
    calc |f m| * r ^ m ≤ (C * q ^ m.natAbs) * (r0 ^ m.natAbs)⁻¹ :=
          mul_le_mul (hC m) (zpow_le_inv_pow_natAbs hr0 hr.1.le hr.2.le m) (zpow_nonneg hr'.le m) hCq
      _ = C * (q / r0) ^ m.natAbs := by rw [div_pow]; ring
  have key := tendsto_tsum_of_dominated_convergence hbs hlim hbound
  exact key

theorem BS_const_mul (c : ℝ) (f : ℤ → ℝ) (z : ℂ) : BS (fun m => c * f m) z = (c : ℂ) * BS f z := by
  show ∑' m : ℤ, ((c * f m : ℝ) : ℂ) * z ^ m = (c : ℂ) * ∑' m : ℤ, (f m : ℂ) * z ^ m
  rw [← tsum_mul_left]
  exact tsum_congr fun m => by rw [Complex.ofReal_mul, mul_assoc]

/-- `BS f (r e(x)) → L` as `r → 1⁻`. -/
def RadLim (f : ℤ → ℝ) (x : ℝ) (L : ℂ) : Prop :=
  Tendsto (fun r : ℝ => BS f ((r : ℂ) * eC x)) (𝓝[<] 1) (𝓝 L)

theorem RadLim.tendsto {f : ℤ → ℝ} {x : ℝ} {L : ℂ} (h : RadLim f x L) :
    Tendsto (fun r : ℝ => BS f ((r : ℂ) * eC x)) (𝓝[<] 1) (𝓝 L) := h

theorem Decay.radLim {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {f : ℤ → ℝ} (hf : Decay q f) (x : ℝ) :
    RadLim f x (BS f (eC x)) := hf.tendsto_BS hq0 hq1 x

theorem RadLim.const_mul {f : ℤ → ℝ} {x : ℝ} {L : ℂ} (h : RadLim f x L) (c : ℝ) :
    RadLim (fun m => c * f m) x ((c : ℂ) * L) := by
  have h1 : Tendsto (fun r : ℝ => (c : ℂ) * BS f ((r : ℂ) * eC x)) (𝓝[<] 1) (𝓝 ((c : ℂ) * L)) :=
    h.tendsto.const_mul (c : ℂ)
  have e : (fun r : ℝ => BS (fun m => c * f m) ((r : ℂ) * eC x))
      = fun r : ℝ => (c : ℂ) * BS f ((r : ℂ) * eC x) := by
    funext r
    exact BS_const_mul c f _
  show Tendsto (fun r : ℝ => BS (fun m => c * f m) ((r : ℂ) * eC x)) (𝓝[<] 1) (𝓝 ((c : ℂ) * L))
  rw [e]
  exact h1

/-- The radial limit along `z₁ z₂ = r² e(x₁ + x₂)`. -/
theorem RadLim.tendsto_sq {f : ℤ → ℝ} {x1 x2 : ℝ} {L : ℂ} (h : RadLim f (x1 + x2) L) :
    Tendsto (fun r : ℝ => BS f (((r : ℂ) * eC x1) * ((r : ℂ) * eC x2))) (𝓝[<] 1) (𝓝 L) := by
  have hc : ContinuousAt (fun r : ℝ => r * r) 1 := (continuous_id.mul continuous_id).continuousAt
  have h1 : Tendsto (fun r : ℝ => r * r) (𝓝[<] 1) (𝓝 ((1 : ℝ) * 1)) := hc.tendsto.mono_left nhdsWithin_le_nhds
  rw [mul_one] at h1
  have hφ : Tendsto (fun r : ℝ => r * r) (𝓝[<] 1) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1 ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 from one_pos)] with r hr
    show r * r < 1
    nlinarith [hr.1, hr.2]
  have h2 : Tendsto (fun r : ℝ => BS f (((r * r : ℝ) : ℂ) * eC (x1 + x2))) (𝓝[<] 1) (𝓝 L) :=
    h.tendsto.comp hφ
  have e : (fun r : ℝ => BS f (((r * r : ℝ) : ℂ) * eC (x1 + x2)))
      = fun r : ℝ => BS f (((r : ℂ) * eC x1) * ((r : ℂ) * eC x2)) := by
    funext r
    rw [eC_add, Complex.ofReal_mul]
    congr 1
    ring
  rw [e] at h2
  exact h2

/-- **The limit form of Fay's identity**: under the hypotheses of `fay_damped` and radial limits of all the bilateral
series involved, the identity holds between the limits. -/
theorem fay_limit {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {NA NB NC : ℕ}
    {A B : Fin NA → ℤ → ℝ} {F G : Fin NB → ℤ → ℝ} {F' G' : Fin NC → ℤ → ℝ} {h0 h1 h2 : ℤ → ℝ}
    (hA : ∀ i, Tame q (A i)) (hB : ∀ i, Tame q (B i)) (hF : ∀ i, Tame q (F i)) (hG : ∀ i, Tame q (G i))
    (hF' : ∀ i, Tame q (F' i)) (hG' : ∀ i, Tame q (G' i))
    (hh0 : Tame q h0) (hh1 : Tame q h1) (hh2 : Tame q h2)
    (hpt : ∀ m n : ℤ, ∑ i, A i m * B i (m + n)
        = (if n = 0 then h0 m else 0) + (if m = 0 then h1 n else 0) + (if m + n = 0 then h2 m else 0)
          + ∑ i, F i m * G i n + ∑ i, F' i (m + n) * G' i (-n))
    {x1 x2 : ℝ} {a b : Fin NA → ℂ} {f g : Fin NB → ℂ} {f' g' : Fin NC → ℂ} {H0 H1 H2 : ℂ}
    (la : ∀ i, RadLim (A i) x1 (a i)) (lb : ∀ i, RadLim (B i) x2 (b i))
    (l0 : RadLim h0 (x1 + x2) H0) (l1 : RadLim h1 x2 H1) (l2 : RadLim h2 x1 H2)
    (lf : ∀ i, RadLim (F i) (x1 + x2) (f i)) (lg : ∀ i, RadLim (G i) x2 (g i))
    (lf' : ∀ i, RadLim (F' i) (x1 + x2) (f' i)) (lg' : ∀ i, RadLim (G' i) x1 (g' i)) :
    ∑ i, a i * b i = H0 + H1 + H2 + ∑ i, f i * g i + ∑ i, f' i * g' i := by
  have hL : Tendsto (fun r : ℝ => ∑ i, BS (A i) ((r : ℂ) * eC x1) * BS (B i) ((r : ℂ) * eC x2)) (𝓝[<] 1)
      (𝓝 (∑ i, a i * b i)) :=
    tendsto_finsetSum _ fun i _ => (la i).tendsto.mul (lb i).tendsto
  have hR : Tendsto (fun r : ℝ =>
        BS h0 (((r : ℂ) * eC x1) * ((r : ℂ) * eC x2)) + BS h1 ((r : ℂ) * eC x2) + BS h2 ((r : ℂ) * eC x1)
          + ∑ i, BS (F i) (((r : ℂ) * eC x1) * ((r : ℂ) * eC x2)) * BS (G i) ((r : ℂ) * eC x2)
          + ∑ i, BS (F' i) (((r : ℂ) * eC x1) * ((r : ℂ) * eC x2)) * BS (G' i) ((r : ℂ) * eC x1))
      (𝓝[<] 1) (𝓝 (H0 + H1 + H2 + ∑ i, f i * g i + ∑ i, f' i * g' i)) :=
    (((l0.tendsto_sq.add l1.tendsto).add l2.tendsto).add
      (tendsto_finsetSum _ fun i _ => (lf i).tendsto_sq.mul (lg i).tendsto)).add
      (tendsto_finsetSum _ fun i _ => (lf' i).tendsto_sq.mul (lg' i).tendsto)
  refine tendsto_nhds_unique_of_eventuallyEq hL hR ?_
  have hr01 : (1 + q) / 2 < 1 := by linarith
  filter_upwards [Ioo_mem_nhdsLT hr01] with r hr
  have hr0 : 0 < r := by linarith [hr.1]
  have hqr : q < r := by linarith [hr.1]
  have h3 : 0 < (r - (1 + q) / 2) * (r + (1 + q) / 2) :=
    mul_pos (by linarith [hr.1]) (by linarith [hr.1])
  have hqr2 : q < r * r := by nlinarith [h3, sq_nonneg (1 - q)]
  have hn1 : ‖(r : ℂ) * eC x1‖ = r := norm_ofReal_mul_eC hr0 x1
  have hn2 : ‖(r : ℂ) * eC x2‖ = r := norm_ofReal_mul_eC hr0 x2
  exact fay_damped hq0 hA hB hF hG hF' hG' hh0 hh1 hh2 hpt (by rw [hn1]; exact hqr) (by rw [hn1]; exact hr.2)
    (by rw [hn2]; exact hqr) (by rw [hn2]; exact hr.2) (by rw [norm_mul, hn1, hn2]; exact hqr2)

end Tower.C6
