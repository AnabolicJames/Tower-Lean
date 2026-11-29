import Mathlib
import Tower.C6.RegBound

/-!
# The Gram rung, step 7 (part 2): the derivative of a word along curves of letters

`LB f E κ N`: a letter with pure-power data of size `E`.  `LD t F dF κ N`: the curve `s ↦ F s` of letters is differentiable at
`t` in size, with derivative `dF`: `F s - F t - (s - t) dF` has size `≤ E |s - t|²` near `t`.  Since the regularised word is a
bounded trilinear form (`RI3_le`), it is differentiable along such curves, with the Leibniz rule: **`RI3_hasDerivAt`**.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

/-! ### Sizes: monotonicity, sums, multiples -/

theorem PPB.mono {f : ℝ → ℝ} {A B : Polynomial ℝ} {E E' κ : ℝ} {N : ℕ} (h : PPB f A B E κ N) (hE : E ≤ E') :
    PPB f A B E' κ N := by
  obtain ⟨hc, hE0, hκ, h0, hinf, hdA, hdB, hcA, hcB⟩ := h
  exact ⟨hc, hE0.trans hE, hκ,
    fun y hy hy1 => (h0 y hy hy1).trans (mul_le_mul_of_nonneg_right hE (Real.exp_pos _).le),
    fun y hy => (hinf y hy).trans (mul_le_mul_of_nonneg_right hE (Real.exp_pos _).le), hdA, hdB,
    fun j => (hcA j).trans hE, fun j => (hcB j).trans hE⟩

theorem PPB.add {f g : ℝ → ℝ} {A B A' B' : Polynomial ℝ} {E E' κ : ℝ} {N : ℕ} (hf : PPB f A B E κ N)
    (hg : PPB g A' B' E' κ N) : PPB (fun y => f y + g y) (A + A') (B + B') (E + E') κ N := by
  obtain ⟨hcf, hE, hκ, h0, hinf, hdA, hdB, hcA, hcB⟩ := hf
  obtain ⟨hcg, hE', -, h0', hinf', hdA', hdB', hcA', hcB'⟩ := hg
  refine ⟨hcf.add hcg, add_nonneg hE hE', hκ, fun y hy hy1 => ?_, fun y hy => ?_,
    Polynomial.natDegree_add_le_of_degree_le hdA hdA', Polynomial.natDegree_add_le_of_degree_le hdB hdB',
    fun j => ?_, fun j => ?_⟩
  · have e : f y + g y - (A + A').eval y⁻¹ = (f y - A.eval y⁻¹) + (g y - A'.eval y⁻¹) := by
      rw [Polynomial.eval_add]
      ring
    show |f y + g y - (A + A').eval y⁻¹| ≤ (E + E') * Real.exp (-(κ / y))
    rw [e, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (h0 y hy hy1) (h0' y hy hy1))
  · have e : f y + g y - (B + B').eval y = (f y - B.eval y) + (g y - B'.eval y) := by
      rw [Polynomial.eval_add]
      ring
    show |f y + g y - (B + B').eval y| ≤ (E + E') * Real.exp (-(κ * y))
    rw [e, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hinf y hy) (hinf' y hy))
  · rw [Polynomial.coeff_add]
    exact (abs_add_le _ _).trans (add_le_add (hcA j) (hcA' j))
  · rw [Polynomial.coeff_add]
    exact (abs_add_le _ _).trans (add_le_add (hcB j) (hcB' j))

theorem PPB.const_mul {f : ℝ → ℝ} {A B : Polynomial ℝ} {E κ : ℝ} {N : ℕ} (hf : PPB f A B E κ N) (a : ℝ) :
    PPB (fun y => a * f y) (Polynomial.C a * A) (Polynomial.C a * B) (|a| * E) κ N := by
  obtain ⟨hc, hE, hκ, h0, hinf, hdA, hdB, hcA, hcB⟩ := hf
  refine ⟨continuousOn_const.mul hc, mul_nonneg (abs_nonneg a) hE, hκ, fun y hy hy1 => ?_, fun y hy => ?_,
    (Polynomial.natDegree_C_mul_le a A).trans hdA, (Polynomial.natDegree_C_mul_le a B).trans hdB,
    fun j => ?_, fun j => ?_⟩
  · show |a * f y - (Polynomial.C a * A).eval y⁻¹| ≤ |a| * E * Real.exp (-(κ / y))
    rw [Polynomial.eval_mul, Polynomial.eval_C, ← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h0 y hy hy1) (abs_nonneg a)
  · show |a * f y - (Polynomial.C a * B).eval y| ≤ |a| * E * Real.exp (-(κ * y))
    rw [Polynomial.eval_mul, Polynomial.eval_C, ← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hinf y hy) (abs_nonneg a)
  · rw [Polynomial.coeff_C_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hcA j) (abs_nonneg a)
  · rw [Polynomial.coeff_C_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hcB j) (abs_nonneg a)

theorem PPB.congr {f g : ℝ → ℝ} {A B : Polynomial ℝ} {E κ : ℝ} {N : ℕ} (hf : PPB f A B E κ N)
    (h : ∀ y, 0 < y → f y = g y) : PPB g A B E κ N := by
  obtain ⟨hc, hE, hκ, h0, hinf, hrest⟩ := hf
  refine ⟨hc.congr (fun y hy => (h y hy).symm), hE, hκ, fun y hy hy1 => ?_, fun y hy => ?_, hrest⟩
  · rw [← h y hy]
    exact h0 y hy hy1
  · rw [← h y (lt_of_lt_of_le one_pos hy)]
    exact hinf y hy

/-- A letter with pure-power data of size `E`. -/
def LB (f : ℝ → ℝ) (E κ : ℝ) (N : ℕ) : Prop :=
  ∃ A B : Polynomial ℝ, PPB f A B E κ N ∧ A.coeff 0 = 0 ∧ A.coeff 1 = 0

theorem LB.isLetter {f : ℝ → ℝ} {E κ : ℝ} {N : ℕ} (h : LB f E κ N) : IsLetter f := by
  obtain ⟨A, B, hp, h0, h1⟩ := h
  exact ⟨A, B, hp.isPP, h0, h1⟩

theorem LB.nonneg {f : ℝ → ℝ} {E κ : ℝ} {N : ℕ} (h : LB f E κ N) : 0 ≤ E := by
  obtain ⟨A, B, hp, -, -⟩ := h
  exact hp.2.1

theorem LB.mono {f : ℝ → ℝ} {E E' κ : ℝ} {N : ℕ} (h : LB f E κ N) (hE : E ≤ E') : LB f E' κ N := by
  obtain ⟨A, B, hp, h0, h1⟩ := h
  exact ⟨A, B, hp.mono hE, h0, h1⟩

theorem LB.add {f g : ℝ → ℝ} {E E' κ : ℝ} {N : ℕ} (hf : LB f E κ N) (hg : LB g E' κ N) :
    LB (fun y => f y + g y) (E + E') κ N := by
  obtain ⟨A, B, hp, h0, h1⟩ := hf
  obtain ⟨A', B', hp', h0', h1'⟩ := hg
  exact ⟨A + A', B + B', hp.add hp', by rw [Polynomial.coeff_add, h0, h0', add_zero],
    by rw [Polynomial.coeff_add, h1, h1', add_zero]⟩

theorem LB.const_mul {f : ℝ → ℝ} {E κ : ℝ} {N : ℕ} (hf : LB f E κ N) (a : ℝ) :
    LB (fun y => a * f y) (|a| * E) κ N := by
  obtain ⟨A, B, hp, h0, h1⟩ := hf
  exact ⟨Polynomial.C a * A, Polynomial.C a * B, hp.const_mul a, by rw [Polynomial.coeff_C_mul, h0, mul_zero],
    by rw [Polynomial.coeff_C_mul, h1, mul_zero]⟩

theorem LB.congr {f g : ℝ → ℝ} {E κ : ℝ} {N : ℕ} (hf : LB f E κ N) (h : ∀ y, 0 < y → f y = g y) :
    LB g E κ N := by
  obtain ⟨A, B, hp, h0, h1⟩ := hf
  exact ⟨A, B, hp.congr h, h0, h1⟩

theorem RI3_le (κ : ℝ) (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (a b c : ℝ → ℝ) (Ea Eb Ec : ℝ),
    LB a Ea κ N → LB b Eb κ N → LB c Ec κ N → |RI3 a b c| ≤ C * Ea * Eb * Ec := by
  obtain ⟨C, hC, h⟩ := RI3_bound κ N
  refine ⟨C, hC, fun a b c Ea Eb Ec ha hb hc => ?_⟩
  obtain ⟨Aa, Ba, hpa, ha0, ha1⟩ := ha
  obtain ⟨Ab, Bb, hpb, hb0, hb1⟩ := hb
  obtain ⟨Ac, Bc, hpc, hc0, hc1⟩ := hc
  exact h a b c Aa Ba Ab Bb Ac Bc Ea Eb Ec hpa ha0 ha1 hpb hb0 hb1 hpc hc0 hc1

/-! ### A perturbed letter in one slot -/

theorem RI3_pert_left {f d r g h : ℝ → ℝ} (hf : IsLetter f) (hd : IsLetter d) (hr : IsLetter r)
    (hg : IsLetter g) (hh : IsLetter h) (a : ℝ) :
    RI3 (fun y => f y + (a * d y + r y)) g h = RI3 f g h + a * RI3 d g h + RI3 r g h := by
  rw [RI3_add_left hf ((hd.const_mul a).add hr) hg hh, RI3_add_left (hd.const_mul a) hr hg hh,
    RI3_const_mul_left hd hg hh a]
  ring

theorem RI3_pert_mid {f g d r h : ℝ → ℝ} (hf : IsLetter f) (hg : IsLetter g) (hd : IsLetter d)
    (hr : IsLetter r) (hh : IsLetter h) (a : ℝ) :
    RI3 f (fun y => g y + (a * d y + r y)) h = RI3 f g h + a * RI3 f d h + RI3 f r h := by
  rw [RI3_add_mid hf hg ((hd.const_mul a).add hr) hh, RI3_add_mid hf (hd.const_mul a) hr hh,
    RI3_const_mul_mid hf hd hh a]
  ring

theorem RI3_pert_right {f g h d r : ℝ → ℝ} (hf : IsLetter f) (hg : IsLetter g) (hh : IsLetter h)
    (hd : IsLetter d) (hr : IsLetter r) (a : ℝ) :
    RI3 f g (fun y => h y + (a * d y + r y)) = RI3 f g h + a * RI3 f g d + RI3 f g r := by
  rw [RI3_add_right hf hg hh ((hd.const_mul a).add hr), RI3_add_right hf hg (hd.const_mul a) hr,
    RI3_const_mul_right hf hg hd a]
  ring

/-! ### Differentiability from a quadratic bound -/

theorem hasDerivAt_of_sq_bound {f : ℝ → ℝ} {D t δ M : ℝ} (hδ : 0 < δ)
    (h : ∀ s, |s - t| < δ → |f s - f t - (s - t) * D| ≤ M * |s - t| ^ 2) : HasDerivAt f D t := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hM : 0 < |M| + 1 := by
    have := abs_nonneg M
    linarith
  have hr : 0 < min δ (c / (|M| + 1)) := lt_min hδ (div_pos hc hM)
  filter_upwards [Metric.ball_mem_nhds t hr] with s hs
  rw [Metric.mem_ball, Real.dist_eq] at hs
  have hs1 : |s - t| < δ := lt_of_lt_of_le hs (min_le_left _ _)
  have hs2 : |s - t| < c / (|M| + 1) := lt_of_lt_of_le hs (min_le_right _ _)
  have h3 : (|M| + 1) * |s - t| ≤ c := by
    have h31 := mul_lt_mul_of_pos_right hs2 hM
    have hM' : |M| + 1 ≠ 0 := hM.ne'
    have e : c / (|M| + 1) * (|M| + 1) = c := by
      field_simp
    rw [e] at h31
    linarith
  have h4 := h s hs1
  have hq : 0 ≤ |s - t| := abs_nonneg _
  have h5 : M * |s - t| ^ 2 ≤ (|M| + 1) * |s - t| * |s - t| := by
    have h51 : M ≤ |M| + 1 := by
      have := le_abs_self M
      linarith
    have h52 := mul_le_mul_of_nonneg_right h51 (mul_nonneg hq hq)
    calc M * |s - t| ^ 2 = M * (|s - t| * |s - t|) := by ring
      _ ≤ (|M| + 1) * (|s - t| * |s - t|) := h52
      _ = (|M| + 1) * |s - t| * |s - t| := by ring
  have h6 : (|M| + 1) * |s - t| * |s - t| ≤ c * |s - t| := mul_le_mul_of_nonneg_right h3 hq
  rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul]
  linarith

/-! ### Curves of letters and the Leibniz rule -/

/-- The curve `s ↦ F s` of letters is differentiable at `t` in size, with derivative `dF`. -/
def LD (t : ℝ) (F : ℝ → ℝ → ℝ) (dF : ℝ → ℝ) (κ : ℝ) (N : ℕ) : Prop :=
  ∃ δ E : ℝ, 0 < δ ∧ δ ≤ 1 ∧ LB (F t) E κ N ∧ LB dF E κ N ∧
    ∀ s : ℝ, |s - t| < δ → LB (fun y => F s y - F t y - (s - t) * dF y) (E * |s - t| ^ 2) κ N

theorem RI3_hasDerivAt {t κ : ℝ} {N : ℕ} {F G H : ℝ → ℝ → ℝ} {dF dG dH : ℝ → ℝ} (hF : LD t F dF κ N)
    (hG : LD t G dG κ N) (hH : LD t H dH κ N) :
    HasDerivAt (fun s => RI3 (F s) (G s) (H s)) (RI3 dF (G t) (H t) + RI3 (F t) dG (H t) + RI3 (F t) (G t) dH) t := by
  obtain ⟨δ1, E1, hδ1, hδ1', hF0, hdF0, hρF0⟩ := hF
  obtain ⟨δ2, E2, hδ2, -, hG0, hdG0, hρG0⟩ := hG
  obtain ⟨δ3, E3, hδ3, -, hH0, hdH0, hρH0⟩ := hH
  obtain ⟨C, hC, hB⟩ := RI3_le κ N
  have hE1 : 0 ≤ E1 := hF0.nonneg
  have hE2 : 0 ≤ E2 := hG0.nonneg
  have hE3 : 0 ≤ E3 := hH0.nonneg
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = E1 + E2 + E3 := ⟨_, rfl⟩
  have l1 : E1 ≤ E := by rw [hE]; linarith
  have l2 : E2 ≤ E := by rw [hE]; linarith
  have l3 : E3 ≤ E := by rw [hE]; linarith
  have hEn : 0 ≤ E := hE1.trans l1
  have hFt := hF0.mono l1
  have hdF := hdF0.mono l1
  have hGt := hG0.mono l2
  have hdG := hdG0.mono l2
  have hHt := hH0.mono l3
  have hdH := hdH0.mono l3
  refine hasDerivAt_of_sq_bound (δ := min δ1 (min δ2 δ3)) (M := 23 * (C * E * E * E))
    (lt_min hδ1 (lt_min hδ2 hδ3)) (fun s hs => ?_)
  have hs1 : |s - t| < δ1 := lt_of_lt_of_le hs (min_le_left _ _)
  have hs2 : |s - t| < δ2 := lt_of_lt_of_le hs ((min_le_right _ _).trans (min_le_left _ _))
  have hs3 : |s - t| < δ3 := lt_of_lt_of_le hs ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = |s - t| := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hq]; exact abs_nonneg _
  have hq1 : q ≤ 1 := by rw [hq]; linarith
  have hqq0 : 0 ≤ q ^ 2 := pow_nonneg hq0 2
  have hqq : q ^ 2 ≤ 1 := pow_le_one₀ hq0 hq1
  have hρF : LB (fun y => F s y - F t y - (s - t) * dF y) (E * q ^ 2) κ N := by
    rw [hq]
    exact (hρF0 s hs1).mono (mul_le_mul_of_nonneg_right l1 (pow_nonneg (abs_nonneg _) 2))
  have hρG : LB (fun y => G s y - G t y - (s - t) * dG y) (E * q ^ 2) κ N := by
    rw [hq]
    exact (hρG0 s hs2).mono (mul_le_mul_of_nonneg_right l2 (pow_nonneg (abs_nonneg _) 2))
  have hρH : LB (fun y => H s y - H t y - (s - t) * dH y) (E * q ^ 2) κ N := by
    rw [hq]
    exact (hρH0 s hs3).mono (mul_le_mul_of_nonneg_right l3 (pow_nonneg (abs_nonneg _) 2))
  have h3E : E + (|s - t| * E + E * q ^ 2) ≤ 3 * E := by
    have a1 : |s - t| * E ≤ E := by
      rw [← hq]
      exact mul_le_of_le_one_left hEn hq1
    have a2 : E * q ^ 2 ≤ E := mul_le_of_le_one_right hEn hqq
    linarith
  have hGs : LB (G s) (3 * E) κ N :=
    ((hGt.add ((hdG.const_mul (s - t)).add hρG)).congr (fun y _ => by ring)).mono h3E
  have hHs : LB (H s) (3 * E) κ N :=
    ((hHt.add ((hdH.const_mul (s - t)).add hρH)).congr (fun y _ => by ring)).mono h3E
  have lFt := hFt.isLetter
  have ldF := hdF.isLetter
  have lρF := hρF.isLetter
  have lGt := hGt.isLetter
  have ldG := hdG.isLetter
  have lρG := hρG.isLetter
  have lGs := hGs.isLetter
  have lHt := hHt.isLetter
  have ldH := hdH.isLetter
  have lρH := hρH.isLetter
  have lHs := hHs.isLetter
  have e1 : RI3 (F s) (G s) (H s) = RI3 (F t) (G s) (H s) + (s - t) * RI3 dF (G s) (H s) + RI3 (fun y => F s y - F t y - (s - t) * dF y) (G s) (H s) :=
    (RI3_congr (fun y _ => by ring) (fun _ _ => rfl) (fun _ _ => rfl)).trans
      (RI3_pert_left lFt ldF lρF lGs lHs (s - t))
  have e2 : RI3 (F t) (G s) (H s) = RI3 (F t) (G t) (H s) + (s - t) * RI3 (F t) dG (H s) + RI3 (F t) (fun y => G s y - G t y - (s - t) * dG y) (H s) :=
    (RI3_congr (fun _ _ => rfl) (fun y _ => by ring) (fun _ _ => rfl)).trans
      (RI3_pert_mid lFt lGt ldG lρG lHs (s - t))
  have e3 : RI3 (F t) (G t) (H s) = RI3 (F t) (G t) (H t) + (s - t) * RI3 (F t) (G t) dH + RI3 (F t) (G t) (fun y => H s y - H t y - (s - t) * dH y) :=
    (RI3_congr (fun _ _ => rfl) (fun _ _ => rfl) (fun y _ => by ring)).trans
      (RI3_pert_right lFt lGt lHt ldH lρH (s - t))
  have e4 : RI3 dF (G s) (H s) = RI3 dF (G t) (H s) + (s - t) * RI3 dF dG (H s) + RI3 dF (fun y => G s y - G t y - (s - t) * dG y) (H s) :=
    (RI3_congr (fun _ _ => rfl) (fun y _ => by ring) (fun _ _ => rfl)).trans
      (RI3_pert_mid ldF lGt ldG lρG lHs (s - t))
  have e5 : RI3 dF (G t) (H s) = RI3 dF (G t) (H t) + (s - t) * RI3 dF (G t) dH + RI3 dF (G t) (fun y => H s y - H t y - (s - t) * dH y) :=
    (RI3_congr (fun _ _ => rfl) (fun _ _ => rfl) (fun y _ => by ring)).trans
      (RI3_pert_right ldF lGt lHt ldH lρH (s - t))
  have e6 : RI3 (F t) dG (H s) = RI3 (F t) dG (H t) + (s - t) * RI3 (F t) dG dH + RI3 (F t) dG (fun y => H s y - H t y - (s - t) * dH y) :=
    (RI3_congr (fun _ _ => rfl) (fun _ _ => rfl) (fun y _ => by ring)).trans
      (RI3_pert_right lFt ldG lHt ldH lρH (s - t))
  have bY1 := hB _ _ _ _ _ _ hdF hdG hHs
  have bY2 := hB _ _ _ _ _ _ hdF hGt hdH
  have bY3 := hB _ _ _ _ _ _ hFt hdG hdH
  have bR1 := hB _ _ _ _ _ _ hρF hGs hHs
  have bR2 := hB _ _ _ _ _ _ hFt hρG hHs
  have bR3 := hB _ _ _ _ _ _ hFt hGt hρH
  have bR4 := hB _ _ _ _ _ _ hdF hρG hHs
  have bR5 := hB _ _ _ _ _ _ hdF hGt hρH
  have bR6 := hB _ _ _ _ _ _ hFt hdG hρH
  obtain ⟨y1, hy1⟩ : ∃ v : ℝ, v = RI3 dF dG (H s) := ⟨_, rfl⟩
  obtain ⟨y2, hy2⟩ : ∃ v : ℝ, v = RI3 dF (G t) dH := ⟨_, rfl⟩
  obtain ⟨y3, hy3⟩ : ∃ v : ℝ, v = RI3 (F t) dG dH := ⟨_, rfl⟩
  obtain ⟨r1, hr1⟩ : ∃ v : ℝ, v = RI3 (fun y => F s y - F t y - (s - t) * dF y) (G s) (H s) := ⟨_, rfl⟩
  obtain ⟨r2, hr2⟩ : ∃ v : ℝ, v = RI3 (F t) (fun y => G s y - G t y - (s - t) * dG y) (H s) := ⟨_, rfl⟩
  obtain ⟨r3, hr3⟩ : ∃ v : ℝ, v = RI3 (F t) (G t) (fun y => H s y - H t y - (s - t) * dH y) := ⟨_, rfl⟩
  obtain ⟨r4, hr4⟩ : ∃ v : ℝ, v = RI3 dF (fun y => G s y - G t y - (s - t) * dG y) (H s) := ⟨_, rfl⟩
  obtain ⟨r5, hr5⟩ : ∃ v : ℝ, v = RI3 dF (G t) (fun y => H s y - H t y - (s - t) * dH y) := ⟨_, rfl⟩
  obtain ⟨r6, hr6⟩ : ∃ v : ℝ, v = RI3 (F t) dG (fun y => H s y - H t y - (s - t) * dH y) := ⟨_, rfl⟩
  rw [← hy1] at bY1 e4
  rw [← hy2] at bY2 e5
  rw [← hy3] at bY3 e6
  rw [← hr1] at bR1 e1
  rw [← hr2] at bR2 e2
  rw [← hr3] at bR3 e3
  rw [← hr4] at bR4 e4
  rw [← hr5] at bR5 e5
  rw [← hr6] at bR6 e6
  have key : RI3 (F s) (G s) (H s) - RI3 (F t) (G t) (H t) - (s - t) * (RI3 dF (G t) (H t) + RI3 (F t) dG (H t) + RI3 (F t) (G t) dH)
      = (s - t) ^ 2 * (y1 + y2 + y3) + (s - t) * (r4 + r5 + r6) + (r1 + r2 + r3) := by
    linear_combination e1 + e2 + e3 + (s - t) * e4 + (s - t) * e5 + (s - t) * e6
  show |RI3 (F s) (G s) (H s) - RI3 (F t) (G t) (H t) - (s - t) * (RI3 dF (G t) (H t) + RI3 (F t) dG (H t) + RI3 (F t) (G t) dH)| ≤ 23 * (C * E * E * E) * |s - t| ^ 2
  rw [key, ← hq]
  have hBn : 0 ≤ C * E * E * E := mul_nonneg (mul_nonneg (mul_nonneg hC hEn) hEn) hEn
  have s1 : |y1 + y2 + y3| ≤ 5 * (C * E * E * E) := by
    obtain ⟨a1, a2⟩ := abs_le.mp bY1
    obtain ⟨b1, b2⟩ := abs_le.mp bY2
    obtain ⟨c1, c2⟩ := abs_le.mp bY3
    rw [abs_le]
    constructor <;> linarith
  have s2 : |r4 + r5 + r6| ≤ 5 * (C * E * E * E) * q ^ 2 := by
    obtain ⟨a1, a2⟩ := abs_le.mp bR4
    obtain ⟨b1, b2⟩ := abs_le.mp bR5
    obtain ⟨c1, c2⟩ := abs_le.mp bR6
    rw [abs_le]
    constructor <;> linarith
  have s3 : |r1 + r2 + r3| ≤ 13 * (C * E * E * E) * q ^ 2 := by
    obtain ⟨a1, a2⟩ := abs_le.mp bR1
    obtain ⟨b1, b2⟩ := abs_le.mp bR2
    obtain ⟨c1, c2⟩ := abs_le.mp bR3
    rw [abs_le]
    constructor <;> linarith
  have t1 : |(s - t) ^ 2 * (y1 + y2 + y3)| ≤ q ^ 2 * (5 * (C * E * E * E)) := by
    rw [abs_mul, abs_pow, ← hq]
    exact mul_le_mul_of_nonneg_left s1 hqq0
  have t2 : |(s - t) * (r4 + r5 + r6)| ≤ 1 * (5 * (C * E * E * E) * q ^ 2) := by
    rw [abs_mul, ← hq]
    exact mul_le_mul hq1 s2 (abs_nonneg _) zero_le_one
  have u1 := abs_add_le ((s - t) ^ 2 * (y1 + y2 + y3) + (s - t) * (r4 + r5 + r6)) (r1 + r2 + r3)
  have u2 := abs_add_le ((s - t) ^ 2 * (y1 + y2 + y3)) ((s - t) * (r4 + r5 + r6))
  linarith

end Tower.C6
