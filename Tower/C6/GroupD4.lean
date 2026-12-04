import Mathlib
import Tower.C6.GroupD3

/-!
# Wave C6-L135: the D4 group of `f_L`

`D₄ = lE₄(3t) - lE₄(0)` (the soft part of `lE₄(3t)`).  The four words of `f_L` with exactly one soft letter `D₄`
(shapes (H,D4,H), (H,H,D4)) form `GD4 t = 18432 [RI₃(lE₂@t, D₄, E) + RI₃(lE₂@t, E, D₄)]`, `E = lE₄@t - lE₄@2t` written out.
The shuffle gives (**`GD4_eq`**) `GD4 = 18432 [RI₁(D₄) (RI₂(lE₂,lE₄@t) - RI₂(lE₂,lE₄@2t)) - RI₃(D₄,lE₂,lE₄@t) + RI₃(D₄,lE₂,lE₄@2t)]`,
`soft_first_tendsto` expands the soft-first words (**`D4_word_tendsto`**), the `M*(D₄,1)` and `M*(D₄,0)` terms cancel, and
`M*(lE₄(1-ε), -3) = -C ε⁻⁴ + O(1)` (L127), so (**`tendsto_GD4`**) `GD4(1/3 - s) - E(s) → 0` with the explicit `E = ED4`.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

/-- The leading coefficient of `lE₂(x)` at `0`. -/
noncomputable def aE2 (x : ℝ) : ℝ := (-1) ^ (2 / 2) * (bernoulliFun 2 x / ((2 : ℕ) : ℝ))

/-- The soft letter `D₄ = lE₄(x) - lE₄(0)`. -/
noncomputable def D4f (x : ℝ) : ℝ → ℝ := fun y => lE 4 x y + (-1) * lE 4 0 y

noncomputable def a1D4 (u v : ℝ) : ℝ := aE2 u * (aE4 v / (((4 : ℕ) : ℝ) - 1)) / (((2 + (4 - 1) : ℕ) : ℝ) - 1)

noncomputable def a2D4 (u v : ℝ) : ℝ := aE2 u * czH (lE 4 v) (aE4 v) bE4 4 / (((2 : ℕ) : ℝ) - 1)

/-- The leading term of `M*(lE₄(1 - 3s), -3)`. -/
noncomputable def LeadD4 (s : ℝ) : ℝ :=
  -((-1) ^ (4 / 2) * (((3 + 4 - 1).factorial : ℝ) / (2 * π) ^ (3 + 4 - 1 + 1) * zr (3 + 4 - 1 + 1))
    * (3 * s) ^ (-((3 + 1 : ℕ) : ℤ)))

/-- The words of `f_L` with exactly one soft letter `D₄`. -/
noncomputable def GD4 (t : ℝ) : ℝ :=
  18432 * RI3 (lE 2 t) (D4f (3 * t)) (lE 4 t) - 18432 * RI3 (lE 2 t) (D4f (3 * t)) (lE 4 (2 * t))
  + 18432 * RI3 (lE 2 t) (lE 4 t) (D4f (3 * t)) - 18432 * RI3 (lE 2 t) (lE 4 (2 * t)) (D4f (3 * t))

/-- The explicit singular function. -/
noncomputable def ED4 (s : ℝ) : ℝ :=
  -18432 * (a1D4 (1 / 3 - s) (1 / 3 - s) - a1D4 (1 / 3 - s) (2 * (1 / 3 - s))) * LeadD4 s

theorem abs_lc_le_hT (k : ℕ) (x : ℝ) {y : ℝ} (hy : 0 < y) : |lc k x y| ≤ hT k 1 y := by
  have hs1 := summable_absTerm k hy
  have hb : ∀ p : ℕ × ℕ, ‖((p.2 : ℝ) + 1) ^ (k - 1) * Real.cos (2 * π * ((p.1 : ℝ) + 1) * x) * ew y p‖
      ≤ ((p.2 : ℝ) + 1) ^ (k - 1) * ew y p := by
    intro p
    rw [Real.norm_eq_abs]
    have h := abs_term_le (c := 1) (A := ((p.2 : ℝ) + 1) ^ (k - 1)) zero_le_one (by positivity)
      (Real.abs_cos_le_one (2 * π * ((p.1 : ℝ) + 1) * x)) (ew_pos y p).le
    calc |((p.2 : ℝ) + 1) ^ (k - 1) * Real.cos (2 * π * ((p.1 : ℝ) + 1) * x) * ew y p|
        = |1 * ((p.2 : ℝ) + 1) ^ (k - 1) * Real.cos (2 * π * ((p.1 : ℝ) + 1) * x) * ew y p| := by
          rw [one_mul]
      _ ≤ 1 * ((p.2 : ℝ) + 1) ^ (k - 1) * ew y p := h
      _ = ((p.2 : ℝ) + 1) ^ (k - 1) * ew y p := by ring
  have hsn : Summable fun p : ℕ × ℕ =>
      ‖((p.2 : ℝ) + 1) ^ (k - 1) * Real.cos (2 * π * ((p.1 : ℝ) + 1) * x) * ew y p‖ :=
    hs1.of_nonneg_of_le (fun p => norm_nonneg _) hb
  have e : hT k 1 y = ∑' p : ℕ × ℕ, ((p.2 : ℝ) + 1) ^ (k - 1) * ew y p := rfl
  unfold lc
  rw [← Real.norm_eq_abs, e]
  exact (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum hb hs1)

theorem D4f_eq (x y : ℝ) : D4f x y = -2 * lc 4 x y + 2 * lc 4 0 y := by
  unfold D4f lE
  ring

theorem isLetter_D4f {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : IsLetter (D4f x) :=
  (isLetter_lE (k := 4) (by norm_num) (⟨2, rfl⟩ : Even 4) hx0 hx1).add (isLetter_lE_four_zero.const_mul (-1))

theorem isPP_D4f {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    IsPP (D4f x) (Polynomial.C (aE4 x) * Polynomial.X ^ 4
      + Polynomial.C (-1) * (Polynomial.C (-1 / 120) * Polynomial.X ^ 4)) 0 := by
  have h := (isPP_lE (k := 4) (by norm_num) (⟨2, rfl⟩ : Even 4) hx0 hx1).add (isPP_lE_four_zero.const_mul (-1))
  have hB : Polynomial.C ((bernoulli 4 : ℝ) / ((4 : ℕ) : ℝ)) + Polynomial.C (-1) * Polynomial.C (-1 / 120)
      = (0 : Polynomial ℝ) := by
    rw [bernoulli_four_div, ← Polynomial.C_mul, ← Polynomial.C_add]
    norm_num
  rw [hB] at h
  exact h

theorem D4f_coeff (x : ℝ) :
    (Polynomial.C (aE4 x) * Polynomial.X ^ 4 + Polynomial.C (-1) * (Polynomial.C (-1 / 120) * Polynomial.X ^ 4)).coeff 0
      = 0 ∧ (Polynomial.C (aE4 x) * Polynomial.X ^ 4
        + Polynomial.C (-1) * (Polynomial.C (-1 / 120) * Polynomial.X ^ 4)).coeff 1 = 0 := by
  refine ⟨?_, ?_⟩ <;> simp [Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul]

/-- **The shuffle reduction of the D4 group.** -/
theorem GD4_eq {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    GD4 t = 18432 * (RI1 (D4f (3 * t)) * (RI2 (lE 2 t) (lE 4 t) - RI2 (lE 2 t) (lE 4 (2 * t)))
      - RI3 (D4f (3 * t)) (lE 2 t) (lE 4 t) + RI3 (D4f (3 * t)) (lE 2 t) (lE 4 (2 * t))) := by
  have hX := isLetter_D4f (x := 3 * t) (by linarith) (by linarith)
  have hE2 := isLetter_lE (k := 2) (by norm_num) (⟨1, rfl⟩ : Even 2) (x := t) ht0 (by linarith)
  have hE4 := isLetter_lE (k := 4) (by norm_num) (⟨2, rfl⟩ : Even 4) (x := t) ht0 (by linarith)
  have hE4' := isLetter_lE (k := 4) (by norm_num) (⟨2, rfl⟩ : Even 4) (x := 2 * t) (by linarith) (by linarith)
  have s1 := RI3_shuffle hX hE2 hE4
  have s2 := RI3_shuffle hX hE2 hE4'
  unfold GD4
  linear_combination (-18432) * s1 + 18432 * s2

/-! ### One soft-first word -/

theorem D4_word_tendsto {u v : ℝ → ℝ} {u0 v0 : ℝ} (hu : Tendsto u (𝓝[>] 0) (𝓝 u0))
    (hv : Tendsto v (𝓝[>] 0) (𝓝 v0))
    (hu1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), u s ∈ Icc (1 / 6 : ℝ) (5 / 6))
    (hv1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), v s ∈ Icc (1 / 6 : ℝ) (5 / 6))
    (hu0 : u0 ∈ Icc (1 / 6 : ℝ) (5 / 6)) (hv0 : v0 ∈ Icc (1 / 6 : ℝ) (5 / 6)) :
    Tendsto (fun s => RI3 (D4f (1 - 3 * s)) (lE 2 (u s)) (lE 4 (v s))
      - (a1D4 (u s) (v s) * Mstar (D4f (1 - 3 * s)) (1 - ((2 + (4 - 1) - 1 : ℕ) : ℤ))
        + a2D4 (u s) (v s) * Mstar (D4f (1 - 3 * s)) (1 - ((2 - 1 : ℕ) : ℤ))
        + RI2 (lE 2 (u s)) (lE 4 (v s)) * Mstar (D4f (1 - 3 * s)) (1 - ((0 : ℕ) : ℤ)))) (𝓝[>] 0) (𝓝 0) := by
  have hpi := Real.pi_pos
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo (0 : ℝ) (1 / 3) := Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨Fg, Fg0, Fglim, Fgc⟩ := fam_lE (k := 2) (by norm_num) (⟨1, rfl⟩ : Even 2) hu hu1 hu0
  obtain ⟨Fh, Fh0, Fhlim, Fhc⟩ := fam_lE (k := 4) (by norm_num) (⟨2, rfl⟩ : Even 4) hv hv1 hv0
  have hK2 : 0 ≤ KLet 2 (1 / 6) := Fg0.2.1
  have hK4 : 0 ≤ KLet 4 (1 / 6) := Fh0.2.1
  have hκ : 0 < π * (1 / 6) / 2 := by positivity
  have hR2 := tendsto_RI2_pair (by norm_num) (by norm_num) Fg Fh Fg0 Fh0 Fglim Fhlim Fgc tendsto_const_nhds Fhc
    tendsto_const_nhds
  set P4 : ℝ := ((4 + 1).factorial : ℝ) / (2 * π) ^ (4 + 1) * W2 (4 + 1) with hP4
  have hP40 : 0 ≤ P4 := by rw [hP4]; have := W2_nonneg (4 + 1); positivity
  have hL0 : 0 ≤ lcA 4 := lcA_nonneg 4
  set c4 : ℝ := RI1 (lE 4 0) - (2 : ℝ) / (2 * π) ^ 3 * zr 3 with hc4
  set Ca : ℝ := |aE2 u0| + |aE4 v0| + |(bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ)| + |bE4| + |c4|
    + |RI2 (lE 2 u0) (lE 4 v0)| + 1 with hCa
  have hCa0 : 0 ≤ Ca := by rw [hCa]; positivity
  have hb : ∀ᶠ s in 𝓝[>] (0 : ℝ), |aE2 (u s)| ≤ Ca ∧ |aE4 (v s)| ≤ Ca
      ∧ |(bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ)| ≤ Ca ∧ |bE4| ≤ Ca
      ∧ |czH (lE 4 (v s)) (aE4 (v s)) bE4 4| ≤ Ca ∧ |RI2 (lE 2 (u s)) (lE 4 (v s))| ≤ Ca := by
    filter_upwards [ev_abs_le_of_tendsto Fgc, ev_abs_le_of_tendsto Fhc, ev_abs_le_of_tendsto hR2, hv1]
      with s h1 h2 h3 hvs
    have a1 := abs_nonneg (aE2 u0)
    have a2 := abs_nonneg (aE4 v0)
    have a3 := abs_nonneg ((bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ))
    have a4 := abs_nonneg bE4
    have a5 := abs_nonneg c4
    have a6 := abs_nonneg (RI2 (lE 2 u0) (lE 4 v0))
    have e : czH (lE 4 (v s)) (aE4 (v s)) bE4 4 = c4 :=
      czH_lE4 (by linarith [hvs.1]) (by linarith [hvs.2])
    rw [e]
    have h1' : |aE2 (u s)| ≤ |aE2 u0| + 1 := h1
    have h2' : |aE4 (v s)| ≤ |aE4 v0| + 1 := h2
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hS := soft_first_tendsto (X := fun s => D4f (1 - 3 * s))
    (AX := fun s => Polynomial.C (aE4 (1 - 3 * s)) * Polynomial.X ^ 4
      + Polynomial.C (-1) * (Polynomial.C (-1 / 120) * Polynomial.X ^ 4))
    (g := fun s => lE 2 (u s)) (h := fun s => lE 4 (v s)) (ag := fun s => aE2 (u s))
    (bg := fun _ => (bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ))
    (ah := fun s => aE4 (v s)) (bh := fun _ => bE4) (k := 4 + 1) (kg := 2) (kh := 4)
    (CX := 4 * (P4 + lcA 4)) (c := π) (K := KLet 2 (1 / 6) + KLet 4 (1 / 6)) (κ := π * (1 / 6) / 2)
    (Ca := Ca) (by norm_num) (by norm_num) hpi (mul_nonneg (by norm_num) (add_nonneg hP40 hL0))
    (add_nonneg hK2 hK4) hκ hCa0
    (by
      filter_upwards [hev] with s hs
      exact isPP_D4f (by linarith [hs.2]) (by linarith [hs.1]))
    (Eventually.of_forall (fun s => D4f_coeff (1 - 3 * s)))
    (Eventually.of_forall (fun s y hy0 _ => by
      have h1 := abs_lc_le_hT 4 (1 - 3 * s) hy0
      have h2 := abs_lc_le_hT 4 0 hy0
      have h3 := hT_one_le_poly 4 (by norm_num) hy0
      rw [← hP4] at h3
      have hU : 0 ≤ y⁻¹ ^ (4 + 1) := pow_nonneg (inv_pos.mpr hy0).le _
      show |D4f (1 - 3 * s) y| ≤ 4 * (P4 + lcA 4) * y⁻¹ ^ (4 + 1)
      rw [D4f_eq]
      have h4 := abs_add_le (-2 * lc 4 (1 - 3 * s) y) (2 * lc 4 0 y)
      rw [abs_mul, abs_mul, show |(-2 : ℝ)| = 2 by norm_num, abs_two] at h4
      nlinarith))
    (Eventually.of_forall (fun s y hy => by
      have h1 := abs_lc_le 4 (1 - 3 * s) hy
      have h2 := abs_lc_le 4 0 hy
      have hE := (Real.exp_pos (-(π * y))).le
      show |D4f (1 - 3 * s) y| ≤ 4 * (P4 + lcA 4) * Real.exp (-(π * y))
      rw [D4f_eq]
      have h4 := abs_add_le (-2 * lc 4 (1 - 3 * s) y) (2 * lc 4 0 y)
      rw [abs_mul, abs_mul, show |(-2 : ℝ)| = 2 by norm_num, abs_two] at h4
      nlinarith))
    (fun y hy => by
      have hlin : Tendsto (fun s : ℝ => 1 - 3 * s) (𝓝 0) (𝓝 1) := by
        have h := (by fun_prop : Continuous fun s : ℝ => 1 - 3 * s).tendsto 0
        rwa [show (1 : ℝ) - 3 * 0 = 1 by norm_num] at h
      have hc := ((continuous_lE_x 4 (by norm_num) hy).tendsto 1).comp hlin
      have h := (hc.add_const ((-1) * lE 4 0 y)).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rw [lE_one_eq_zero, show lE 4 0 y + -1 * lE 4 0 y = 0 by ring] at h
      exact h)
    (by
      filter_upwards [Fg] with s hs
      exact hs.mono (le_add_of_nonneg_right hK4) hκ le_rfl)
    (by
      filter_upwards [Fh] with s hs
      exact hs.mono (le_add_of_nonneg_left hK2) hκ le_rfl)
    hb
  exact hS

/-! ### The group -/

theorem bernoulliFun_four_two_thirds : bernoulliFun 4 (2 * (1 / 3)) = bernoulliFun 4 (1 / 3) := by
  rw [bernoulliFun_four_poly, bernoulliFun_four_poly]
  norm_num

/-- **The D4 group at the cusp**: `GD4(1/3 - s) - E(s) → 0`. -/
theorem tendsto_GD4 : Tendsto (fun s => GD4 (1 / 3 - s) - ED4 s) (𝓝[>] 0) (𝓝 0) := by
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo (0 : ℝ) (1 / 18) := Ioo_mem_nhdsGT (by norm_num)
  have ht : Tendsto (fun s : ℝ => 1 / 3 - s) (𝓝[>] 0) (𝓝 (1 / 3)) := by
    have h := ((by fun_prop : Continuous fun s : ℝ => 1 / 3 - s).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [sub_zero] at h
  have h2t : Tendsto (fun s : ℝ => 2 * (1 / 3 - s)) (𝓝[>] 0) (𝓝 (2 * (1 / 3))) := by
    have h := ((by fun_prop : Continuous fun s : ℝ => 2 * (1 / 3 - s)).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [sub_zero] at h
  have ht1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), (1 / 3 - s) ∈ Icc (1 / 6 : ℝ) (5 / 6) := by
    filter_upwards [hev] with s hs
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have h2t1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), (2 * (1 / 3 - s)) ∈ Icc (1 / 6 : ℝ) (5 / 6) := by
    filter_upwards [hev] with s hs
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have ht0 : (1 / 3 : ℝ) ∈ Icc (1 / 6 : ℝ) (5 / 6) := ⟨by norm_num, by norm_num⟩
  have h2t0 : (2 * (1 / 3) : ℝ) ∈ Icc (1 / 6 : ℝ) (5 / 6) := ⟨by norm_num, by norm_num⟩
  have w1 := D4_word_tendsto ht ht ht1 ht1 ht0 ht0
  have w2 := D4_word_tendsto ht h2t ht1 h2t1 ht0 h2t0
  have hW := (w1.const_mul (-18432)).sub (w2.const_mul (-18432))
  rw [show (-18432 : ℝ) * 0 - -18432 * 0 = 0 by norm_num] at hW
  -- the leading Mellin term
  have h3 : Tendsto (fun s : ℝ => 3 * s) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h : Tendsto (fun s : ℝ => 3 * s) (𝓝 0) (𝓝 (3 * 0)) := (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul 3
      rw [mul_zero] at h
      exact h.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact Set.mem_Ioi.mpr (mul_pos (by norm_num) (show (0 : ℝ) < s from hs))
  have hM : Tendsto (fun s : ℝ => Mstar (lE 4 (1 - 3 * s)) (-((3 : ℕ) : ℤ))
      + (-1) ^ (4 / 2) * (((3 + 4 - 1).factorial : ℝ) / (2 * π) ^ (3 + 4 - 1 + 1) * zr (3 + 4 - 1 + 1))
        * (3 * s) ^ (-((3 + 1 : ℕ) : ℤ))) (𝓝[>] 0)
      (𝓝 (-((-1) ^ (4 / 2)) * (((3 + 4 - 1).factorial : ℝ) / (2 * π) ^ (3 + 4 - 1 + 1) * zr (3 + 4 - 1 + 1))
        * (2 * zr (3 + 1)))) :=
    (tendsto_Mstar_lE_soft (l := 4) (by norm_num) (⟨2, rfl⟩ : Even 4) (r := 3) (by norm_num)).comp h3
  -- M*(D₄, -3) - Lead converges
  have hMD : Tendsto (fun s => Mstar (D4f (1 - 3 * s)) (1 - ((2 + (4 - 1) - 1 : ℕ) : ℤ)) - LeadD4 s) (𝓝[>] 0)
      (𝓝 (-((-1) ^ (4 / 2)) * (((3 + 4 - 1).factorial : ℝ) / (2 * π) ^ (3 + 4 - 1 + 1) * zr (3 + 4 - 1 + 1))
        * (2 * zr (3 + 1)) + (-1) * Mstar (lE 4 0) (-((3 : ℕ) : ℤ)))) := by
    have e3 : (1 : ℤ) - ((2 + (4 - 1) - 1 : ℕ) : ℤ) = -((3 : ℕ) : ℤ) := by norm_num
    rw [e3]
    refine (hM.add_const ((-1) * Mstar (lE 4 0) (-((3 : ℕ) : ℤ)))).congr' ?_
    filter_upwards [hev] with s hs
    have hf := isPP_lE (k := 4) (by norm_num) (⟨2, rfl⟩ : Even 4) (x := 1 - 3 * s) (by linarith [hs.2])
      (by linarith [hs.1])
    have hD : Mstar (D4f (1 - 3 * s)) (-((3 : ℕ) : ℤ))
        = Mstar (lE 4 (1 - 3 * s)) (-((3 : ℕ) : ℤ)) + (-1) * Mstar (lE 4 0) (-((3 : ℕ) : ℤ)) := by
      unfold D4f
      rw [Mstar_add ⟨_, _, hf⟩ ⟨_, _, isPP_lE_four_zero.const_mul (-1)⟩,
        Mstar_const_mul ⟨_, _, isPP_lE_four_zero⟩]
    rw [hD]
    unfold LeadD4
    beta_reduce
    ring
  -- the coefficient difference tends to 0
  obtain ⟨-, -, -, E2c⟩ := fam_lE (k := 2) (by norm_num) (⟨1, rfl⟩ : Even 2) ht ht1 ht0
  obtain ⟨-, -, -, E4c⟩ := fam_lE (k := 4) (by norm_num) (⟨2, rfl⟩ : Even 4) ht ht1 ht0
  obtain ⟨-, -, -, E42c⟩ := fam_lE (k := 4) (by norm_num) (⟨2, rfl⟩ : Even 4) h2t h2t1 h2t0
  have hd := ((E2c.mul (E4c.div_const (((4 : ℕ) : ℝ) - 1))).div_const ((((2 + (4 - 1) : ℕ) : ℝ) - 1))).sub
    ((E2c.mul (E42c.div_const (((4 : ℕ) : ℝ) - 1))).div_const ((((2 + (4 - 1) : ℕ) : ℝ) - 1)))
  rw [bernoulliFun_four_two_thirds, sub_self] at hd
  have hA := (hd.mul hMD).const_mul (-18432)
  rw [zero_mul, mul_zero] at hA
  have hlim := hW.add hA
  rw [show (0 : ℝ) + 0 = 0 by norm_num] at hlim
  refine hlim.congr' ?_
  filter_upwards [hev] with s hs
  have hs0 : 0 < 1 / 3 - s := by linarith [hs.2]
  have hs1 : 1 / 3 - s < 1 / 3 := by linarith [hs.1]
  have eM0 : Mstar (D4f (1 - 3 * s)) (1 - ((0 : ℕ) : ℤ)) = RI1 (D4f (1 - 3 * s)) := by
    have hf := isPP_D4f (x := 1 - 3 * s) (by linarith [hs.2]) (by linarith [hs.1])
    obtain ⟨c0, c1⟩ := D4f_coeff (1 - 3 * s)
    rw [RI1_eq_Mstar hf c0 c1]
    norm_num
  have eA2 : a2D4 (1 / 3 - s) (1 / 3 - s) - a2D4 (1 / 3 - s) (2 * (1 / 3 - s)) = 0 := by
    unfold a2D4
    rw [czH_lE4 (v := 1 / 3 - s) hs0 (by linarith), czH_lE4 (v := 2 * (1 / 3 - s)) (by linarith) (by linarith)]
    ring
  rw [GD4_eq hs0 hs1]
  unfold ED4 a1D4 aE2 aE4
  rw [show (3 : ℝ) * (1 / 3 - s) = 1 - 3 * s by ring]
  beta_reduce
  linear_combination (18432 * (RI2 (lE 2 (1 / 3 - s)) (lE 4 (1 / 3 - s))
      - RI2 (lE 2 (1 / 3 - s)) (lE 4 (2 * (1 / 3 - s))))) * eM0
    + 18432 * Mstar (D4f (1 - 3 * s)) (1 - ((2 - 1 : ℕ) : ℤ)) * eA2

end Tower.C6
