import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Tower.C6.TwMax
import Tower.C6.Tw6Max
import Tower.RV5.Tw5Cas

/-!
# The Casoratian identity for five Bessel factors: the analytic core

The `k = 5` companion of `Tower/C6/Tw6Max.lean`, with the same proof.  No Bessel functions.  For two functions `A`,
`B` with

* `A`, `B` differentiable on `Re s > 0` and bounded on closed vertical strips there,
* the recurrence `∑ₗ Pₗ(s) M(s + 2l) = 0` of `Tw5Cas.lean` for `M = A` and `M = B`, on `Re s > 0`,
* the pole at `0`: `A(s) = Aᵣ(s) + 4! e^{κs}/s⁵`, `B(s) = Bᵣ(s) + 5! e^{κs}/s⁶` on `Re s > 0`, with `Aᵣ`, `Bᵣ`
  differentiable on `Re s > -2`,

(`T5Hyp`) it proves **`t5C_eq`**: `t5C A B s = -4!·5! ∑_{m ∈ ℤ} (s + 2m)⁻⁵` on `0 < Re s < 3/2`, and its value at `0`,
**`t5_quad_abstract`**: `120 Aᵣ(0) = 104 A(2)B(2) - 225 (A(4)B(2) + A(2)B(4))`.

What changes from six factors: the recurrence of an odd number of factors is self-adjoint (`Pₗ(s-2l) = Pₗ(-s)`), so
`Û = -s⁶ A`, `V̂ = -s⁶ B(-·)`, the Lagrange identity has a minus sign, and the constant term is a symmetric bilinear
form instead of a determinant.  The lattice sum `∑ (s+2m)⁻⁵` is the same one (`n = k - b - b′ = 4` in both cases), so
`t6Lat` and its lemmas are used from `Tw6Max.lean`; the strip `twStrip` is that of `TwMax.lean`.
-/

open Complex Set Filter Topology

namespace Tower.RV5

open Tower.C6

/-! ## Growth of the coefficients -/

lemma norm_poly4_le (a0 a1 a2 a3 a4 w : ℂ) (X : ℝ) (hX : 1 ≤ X) (hw : ‖w‖ ≤ X) :
    ‖a4 * w ^ 4 + a3 * w ^ 3 + a2 * w ^ 2 + a1 * w ^ 1 + a0 * w ^ 0‖
      ≤ (‖a4‖ + ‖a3‖ + ‖a2‖ + ‖a1‖ + ‖a0‖) * X ^ 4 := by
  have hm : ∀ (a : ℂ) (j : ℕ), j ≤ 4 → ‖a * w ^ j‖ ≤ ‖a‖ * X ^ 4 := by
    intro a j hj
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (norm_nonneg w) hw j).trans (pow_le_pow_right₀ hX hj)) (norm_nonneg a)
  have h4 := hm a4 4 le_rfl
  have h3 := hm a3 3 (by norm_num)
  have h2 := hm a2 2 (by norm_num)
  have h1 := hm a1 1 (by norm_num)
  have h0 := hm a0 0 (by norm_num)
  have t1 := norm_add_le (a4 * w ^ 4) (a3 * w ^ 3)
  have t2 := norm_add_le (a4 * w ^ 4 + a3 * w ^ 3) (a2 * w ^ 2)
  have t3 := norm_add_le (a4 * w ^ 4 + a3 * w ^ 3 + a2 * w ^ 2) (a1 * w ^ 1)
  have t4 := norm_add_le (a4 * w ^ 4 + a3 * w ^ 3 + a2 * w ^ 2 + a1 * w ^ 1) (a0 * w ^ 0)
  linarith

lemma t5P1_growth : ∃ c : ℝ, 0 ≤ c ∧ ∀ (w : ℂ) (X : ℝ), 1 ≤ X → ‖w‖ ≤ X →
    ‖t5P1 w‖ ≤ c * X ^ 4 := by
  refine ⟨‖(-35 : ℂ)‖ + ‖(-140 : ℂ)‖ + ‖(-252 : ℂ)‖ + ‖(-224 : ℂ)‖ + ‖(-80 : ℂ)‖,
    by positivity, fun w X hX hw => ?_⟩
  have e : t5P1 w = (-35) * w ^ 4 + (-140) * w ^ 3 + (-252) * w ^ 2 + (-224) * w ^ 1
      + (-80) * w ^ 0 := by
    simp only [t5P1]; ring
  rw [e]
  exact norm_poly4_le (-80) (-224) (-252) (-140) (-35) w X hX hw

lemma t5P2_growth : ∃ c : ℝ, 0 ≤ c ∧ ∀ (w : ℂ) (X : ℝ), 1 ≤ X → ‖w‖ ≤ X →
    ‖t5P2 w‖ ≤ c * X ^ 4 := by
  refine ⟨‖(0 : ℂ)‖ + ‖(0 : ℂ)‖ + ‖(259 : ℂ)‖ + ‖(1036 : ℂ)‖ + ‖(1140 : ℂ)‖,
    by positivity, fun w X hX hw => ?_⟩
  have e : t5P2 w = 0 * w ^ 4 + 0 * w ^ 3 + 259 * w ^ 2 + 1036 * w ^ 1 + 1140 * w ^ 0 := by
    simp only [t5P2]; ring
  rw [e]
  exact norm_poly4_le 1140 1036 259 0 0 w X hX hw

lemma t5P3_growth : ∃ c : ℝ, 0 ≤ c ∧ ∀ (w : ℂ) (X : ℝ), 1 ≤ X → ‖w‖ ≤ X →
    ‖t5P3 w‖ ≤ c * X ^ 4 := by
  refine ⟨‖(0 : ℂ)‖ + ‖(0 : ℂ)‖ + ‖(0 : ℂ)‖ + ‖(0 : ℂ)‖ + ‖(-225 : ℂ)‖,
    by positivity, fun w X hX hw => ?_⟩
  have e : t5P3 w = 0 * w ^ 4 + 0 * w ^ 3 + 0 * w ^ 2 + 0 * w ^ 1 + (-225) * w ^ 0 := by
    simp only [t5P3]; ring
  rw [e]
  exact norm_poly4_le (-225) 0 0 0 0 w X hX hw

/-- All three coefficients are `O(|Im w|⁴)` on a vertical strip. -/
lemma t5P_bound : ∃ c : ℝ, 0 ≤ c ∧ ∀ w : ℂ, |w.re| ≤ 26 → 1 ≤ |w.im| →
    ‖t5P1 w‖ ≤ c * |w.im| ^ 4 ∧ ‖t5P2 w‖ ≤ c * |w.im| ^ 4 ∧ ‖t5P3 w‖ ≤ c * |w.im| ^ 4 := by
  obtain ⟨c1, h10, h1⟩ := t5P1_growth
  obtain ⟨c2, h20, h2⟩ := t5P2_growth
  obtain ⟨c3, h30, h3⟩ := t5P3_growth
  refine ⟨(c1 + c2 + c3) * 27 ^ 4, by positivity, fun w hre him => ?_⟩
  have ht0 : 0 ≤ |w.im| := abs_nonneg _
  have hX : (1 : ℝ) ≤ 27 * |w.im| := by linarith
  have hw : ‖w‖ ≤ 27 * |w.im| := by
    have := Complex.norm_le_abs_re_add_abs_im w
    linarith
  have e : (27 * |w.im|) ^ 4 = 27 ^ 4 * |w.im| ^ 4 := by ring
  have hpow : (0 : ℝ) ≤ 27 ^ 4 * |w.im| ^ 4 := by positivity
  have b1 := h1 w _ hX hw
  have b2 := h2 w _ hX hw
  have b3 := h3 w _ hX hw
  rw [e] at b1 b2 b3
  have g1 : c1 * (27 ^ 4 * |w.im| ^ 4) ≤ (c1 + c2 + c3) * (27 ^ 4 * |w.im| ^ 4) :=
    mul_le_mul_of_nonneg_right (by linarith) hpow
  have g2 : c2 * (27 ^ 4 * |w.im| ^ 4) ≤ (c1 + c2 + c3) * (27 ^ 4 * |w.im| ^ 4) :=
    mul_le_mul_of_nonneg_right (by linarith) hpow
  have g3 : c3 * (27 ^ 4 * |w.im| ^ 4) ≤ (c1 + c2 + c3) * (27 ^ 4 * |w.im| ^ 4) :=
    mul_le_mul_of_nonneg_right (by linarith) hpow
  have e' : (c1 + c2 + c3) * 27 ^ 4 * |w.im| ^ 4 = (c1 + c2 + c3) * (27 ^ 4 * |w.im| ^ 4) := by
    ring
  rw [e']
  exact ⟨b1.trans g1, b2.trans g2, b3.trans g3⟩

/-! ## The recurrence gains two powers of decay -/

lemma t5_boot {M : ℂ → ℂ}
    (hrec : ∀ z : ℂ, 0 < z.re → t5Rec z (M z) (M (z + 2)) (M (z + 4)) (M (z + 6)) = 0)
    {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ w : ℂ, |w.re| ≤ 26 → 1 ≤ |w.im| →
      ‖t5P1 w‖ ≤ c * |w.im| ^ 4 ∧ ‖t5P2 w‖ ≤ c * |w.im| ^ 4 ∧ ‖t5P3 w‖ ≤ c * |w.im| ^ 4)
    {N : ℕ} {σ C : ℝ} (hσ : σ ≤ 26)
    (hM : ∀ w : ℂ, 1 ≤ w.re → w.re ≤ σ + 6 → 1 ≤ |w.im| → ‖M w‖ * |w.im| ^ N ≤ C) :
    ∀ z : ℂ, 1 ≤ z.re → z.re ≤ σ → 1 ≤ |z.im| → ‖M z‖ * |z.im| ^ (N + 2) ≤ 3 * c * C := by
  intro z hz1 hz2 ht
  have ht0 : 0 < |z.im| := by linarith
  obtain ⟨p1, p2, p3⟩ := hc z (by rw [abs_le]; constructor <;> linarith) ht
  have hw : ∀ k : ℂ, k.im = 0 → 1 ≤ (z + k).re → (z + k).re ≤ σ + 6 →
      ‖M (z + k)‖ * |z.im| ^ N ≤ C := by
    intro k hk h1 h2
    have him : (z + k).im = z.im := by simp [hk]
    have h := hM (z + k) h1 h2 (by rw [him]; exact ht)
    rw [him] at h
    exact h
  have r2 : (z + 2).re = z.re + 2 := by simp
  have r4 : (z + 4).re = z.re + 4 := by simp
  have r6 : (z + 6).re = z.re + 6 := by simp
  have m1 := hw 2 (by simp) (by rw [r2]; linarith) (by rw [r2]; linarith)
  have m2 := hw 4 (by simp) (by rw [r4]; linarith) (by rw [r4]; linarith)
  have m3 := hw 6 (by simp) (by rw [r6]; linarith) (by rw [r6]; linarith)
  have hz7 : z ^ 6 * M z = -(t5P1 z * M (z + 2) + t5P2 z * M (z + 4) + t5P3 z * M (z + 6)) := by
    have h := hrec z (by linarith)
    simp only [t5Rec, t5P0] at h
    linear_combination h
  have h1 : |z.im| ^ 6 * ‖M z‖ ≤ ‖t5P1 z‖ * ‖M (z + 2)‖ + ‖t5P2 z‖ * ‖M (z + 4)‖
      + ‖t5P3 z‖ * ‖M (z + 6)‖ := by
    calc |z.im| ^ 6 * ‖M z‖ ≤ ‖z‖ ^ 6 * ‖M z‖ :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ ht0.le (Complex.abs_im_le_norm z) 6) (norm_nonneg _)
      _ = ‖z ^ 6 * M z‖ := by rw [norm_mul, norm_pow]
      _ = ‖t5P1 z * M (z + 2) + t5P2 z * M (z + 4) + t5P3 z * M (z + 6)‖ := by rw [hz7, norm_neg]
      _ ≤ ‖t5P1 z * M (z + 2)‖ + ‖t5P2 z * M (z + 4)‖ + ‖t5P3 z * M (z + 6)‖ := norm_add₃_le
      _ = _ := by simp only [norm_mul]
  have hN : 0 ≤ |z.im| ^ N := by positivity
  have h5 : 0 < |z.im| ^ 4 := by positivity
  have q : ∀ (P m : ℝ), 0 ≤ m → P ≤ c * |z.im| ^ 4 → m * |z.im| ^ N ≤ C →
      P * m * |z.im| ^ N ≤ c * C * |z.im| ^ 4 := by
    intro P m hm hP hmC
    have hmN : 0 ≤ m * |z.im| ^ N := mul_nonneg hm hN
    calc P * m * |z.im| ^ N = P * (m * |z.im| ^ N) := by ring
      _ ≤ (c * |z.im| ^ 4) * (m * |z.im| ^ N) := mul_le_mul_of_nonneg_right hP hmN
      _ ≤ (c * |z.im| ^ 4) * C := mul_le_mul_of_nonneg_left hmC (mul_nonneg hc0 h5.le)
      _ = c * C * |z.im| ^ 4 := by ring
  have q1 := q _ _ (norm_nonneg (M (z + 2))) p1 m1
  have q2 := q _ _ (norm_nonneg (M (z + 4))) p2 m2
  have q3 := q _ _ (norm_nonneg (M (z + 6))) p3 m3
  have h2 : ‖M z‖ * |z.im| ^ (N + 2) * |z.im| ^ 4 ≤ 3 * c * C * |z.im| ^ 4 := by
    calc ‖M z‖ * |z.im| ^ (N + 2) * |z.im| ^ 4 = (|z.im| ^ 6 * ‖M z‖) * |z.im| ^ N := by ring
      _ ≤ (‖t5P1 z‖ * ‖M (z + 2)‖ + ‖t5P2 z‖ * ‖M (z + 4)‖ + ‖t5P3 z‖ * ‖M (z + 6)‖)
            * |z.im| ^ N := mul_le_mul_of_nonneg_right h1 hN
      _ = ‖t5P1 z‖ * ‖M (z + 2)‖ * |z.im| ^ N + ‖t5P2 z‖ * ‖M (z + 4)‖ * |z.im| ^ N
            + ‖t5P3 z‖ * ‖M (z + 6)‖ * |z.im| ^ N := by ring
      _ ≤ c * C * |z.im| ^ 4 + c * C * |z.im| ^ 4 + c * C * |z.im| ^ 4 := by linarith
      _ = 3 * c * C * |z.im| ^ 4 := by ring
  exact le_of_mul_le_mul_right h2 h5

/-! ## The hypotheses and the functions -/

/-- The hypotheses of the abstract theorem for five factors: `A` with a pole `4!/s⁵`, `B` with a pole `5!/s⁶`. -/
structure T5Hyp (A B Ar Br : ℂ → ℂ) (κ : ℂ) : Prop where
  diffA : DifferentiableOn ℂ A {s | 0 < s.re}
  diffB : DifferentiableOn ℂ B {s | 0 < s.re}
  bddA : ∀ σ₁ σ₂ : ℝ, 0 < σ₁ → ∃ C : ℝ, ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ → ‖A s‖ ≤ C
  bddB : ∀ σ₁ σ₂ : ℝ, 0 < σ₁ → ∃ C : ℝ, ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ → ‖B s‖ ≤ C
  recA : ∀ s : ℂ, 0 < s.re → t5Rec s (A s) (A (s + 2)) (A (s + 4)) (A (s + 6)) = 0
  recB : ∀ s : ℂ, 0 < s.re → t5Rec s (B s) (B (s + 2)) (B (s + 4)) (B (s + 6)) = 0
  diffAr : DifferentiableOn ℂ Ar {s | -2 < s.re}
  diffBr : DifferentiableOn ℂ Br {s | -2 < s.re}
  poleA : ∀ s : ℂ, 0 < s.re → A s = Ar s + 24 * Complex.exp (κ * s) / s ^ 5
  poleB : ∀ s : ℂ, 0 < s.re → B s = Br s + 120 * Complex.exp (κ * s) / s ^ 6

/-- `Û(s) = ∑_{l ≥ 1} Pₗ(s) A(s + 2l)`. -/
noncomputable def t5U (A : ℂ → ℂ) (s : ℂ) : ℂ := t5Uhat s (A (s + 2)) (A (s + 4)) (A (s + 6))

/-- `V̂(s) = ∑_{l ≥ 1} Pₗ(s - 2l) B(2l - s)`. -/
noncomputable def t5V (B : ℂ → ℂ) (s : ℂ) : ℂ := t5Vhat s (B (-s + 2)) (B (-s + 4)) (B (-s + 6))

/-- The part of the Casoratian without `A(s)`. -/
noncomputable def t5Cr (A B : ℂ → ℂ) (s : ℂ) : ℂ :=
  t5CasReg s (A (s + 2)) (A (s + 4)) (B (-s + 2)) (B (-s + 4))

/-- The Casoratian, where every argument is in the right half-plane. -/
noncomputable def t5C (A B : ℂ → ℂ) (s : ℂ) : ℂ :=
  t5Cas s (A s) (A (s + 2)) (A (s + 4)) (B (-s + 2)) (B (-s + 4)) (B (-s + 6))

/-- The regular part of `-Û V̂ / s⁶`, as a function of the values `ar = Aᵣ(s)`, `br = Bᵣ(-s)`. -/
noncomputable def t5Hval (κ s ar br : ℂ) : ℂ :=
  -(24 * s * Complex.exp (κ * s) * br) - 120 * Complex.exp (-(κ * s)) * ar - s ^ 6 * ar * br

/-- The regular part of `-Û V̂ / s⁶`. -/
noncomputable def t5H (Ar Br : ℂ → ℂ) (κ s : ℂ) : ℂ := t5Hval κ s (Ar s) (Br (-s))

/-- The difference of the two sides of the Casoratian identity, continued to the strip. -/
noncomputable def t5G (A B Ar Br : ℂ → ℂ) (κ s : ℂ) : ℂ :=
  t5Cr A B s + t5H Ar Br κ s + 2880 * t6Lat s

/-! ## Differentiability -/

lemma differentiableOn_t5Uhat_comp {S : Set ℂ} {a1 a2 a3 : ℂ → ℂ}
    (h1 : DifferentiableOn ℂ a1 S) (h2 : DifferentiableOn ℂ a2 S) (h3 : DifferentiableOn ℂ a3 S) :
    DifferentiableOn ℂ (fun s => t5Uhat s (a1 s) (a2 s) (a3 s)) S := by
  simp only [t5Uhat, t5P1, t5P2, t5P3]
  fun_prop

lemma differentiableOn_t5Vhat_comp {S : Set ℂ} {b1 b2 b3 : ℂ → ℂ}
    (h1 : DifferentiableOn ℂ b1 S) (h2 : DifferentiableOn ℂ b2 S) (h3 : DifferentiableOn ℂ b3 S) :
    DifferentiableOn ℂ (fun s => t5Vhat s (b1 s) (b2 s) (b3 s)) S := by
  simp only [t5Vhat, t5P1, t5P2, t5P3]
  fun_prop

lemma differentiableOn_t5CasReg_comp {S : Set ℂ} {a1 a2 b1 b2 : ℂ → ℂ}
    (h1 : DifferentiableOn ℂ a1 S) (h2 : DifferentiableOn ℂ a2 S)
    (k1 : DifferentiableOn ℂ b1 S) (k2 : DifferentiableOn ℂ b2 S) :
    DifferentiableOn ℂ (fun s => t5CasReg s (a1 s) (a2 s) (b1 s) (b2 s)) S := by
  simp only [t5CasReg, t5P2, t5P3]
  fun_prop

lemma differentiableOn_t5Hval_comp {S : Set ℂ} {ar br : ℂ → ℂ} (κ : ℂ)
    (h1 : DifferentiableOn ℂ ar S) (h2 : DifferentiableOn ℂ br S) :
    DifferentiableOn ℂ (fun s => t5Hval κ s (ar s) (br s)) S := by
  simp only [t5Hval]
  fun_prop

section core

variable {A B Ar Br : ℂ → ℂ} {κ : ℂ}

lemma T5Hyp.shiftA (h : T5Hyp A B Ar Br κ) (c : ℂ) (hc : 2 ≤ c.re) :
    DifferentiableOn ℂ (fun s => A (s + c)) twStrip :=
  diffOn_shift h.diffA c (fun s hs => by
    have h1 : (s + c).re = s.re + c.re := by simp
    rw [h1]; linarith [hs.1])

lemma T5Hyp.shiftB (h : T5Hyp A B Ar Br κ) (c : ℂ) (hc : 2 ≤ c.re) :
    DifferentiableOn ℂ (fun s => B (-s + c)) twStrip :=
  diffOn_neg_shift h.diffB c (fun s hs => by
    have h1 : (-s + c).re = -s.re + c.re := by simp
    rw [h1]; linarith [hs.2])

lemma T5Hyp.diffAr' (h : T5Hyp A B Ar Br κ) : DifferentiableOn ℂ Ar twStrip :=
  h.diffAr.mono (fun s hs => by
    have := hs.1
    show -2 < s.re
    linarith)

lemma T5Hyp.diffBr' (h : T5Hyp A B Ar Br κ) : DifferentiableOn ℂ (fun s => Br (-s)) twStrip :=
  h.diffBr.fun_comp (by fun_prop) (fun s hs => by
    have := hs.2
    show -2 < (-s).re
    simp only [Complex.neg_re]
    linarith)

lemma differentiableOn_t5U (h : T5Hyp A B Ar Br κ) : DifferentiableOn ℂ (t5U A) twStrip :=
  differentiableOn_t5Uhat_comp (h.shiftA 2 (by norm_num)) (h.shiftA 4 (by norm_num))
    (h.shiftA 6 (by norm_num))

lemma differentiableOn_t5V (h : T5Hyp A B Ar Br κ) : DifferentiableOn ℂ (t5V B) twStrip :=
  differentiableOn_t5Vhat_comp (h.shiftB 2 (by norm_num)) (h.shiftB 4 (by norm_num))
    (h.shiftB 6 (by norm_num))

lemma differentiableOn_t5Cr (h : T5Hyp A B Ar Br κ) : DifferentiableOn ℂ (t5Cr A B) twStrip :=
  differentiableOn_t5CasReg_comp (h.shiftA 2 (by norm_num)) (h.shiftA 4 (by norm_num))
    (h.shiftB 2 (by norm_num)) (h.shiftB 4 (by norm_num))

lemma differentiableOn_t5H (h : T5Hyp A B Ar Br κ) :
    DifferentiableOn ℂ (t5H Ar Br κ) twStrip :=
  differentiableOn_t5Hval_comp κ h.diffAr' h.diffBr'

lemma differentiableOn_t5G (h : T5Hyp A B Ar Br κ) :
    DifferentiableOn ℂ (t5G A B Ar Br κ) twStrip :=
  ((differentiableOn_t5Cr h).fun_add (differentiableOn_t5H h)).fun_add
    (differentiableOn_t6Lat.const_mul 2880)

/-! ## Continuation: the identity theorem -/

lemma t5U_eq (h : T5Hyp A B Ar Br κ) {s : ℂ} (hs : s ∈ twStrip) :
    t5U A s = -(s ^ 6 * Ar s) - 24 * s * Complex.exp (κ * s) := by
  have hf : AnalyticOnNhd ℂ (t5U A) twStrip :=
    (differentiableOn_t5U h).analyticOnNhd isOpen_twStrip
  have hgd : DifferentiableOn ℂ (fun s => -(s ^ 6 * Ar s) - 24 * s * Complex.exp (κ * s))
      twStrip := by
    have := h.diffAr'
    fun_prop
  have hg := hgd.analyticOnNhd isOpen_twStrip
  refine hf.eqOn_of_preconnected_of_eventuallyEq hg isPreconnected_twStrip one_mem_twStrip ?_ hs
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  filter_upwards [hopen.mem_nhds (show (0 : ℝ) < (1 : ℂ).re by simp)] with z hz
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp at hz
  have hr := h.recA z hz
  have hp := h.poleA z hz
  have e : z ^ 6 / z ^ 5 = z := by
    rw [div_eq_iff (pow_ne_zero 5 hz0)]; ring
  show t5U A z = -(z ^ 6 * Ar z) - 24 * z * Complex.exp (κ * z)
  rw [t5U, t5Uhat_eq z (A z), hr, hp]
  linear_combination (-24 * Complex.exp (κ * z)) * e

lemma t5V_eq (h : T5Hyp A B Ar Br κ) {s : ℂ} (hs : s ∈ twStrip) :
    t5V B s = -(s ^ 6 * Br (-s)) - 120 * Complex.exp (-(κ * s)) := by
  have hf : AnalyticOnNhd ℂ (t5V B) twStrip :=
    (differentiableOn_t5V h).analyticOnNhd isOpen_twStrip
  have hgd : DifferentiableOn ℂ (fun s => -(s ^ 6 * Br (-s)) - 120 * Complex.exp (-(κ * s)))
      twStrip := by
    have h1 := h.diffBr'
    have h3 : DifferentiableOn ℂ (fun s : ℂ => s ^ 6) twStrip := by fun_prop
    have h4 : DifferentiableOn ℂ (fun s : ℂ => 120 * Complex.exp (-(κ * s))) twStrip := by
      fun_prop
    exact ((h3.fun_mul h1).fun_neg).fun_sub h4
  have hg := hgd.analyticOnNhd isOpen_twStrip
  refine hf.eqOn_of_preconnected_of_eventuallyEq hg isPreconnected_twStrip neg_one_mem_twStrip ?_ hs
  have hopen : IsOpen {z : ℂ | z.re < 0} := isOpen_lt Complex.continuous_re continuous_const
  filter_upwards [hopen.mem_nhds (show (-1 : ℂ).re < (0 : ℝ) by simp)] with z hz
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp at hz
  have hz' : 0 < (-z).re := by
    simp only [Complex.neg_re]
    exact neg_pos.mpr hz
  have hr := h.recB (-z) hz'
  have hp := h.poleB (-z) hz'
  have e6 : (-z) ^ 6 = z ^ 6 := by ring
  have e : z ^ 6 / z ^ 6 = 1 := div_self (pow_ne_zero 6 hz0)
  have eκ : κ * -z = -(κ * z) := mul_neg κ z
  show t5V B z = -(z ^ 6 * Br (-z)) - 120 * Complex.exp (-(κ * z))
  rw [t5V, t5Vhat_eq z (B (-z)), hr, hp, e6, eκ]
  linear_combination (-120 * Complex.exp (-(κ * z))) * e

/-- `Û V̂ = 4!·5! s - s⁶ H`: the exponentials cancel. -/
lemma t5U_mul_t5V (h : T5Hyp A B Ar Br κ) {s : ℂ} (hs : s ∈ twStrip) :
    t5U A s * t5V B s = 2880 * s - s ^ 6 * t5H Ar Br κ s := by
  rw [t5U_eq h hs, t5V_eq h hs, t5H, t5Hval]
  have he : Complex.exp (κ * s) * Complex.exp (-(κ * s)) = 1 := by
    rw [← Complex.exp_add]; simp
  linear_combination (2880 * s) * he

/-! ## The two halves of the strip and the period -/

lemma t5G_right (h : T5Hyp A B Ar Br κ) {s : ℂ} (hs : s ∈ twStrip) (hs0 : 0 < s.re) :
    t5Cr A B s + t5H Ar Br κ s = t5C A B s + 2880 / s ^ 5 := by
  have hs' : s ≠ 0 := by
    rintro rfl
    simp at hs0
  have h1 := t5Cas_right s (A s) (A (s + 2)) (A (s + 4)) (A (s + 6)) (B (-s + 2))
    (B (-s + 4)) (B (-s + 6)) (h.recA s hs0)
  have h2 := t5U_mul_t5V h hs
  simp only [t5U, t5V] at h2
  rw [h2] at h1
  have key : t5Cr A B s + t5H Ar Br κ s - t5C A B s = 2880 / s ^ 5 := by
    rw [eq_div_iff (pow_ne_zero 5 hs')]
    have h3 : s * ((t5Cr A B s + t5H Ar Br κ s - t5C A B s) * s ^ 5) = s * 2880 := by
      simp only [t5C, t5Cr]
      linear_combination (-1 : ℂ) * h1
    exact mul_left_cancel₀ hs' h3
  linear_combination key

lemma t5C_shift (A B : ℂ → ℂ) (s : ℂ) :
    t5C A B (s + 2) = t5Cas (s + 2) (A (s + 2)) (A (s + 4)) (A (s + 6)) (B (-s))
      (B (-s + 2)) (B (-s + 4)) := by
  simp only [t5C]
  rw [show s + 2 + 2 = s + 4 by ring, show s + 2 + 4 = s + 6 by ring,
    show -(s + 2) + 2 = -s by ring, show -(s + 2) + 4 = -s + 2 by ring,
    show -(s + 2) + 6 = -s + 4 by ring]

lemma t5G_left (h : T5Hyp A B Ar Br κ) {s : ℂ} (hs : s ∈ twStrip) (hs0 : s.re < 0) :
    t5Cr A B s + t5H Ar Br κ s = t5C A B (s + 2) + 2880 / s ^ 5 := by
  have hs' : s ≠ 0 := by
    rintro rfl
    simp at hs0
  have hneg : 0 < (-s).re := by
    simp only [Complex.neg_re]
    exact neg_pos.mpr hs0
  have h1 := t5Cas_left s (A (s + 2)) (A (s + 4)) (A (s + 6)) (B (-s)) (B (-s + 2))
    (B (-s + 4)) (B (-s + 6)) (h.recB (-s) hneg)
  have h2 := t5U_mul_t5V h hs
  simp only [t5U, t5V] at h2
  rw [h2] at h1
  have key : t5Cr A B s + t5H Ar Br κ s - t5C A B (s + 2) = 2880 / s ^ 5 := by
    rw [eq_div_iff (pow_ne_zero 5 hs')]
    have h3 : s * ((t5Cr A B s + t5H Ar Br κ s - t5C A B (s + 2)) * s ^ 5)
        = s * 2880 := by
      rw [t5C_shift]
      simp only [t5Cr]
      linear_combination (-1 : ℂ) * h1
    exact mul_left_cancel₀ hs' h3
  linear_combination key

/-- The function `t5G` has period `2`. -/
lemma t5G_periodic (h : T5Hyp A B Ar Br κ) {s : ℂ} (hs1 : -(3 / 2 : ℝ) < s.re)
    (hs2 : s.re < -(1 / 2 : ℝ)) : t5G A B Ar Br κ (s + 2) = t5G A B Ar Br κ s := by
  have hs : s ∈ twStrip := ⟨hs1, by linarith⟩
  have hre : (s + 2).re = s.re + 2 := by simp
  have hs' : s + 2 ∈ twStrip := ⟨by rw [hre]; linarith, by rw [hre]; linarith⟩
  have hR := t5G_right h hs' (by rw [hre]; linarith)
  have hL := t5G_left h hs (by linarith)
  have hlat := t6Lat_shift hs hs'
  simp only [t5G]
  rw [hR, hL]
  linear_combination (2880 : ℂ) * hlat

/-! ## Decay -/

lemma t5G_decay (h : T5Hyp A B Ar Br κ) :
    ∃ K : ℝ, ∀ s : ℂ, |s.re| ≤ 1 → 1 ≤ |s.im| → ‖t5G A B Ar Br κ s‖ * |s.im| ≤ K := by
  obtain ⟨c, hc0, hc⟩ := t5P_bound
  obtain ⟨CA0, hCA0⟩ := h.bddA 1 19 one_pos
  obtain ⟨CB0, hCB0⟩ := h.bddB 1 19 one_pos
  obtain ⟨CF, hCF⟩ := t6Lat_decay
  have hA2 := t5_boot h.recA hc0 hc (N := 0) (σ := 13) (C := CA0) (by norm_num)
    (fun w h1 h2 _ => by simpa using hCA0 w h1 (by linarith))
  have hA4 := t5_boot h.recA hc0 hc (N := 2) (σ := 7) (C := 3 * c * CA0) (by norm_num)
    (fun w h1 h2 h3 => hA2 w h1 (by linarith) h3)
  have hB2 := t5_boot h.recB hc0 hc (N := 0) (σ := 13) (C := CB0) (by norm_num)
    (fun w h1 h2 _ => by simpa using hCB0 w h1 (by linarith))
  have hB4 := t5_boot h.recB hc0 hc (N := 2) (σ := 7) (C := 3 * c * CB0) (by norm_num)
    (fun w h1 h2 h3 => hB2 w h1 (by linarith) h3)
  set CA : ℝ := 3 * c * (3 * c * CA0) with hCA
  set CB : ℝ := 3 * c * (3 * c * CB0) with hCB
  refine ⟨3 * (c * CA * CB) + 9 * (c * CA) * (c * CB) + 2880 * CF, fun s hre him => ?_⟩
  have hs := mem_twStrip_of_abs_re_le hre
  have hre' := abs_le.mp hre
  have ht0 : 0 < |s.im| := by linarith
  have hs0 : s ≠ 0 := by
    rintro rfl
    norm_num at him
  have hsn : ‖s‖ ≠ 0 := norm_ne_zero_iff.mpr hs0
  have hA : ∀ k : ℂ, k.im = 0 → 2 ≤ k.re → k.re ≤ 6 → ‖A (s + k)‖ * |s.im| ^ 4 ≤ CA := by
    intro k hk h1 h2
    have hre2 : (s + k).re = s.re + k.re := by simp
    have him2 : (s + k).im = s.im := by simp [hk]
    have := hA4 (s + k) (by rw [hre2]; linarith [hre'.1]) (by rw [hre2]; linarith [hre'.2])
      (by rw [him2]; exact him)
    rw [him2] at this
    exact this
  have hB : ∀ k : ℂ, k.im = 0 → 2 ≤ k.re → k.re ≤ 6 → ‖B (-s + k)‖ * |s.im| ^ 4 ≤ CB := by
    intro k hk h1 h2
    have hre2 : (-s + k).re = -s.re + k.re := by simp
    have him2 : |(-s + k).im| = |s.im| := by simp [hk]
    have := hB4 (-s + k) (by rw [hre2]; linarith [hre'.2]) (by rw [hre2]; linarith [hre'.1])
      (by rw [him2]; exact him)
    rw [him2] at this
    exact this
  have a1 := hA 2 (by norm_num) (by norm_num) (by norm_num)
  have a2 := hA 4 (by norm_num) (by norm_num) (by norm_num)
  have a3 := hA 6 (by norm_num) (by norm_num) (by norm_num)
  have b1 := hB 2 (by norm_num) (by norm_num) (by norm_num)
  have b2 := hB 4 (by norm_num) (by norm_num) (by norm_num)
  have b3 := hB 6 (by norm_num) (by norm_num) (by norm_num)
  have hP : ∀ k : ℂ, k.im = 0 → 0 ≤ k.re → k.re ≤ 6 →
      ‖t5P1 (s - k)‖ ≤ c * |s.im| ^ 4 ∧ ‖t5P2 (s - k)‖ ≤ c * |s.im| ^ 4 ∧
      ‖t5P3 (s - k)‖ ≤ c * |s.im| ^ 4 := by
    intro k hk h1 h2
    have hre2 : (s - k).re = s.re - k.re := by simp
    have him2 : (s - k).im = s.im := by simp [hk]
    have := hc (s - k) (by rw [hre2, abs_le]; constructor <;> linarith [hre'.1, hre'.2])
      (by rw [him2]; exact him)
    rw [him2] at this
    exact this
  have hP0 := hP 0 (by norm_num) (by norm_num) (by norm_num)
  rw [sub_zero] at hP0
  obtain ⟨p10, p20, p30⟩ := hP0
  obtain ⟨p12, p22, p32⟩ := hP 2 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨p14, p24, p34⟩ := hP 4 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨p16, p26, p36⟩ := hP 6 (by norm_num) (by norm_num) (by norm_num)
  have hCA0' : 0 ≤ CA := le_trans (by positivity) a1
  have hCB0' : 0 ≤ CB := le_trans (by positivity) b1
  have t4 : 0 ≤ |s.im| ^ 4 := by positivity
  have hle4 : |s.im| ≤ |s.im| ^ 4 := le_self_pow₀ him (by norm_num)
  have q3 : ∀ (P a b : ℂ), ‖P‖ ≤ c * |s.im| ^ 4 → ‖a‖ * |s.im| ^ 4 ≤ CA →
      ‖b‖ * |s.im| ^ 4 ≤ CB → ‖P * a * b‖ * |s.im| ≤ c * CA * CB := by
    intro P a b hP ha hb
    have h1 : ‖P * a * b‖ * |s.im| ^ 4 * |s.im| ^ 4
        = ‖P‖ * (‖a‖ * |s.im| ^ 4) * (‖b‖ * |s.im| ^ 4) := by
      rw [norm_mul, norm_mul]; ring
    have h2 : ‖P‖ * (‖a‖ * |s.im| ^ 4) * (‖b‖ * |s.im| ^ 4) ≤ (c * |s.im| ^ 4) * CA * CB :=
      mul_le_mul (mul_le_mul hP ha (by positivity) (mul_nonneg hc0 t4)) hb (by positivity)
        (mul_nonneg (mul_nonneg hc0 t4) hCA0')
    have h3 : ‖P * a * b‖ * |s.im| ^ 4 * |s.im| ^ 4 ≤ c * CA * CB * |s.im| ^ 4 := by
      rw [h1]; linarith
    have h4 : ‖P * a * b‖ * |s.im| ^ 4 ≤ c * CA * CB :=
      le_of_mul_le_mul_right h3 (pow_pos ht0 4)
    exact (mul_le_mul_of_nonneg_left hle4 (norm_nonneg _)).trans h4
  have q2 : ∀ (P a : ℂ) (D : ℝ), ‖P‖ ≤ c * |s.im| ^ 4 → ‖a‖ * |s.im| ^ 4 ≤ D →
      ‖P * a‖ * |s.im| ^ 4 ≤ c * D * |s.im| ^ 4 := by
    intro P a D hP ha
    calc ‖P * a‖ * |s.im| ^ 4 = ‖P‖ * (‖a‖ * |s.im| ^ 4) := by rw [norm_mul]; ring
      _ ≤ (c * |s.im| ^ 4) * D := mul_le_mul hP ha (by positivity) (mul_nonneg hc0 t4)
      _ = c * D * |s.im| ^ 4 := by ring
  have hCr : ‖t5Cr A B s‖ * |s.im| ≤ 3 * (c * CA * CB) := by
    have e : t5Cr A B s = t5P2 (s - 2) * A (s + 2) * B (-s + 2)
        + t5P3 (s - 2) * A (s + 4) * B (-s + 2) + t5P3 (s - 4) * A (s + 2) * B (-s + 4) := by
      simp only [t5Cr, t5CasReg]
    have n1 := q3 _ _ _ p22 a1 b1
    have n2 := q3 _ _ _ p32 a2 b1
    have n3 := q3 _ _ _ p34 a1 b2
    have tri := norm_add₃_le (a := t5P2 (s - 2) * A (s + 2) * B (-s + 2))
      (b := t5P3 (s - 2) * A (s + 4) * B (-s + 2)) (c := t5P3 (s - 4) * A (s + 2) * B (-s + 4))
    rw [e]
    linarith [mul_le_mul_of_nonneg_right tri ht0.le]
  have hU : ‖t5U A s‖ * |s.im| ^ 4 ≤ 3 * (c * CA * |s.im| ^ 4) := by
    have e : t5U A s = t5P1 s * A (s + 2) + t5P2 s * A (s + 4) + t5P3 s * A (s + 6) := by
      simp only [t5U, t5Uhat]
    have n1 := q2 _ _ _ p10 a1
    have n2 := q2 _ _ _ p20 a2
    have n3 := q2 _ _ _ p30 a3
    have tri := norm_add₃_le (a := t5P1 s * A (s + 2)) (b := t5P2 s * A (s + 4))
      (c := t5P3 s * A (s + 6))
    rw [e]
    linarith [mul_le_mul_of_nonneg_right tri t4]
  have hV : ‖t5V B s‖ * |s.im| ^ 4 ≤ 3 * (c * CB * |s.im| ^ 4) := by
    have e : t5V B s = t5P1 (s - 2) * B (-s + 2) + t5P2 (s - 4) * B (-s + 4)
        + t5P3 (s - 6) * B (-s + 6) := by
      simp only [t5V, t5Vhat]
    have n1 := q2 _ _ _ p12 b1
    have n2 := q2 _ _ _ p24 b2
    have n3 := q2 _ _ _ p36 b3
    have tri := norm_add₃_le (a := t5P1 (s - 2) * B (-s + 2)) (b := t5P2 (s - 4) * B (-s + 4))
      (c := t5P3 (s - 6) * B (-s + 6))
    rw [e]
    linarith [mul_le_mul_of_nonneg_right tri t4]
  have hUV : ‖t5U A s * t5V B s / s ^ 6‖ * |s.im| ≤ 9 * (c * CA) * (c * CB) := by
    have hn6 : |s.im| ^ 6 ≤ ‖s‖ ^ 6 := pow_le_pow_left₀ ht0.le (Complex.abs_im_le_norm s) 6
    have h1 : ‖t5U A s * t5V B s / s ^ 6‖ * ‖s‖ ^ 6 = ‖t5U A s‖ * ‖t5V B s‖ := by
      rw [norm_div, norm_mul, norm_pow, div_mul_cancel₀ _ (pow_ne_zero 6 hsn)]
    have h2 : (‖t5U A s‖ * |s.im| ^ 4) * (‖t5V B s‖ * |s.im| ^ 4)
        ≤ (3 * (c * CA * |s.im| ^ 4)) * (3 * (c * CB * |s.im| ^ 4)) :=
      mul_le_mul hU hV (by positivity)
        (by have := mul_nonneg (mul_nonneg hc0 hCA0') t4; linarith)
    have h3 : ‖t5U A s * t5V B s / s ^ 6‖ * |s.im| ^ 6 ≤ ‖t5U A s‖ * ‖t5V B s‖ := by
      rw [← h1]
      exact mul_le_mul_of_nonneg_left hn6 (norm_nonneg _)
    have h4 : ‖t5U A s * t5V B s / s ^ 6‖ * |s.im| ^ 6 * |s.im| ^ 8
        ≤ 9 * (c * CA) * (c * CB) * |s.im| ^ 8 := by
      calc ‖t5U A s * t5V B s / s ^ 6‖ * |s.im| ^ 6 * |s.im| ^ 8
          ≤ (‖t5U A s‖ * ‖t5V B s‖) * |s.im| ^ 8 :=
            mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = (‖t5U A s‖ * |s.im| ^ 4) * (‖t5V B s‖ * |s.im| ^ 4) := by ring
        _ ≤ (3 * (c * CA * |s.im| ^ 4)) * (3 * (c * CB * |s.im| ^ 4)) := h2
        _ = 9 * (c * CA) * (c * CB) * |s.im| ^ 8 := by ring
    have h5 : ‖t5U A s * t5V B s / s ^ 6‖ * |s.im| ^ 6 ≤ 9 * (c * CA) * (c * CB) :=
      le_of_mul_le_mul_right h4 (pow_pos ht0 8)
    have h6 : |s.im| ≤ |s.im| ^ 6 := le_self_pow₀ him (by norm_num)
    calc ‖t5U A s * t5V B s / s ^ 6‖ * |s.im| ≤ ‖t5U A s * t5V B s / s ^ 6‖ * |s.im| ^ 6 :=
          mul_le_mul_of_nonneg_left h6 (norm_nonneg _)
      _ ≤ 9 * (c * CA) * (c * CB) := h5
  have hG : t5G A B Ar Br κ s = t5Cr A B s + -(t5U A s * t5V B s / s ^ 6)
      + 2880 * ((s ^ 5)⁻¹ + t6Lat s) := by
    have h2 := t5U_mul_t5V h hs
    have e5 : (s ^ 5)⁻¹ * s ^ 6 = s := by
      rw [inv_mul_eq_div, div_eq_iff (pow_ne_zero 5 hs0)]; ring
    have e6 : (2880 * s - s ^ 6 * t5H Ar Br κ s) / s ^ 6
        = 2880 * (s ^ 5)⁻¹ - t5H Ar Br κ s := by
      rw [div_eq_iff (pow_ne_zero 6 hs0)]
      linear_combination (-2880 : ℂ) * e5
    simp only [t5G]
    rw [h2, e6]
    ring
  have hF := hCF s hre him
  rw [hG]
  have tri := norm_add₃_le (a := t5Cr A B s) (b := -(t5U A s * t5V B s / s ^ 6))
    (c := 2880 * ((s ^ 5)⁻¹ + t6Lat s))
  have e3 : ‖(2880 : ℂ) * ((s ^ 5)⁻¹ + t6Lat s)‖ = 2880 * ‖(s ^ 5)⁻¹ + t6Lat s‖ := by
    rw [norm_mul]; simp
  rw [e3, norm_neg] at tri
  linarith [mul_le_mul_of_nonneg_right tri ht0.le]

/-! ## The maximum modulus principle -/

/-- The function `t5G` vanishes on the closed strip `|Re s| ≤ 1`. -/
theorem t5G_eq_zero_of_abs_re_le (h : T5Hyp A B Ar Br κ) {s₁ : ℂ} (hs₁ : |s₁.re| ≤ 1) :
    t5G A B Ar Br κ s₁ = 0 := by
  by_contra h0
  have hd := differentiableOn_t5G h
  obtain ⟨K, hK⟩ := t5G_decay h
  have hε : 0 < ‖t5G A B Ar Br κ s₁‖ := norm_pos_iff.mpr h0
  set ε := ‖t5G A B Ar Br κ s₁‖ with hεdef
  set T : ℝ := 1 + |K| / ε + |s₁.im| with hT
  have hKε : 0 ≤ |K| / ε := div_nonneg (abs_nonneg K) hε.le
  have hT1 : 1 ≤ T := by
    have := abs_nonneg s₁.im
    linarith
  -- far from the real axis the function is smaller than at `s₁`
  have hfar : ∀ s : ℂ, |s.re| ≤ 1 → T < |s.im| → ‖t5G A B Ar Br κ s‖ < ε := by
    intro s hre him
    have ht1 : 1 ≤ |s.im| := by linarith
    have ht0 : 0 < |s.im| := by linarith
    have h1 := hK s hre ht1
    have h2 : |K| < ε * |s.im| := by
      have h3 : |K| / ε < |s.im| := by
        have := abs_nonneg s₁.im
        linarith
      rw [div_lt_iff₀ hε] at h3
      linarith
    have h4 : ‖t5G A B Ar Br κ s‖ * |s.im| < ε * |s.im| :=
      lt_of_le_of_lt (h1.trans (le_abs_self K)) h2
    exact lt_of_mul_lt_mul_right h4 ht0.le
  -- a maximum on a rectangle
  have hRc : IsCompact (Icc (-1 : ℝ) 1 ×ℂ Icc (-T) T) := isCompact_Icc.reProdIm isCompact_Icc
  have hR1 : s₁ ∈ Icc (-1 : ℝ) 1 ×ℂ Icc (-T) T := by
    rw [Complex.mem_reProdIm]
    refine ⟨abs_le.mp hs₁, abs_le.mp ?_⟩
    linarith
  have hRsub : Icc (-1 : ℝ) 1 ×ℂ Icc (-T) T ⊆ twStrip := by
    intro s hs
    rw [Complex.mem_reProdIm] at hs
    exact ⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩
  obtain ⟨s₀, hs₀R, hs₀⟩ := hRc.exists_isMaxOn ⟨s₁, hR1⟩ (hd.continuousOn.mono hRsub).norm
  have hs₀' := isMaxOn_iff.mp hs₀
  have h00 : ε ≤ ‖t5G A B Ar Br κ s₀‖ := hs₀' s₁ hR1
  -- it is a maximum on the closed strip `|Re s| ≤ 1`
  have hclosed : ∀ s : ℂ, |s.re| ≤ 1 → ‖t5G A B Ar Br κ s‖ ≤ ‖t5G A B Ar Br κ s₀‖ := by
    intro s hre
    by_cases him : |s.im| ≤ T
    · refine hs₀' s ?_
      rw [Complex.mem_reProdIm]
      exact ⟨abs_le.mp hre, abs_le.mp him⟩
    · exact ((hfar s hre (not_le.mp him)).trans_le h00).le
  -- and on the open strip, by periodicity
  have hopen : ∀ s ∈ twStrip, ‖t5G A B Ar Br κ s‖ ≤ ‖t5G A B Ar Br κ s₀‖ := by
    intro s hs
    by_cases h1 : 1 < s.re
    · have hre : (s - 2).re = s.re - 2 := by simp
      have hper := t5G_periodic h (s := s - 2) (by rw [hre]; linarith) (by rw [hre]; linarith [hs.2])
      rw [sub_add_cancel] at hper
      rw [hper]
      exact hclosed (s - 2) (by rw [hre, abs_le]; constructor <;> linarith [hs.2])
    · by_cases h2 : s.re < -1
      · have hre : (s + 2).re = s.re + 2 := by simp
        have hper := t5G_periodic h (s := s) hs.1 (by linarith)
        rw [← hper]
        exact hclosed (s + 2) (by rw [hre, abs_le]; constructor <;> linarith [hs.1])
      · exact hclosed s (by rw [abs_le]; constructor <;> linarith)
  have hs₀S : s₀ ∈ twStrip := hRsub hs₀R
  have hmax : IsMaxOn (norm ∘ t5G A B Ar Br κ) twStrip s₀ := isMaxOn_iff.mpr hopen
  have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm isPreconnected_twStrip
    isOpen_twStrip hd hs₀S hmax
  -- contradiction far up the imaginary axis
  have hpt : ((T + 1 : ℝ) : ℂ) * Complex.I ∈ twStrip := by
    refine ⟨?_, ?_⟩ <;> norm_num
  have hval := hconst hpt
  simp only [Function.const_apply] at hval
  have hfar' := hfar (((T + 1 : ℝ) : ℂ) * Complex.I) (by simp) (by
    have : (((T + 1 : ℝ) : ℂ) * Complex.I).im = T + 1 := by simp
    rw [this, abs_of_pos (by linarith)]
    linarith)
  rw [hval] at hfar'
  linarith

/-- The function `t5G` vanishes on the strip `|Re s| < 3/2`. -/
theorem t5G_eq_zero (h : T5Hyp A B Ar Br κ) {s : ℂ} (hs : s ∈ twStrip) :
    t5G A B Ar Br κ s = 0 := by
  by_cases h1 : 1 < s.re
  · have hre : (s - 2).re = s.re - 2 := by simp
    have hper := t5G_periodic h (s := s - 2) (by rw [hre]; linarith) (by rw [hre]; linarith [hs.2])
    rw [sub_add_cancel] at hper
    rw [hper]
    exact t5G_eq_zero_of_abs_re_le h (by rw [hre, abs_le]; constructor <;> linarith [hs.2])
  · by_cases h2 : s.re < -1
    · have hre : (s + 2).re = s.re + 2 := by simp
      have hper := t5G_periodic h (s := s) hs.1 (by linarith)
      rw [← hper]
      exact t5G_eq_zero_of_abs_re_le h (by rw [hre, abs_le]; constructor <;> linarith [hs.1])
    · exact t5G_eq_zero_of_abs_re_le h (by rw [abs_le]; constructor <;> linarith)

theorem t5G_zero (h : T5Hyp A B Ar Br κ) : t5G A B Ar Br κ 0 = 0 :=
  t5G_eq_zero_of_abs_re_le h (by simp)

/-- **The Casoratian identity for five factors.**  For `0 < Re s < 3/2`,
`∑_{1 ≤ m ≤ l ≤ 3} Pₗ(s - 2m) A(s + 2l - 2m) B(2m - s) = -4!·5! ∑_{m ∈ ℤ} (s + 2m)⁻⁵`;
the lattice sum is written as its central term plus `t6Lat`. -/
theorem t5C_eq (h : T5Hyp A B Ar Br κ) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 3 / 2) :
    t5C A B s = -2880 * ((s ^ 5)⁻¹ + t6Lat s) := by
  have hs : s ∈ twStrip := ⟨by linarith, hs1⟩
  have hG := t5G_eq_zero h hs
  have hR := t5G_right h hs hs0
  simp only [t5G] at hG
  linear_combination hG - hR

/-- **The constant term of the Casoratian identity.** -/
theorem t5CasReg_zero_eq (h : T5Hyp A B Ar Br κ) :
    120 * Ar 0 = t5CasReg 0 (A 2) (A 4) (B 2) (B 4) := by
  have h0 := t5G_zero h
  have e : t5G A B Ar Br κ 0 = t5CasReg 0 (A 2) (A 4) (B 2) (B 4) - 120 * Ar 0 := by
    simp only [t5G, t5Cr, t5H, t5Hval, t6Lat_zero, zero_add, neg_zero, mul_zero, Complex.exp_zero]
    ring
  rw [e] at h0
  linear_combination (-1 : ℂ) * h0

/-- **The quadratic relation for five factors, abstractly.**  For `A`, `B` the Mellin transforms of `I₀K₀⁴` and
`K₀⁵` this is `120 R₅,₁ = 104 A(2)B(2) - 225 (A(4)B(2) + A(2)B(4))`: a symmetric form, where six factors give a
determinant. -/
theorem t5_quad_abstract (h : T5Hyp A B Ar Br κ) :
    120 * Ar 0 = 104 * A 2 * B 2 - 225 * (A 4 * B 2 + A 2 * B 4) := by
  have h1 := t5CasReg_zero_eq h
  rw [t5CasReg_zero] at h1
  exact h1

end core

end Tower.RV5
