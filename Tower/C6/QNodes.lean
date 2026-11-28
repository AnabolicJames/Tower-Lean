import Mathlib
import Tower.C6.QHD

/-!
# RungQQa, step Q6a: the node formula `|H_M(s)/s - nodes(s)| ≤ C s`

With `Λ(v) = lamS s v = Σ_n b_{n+1}²/(2(n+1) + v)` and the nodes `u = s/2, 3s/4, 7s/8`,
`nodes(s) = Σ_i w_i (Λ(-u_i) + Λ(u_i - s))`, the weights `w_i(s)` being the solution of the even Vandermonde
system of the moments of `H_M(s)/s` (closed forms `wn1`, `wn2`, `wn3`).  Termwise,
`H_M(s)/s = Σ_N b_N² h_N(s)` with `h_N = (9/s)(P₄/N + P₃/N² + P₂/(2N³))`, and `nodes(s) = Σ_N b_N² k_N(s)`.

* `(h_N - k_N) · 2N³ s Π = -num`, `Π = (16N-s)(16N-7s)(8N-s)(8N-3s)(4N-s)`, `num` a polynomial with 18 monomials
  of degree at most 6 in `N` (`hN_sub_kN_eq`);
* `|num| ≤ 9 · 151275 N⁶` and `Π ≥ 14175 N⁵` for `N ≥ 1`, `0 < s ≤ 1`, so `|h_N - k_N| ≤ 49/(s N²)` (`abs_hN_sub_kN_le`);
* with `b_N² ≤ (s²/4)/N²`: **`HM_div_sub_nodes_le`**: `|H_M(s)/s - nodes(s)| ≤ C s` on `0 < s ≤ 1`.
-/

namespace Tower.C6

open Real MeasureTheory Set Filter Topology
open Tower.RV6 (a0 a0_pos a0_lt_one lamS t1S bk bk_sq_le summable_lam_term summable_t1_term zN summable_zN
  zN_le_two zN_nonneg)

/-! ## `P₂`, `P₃`, `P₄` -/

theorem Pk_two (s : ℝ) : Pk 2 s = 2 / s ^ 3 + 2 * a0 / s ^ 2 + a0 ^ 2 / s := by
  norm_num [Pk, Finset.sum_range_succ, Nat.choose, Nat.factorial] <;> ring

theorem Pk_three (s : ℝ) : Pk 3 s = 6 / s ^ 4 + 6 * a0 / s ^ 3 + 3 * a0 ^ 2 / s ^ 2 + a0 ^ 3 / s := by
  norm_num [Pk, Finset.sum_range_succ, Nat.choose, Nat.factorial] <;> ring

theorem Pk_four (s : ℝ) :
    Pk 4 s = 24 / s ^ 5 + 24 * a0 / s ^ 4 + 12 * a0 ^ 2 / s ^ 3 + 4 * a0 ^ 3 / s ^ 2 + a0 ^ 4 / s := by
  norm_num [Pk, Finset.sum_range_succ, Nat.choose, Nat.factorial] <;> ring

/-! ## The weights, the node sum and the two kernels -/

noncomputable def wn1 (s : ℝ) : ℝ :=
  (381 * a0 ^ 4 * s ^ 4 + 1524 * a0 ^ 3 * s ^ 3 + 1084 * a0 ^ 2 * s ^ 2 + 2168 * a0 * s + 2168) / s ^ 6

noncomputable def wn2 (s : ℝ) : ℝ :=
  -36 * (89 * a0 ^ 4 * s ^ 4 + 356 * a0 ^ 3 * s ^ 3 + 228 * a0 ^ 2 * s ^ 2 + 456 * a0 * s + 456) / (5 * s ^ 6)

noncomputable def wn3 (s : ℝ) : ℝ :=
  64 * (21 * a0 ^ 4 * s ^ 4 + 84 * a0 ^ 3 * s ^ 3 + 52 * a0 ^ 2 * s ^ 2 + 104 * a0 * s + 104) / (5 * s ^ 6)

/-- `nodes(s) = Σ_i w_i (Λ(-u_i) + Λ(u_i - s))`, `u = s/2, 3s/4, 7s/8`. -/
noncomputable def nodesL (s : ℝ) : ℝ :=
  wn1 s * (lamS s (-(s / 2)) + lamS s (-(s / 2))) + wn2 s * (lamS s (-(3 * s / 4)) + lamS s (-(s / 4)))
    + wn3 s * (lamS s (-(7 * s / 8)) + lamS s (-(s / 8)))

/-- The kernel of `H_M(s)/s`: `h_N(s) = (9/s)(P₄/N + P₃/N² + P₂/(2N³))`. -/
noncomputable def hN (N s : ℝ) : ℝ := 9 / s * (Pk 4 s / N + Pk 3 s / N ^ 2 + Pk 2 s / (2 * N ^ 3))

/-- The kernel of the node sum. -/
noncomputable def kN (N s : ℝ) : ℝ :=
  wn1 s * (4 / (4 * N - s)) + wn2 s * (4 / (8 * N - 3 * s) + 4 / (8 * N - s))
    + wn3 s * (8 / (16 * N - 7 * s) + 8 / (16 * N - s))

/-- `Π(N, s)`. -/
noncomputable def piN (N s : ℝ) : ℝ :=
  (16 * N - s) * (16 * N - 7 * s) * (8 * N - s) * (8 * N - 3 * s) * (4 * N - s)

/-- `h_N · 2N³s · s⁵`. -/
noncomputable def AN (N s : ℝ) : ℝ :=
  18 * N ^ 2 * a0 ^ 4 * s ^ 4 + 72 * N ^ 2 * a0 ^ 3 * s ^ 3 + 216 * N ^ 2 * a0 ^ 2 * s ^ 2 + 432 * N ^ 2 * a0 * s
    + 432 * N ^ 2 + 18 * N * a0 ^ 3 * s ^ 4 + 54 * N * a0 ^ 2 * s ^ 3 + 108 * N * a0 * s ^ 2 + 108 * N * s
    + 9 * a0 ^ 2 * s ^ 4 + 18 * a0 * s ^ 3 + 18 * s ^ 2

/-- `k_N · Π · 5s⁶`. -/
noncomputable def BN (N s : ℝ) : ℝ :=
  2949120 * N ^ 4 * a0 ^ 4 * s ^ 4 + 11796480 * N ^ 4 * a0 ^ 3 * s ^ 3 + 35389440 * N ^ 4 * a0 ^ 2 * s ^ 2
    + 70778880 * N ^ 4 * a0 * s + 70778880 * N ^ 4 - 2949120 * N ^ 3 * a0 ^ 4 * s ^ 5
    - 11796480 * N ^ 3 * a0 ^ 3 * s ^ 4 - 35389440 * N ^ 3 * a0 ^ 2 * s ^ 3 - 70778880 * N ^ 3 * a0 * s ^ 2
    - 70778880 * N ^ 3 * s + 771840 * N ^ 2 * a0 ^ 4 * s ^ 6 + 3087360 * N ^ 2 * a0 ^ 3 * s ^ 5
    + 10736640 * N ^ 2 * a0 ^ 2 * s ^ 4 + 21473280 * N ^ 2 * a0 * s ^ 3 + 21473280 * N ^ 2 * s ^ 2
    - 17280 * N * a0 ^ 4 * s ^ 7 - 69120 * N * a0 ^ 3 * s ^ 6 - 944640 * N * a0 ^ 2 * s ^ 5
    - 1889280 * N * a0 * s ^ 4 - 1889280 * N * s ^ 3 + 59220 * a0 ^ 4 * s ^ 8 + 236880 * a0 ^ 3 * s ^ 7
    + 174960 * a0 ^ 2 * s ^ 6 + 349920 * a0 * s ^ 5 + 349920 * s ^ 4

/-- The numerator of `h_N - k_N`. -/
noncomputable def numN (N s : ℝ) : ℝ :=
  9 * (32768 * N ^ 6 * a0 ^ 4 - 40960 * N ^ 5 * a0 ^ 4 * s + 14720 * N ^ 4 * a0 ^ 4 * s ^ 2
    - 16384 * N ^ 4 * a0 ^ 3 * s + 1248 * N ^ 3 * a0 ^ 4 * s ^ 3 + 20480 * N ^ 3 * a0 ^ 3 * s ^ 2
    + 42 * N ^ 2 * a0 ^ 4 * s ^ 4 - 1216 * N ^ 2 * a0 ^ 3 * s ^ 3 + 4096 * N ^ 2 * a0 ^ 2 * s ^ 2
    + 8192 * N ^ 2 * a0 * s + 8192 * N ^ 2 + 42 * N * a0 ^ 3 * s ^ 4 - 566 * N * a0 ^ 2 * s ^ 3
    - 1132 * N * a0 * s ^ 2 - 1132 * N * s + 21 * a0 ^ 2 * s ^ 4 + 42 * a0 * s ^ 3 + 42 * s ^ 2)

/-! ## The termwise identity -/

theorem hN_mul_eq {N s : ℝ} (hN0 : N ≠ 0) (hs : s ≠ 0) :
    hN N s * (2 * N ^ 3 * s) = AN N s / s ^ 5 := by
  unfold hN AN
  rw [Pk_four, Pk_three, Pk_two]
  field_simp
  all_goals ring

theorem kN_mul_eq {N s : ℝ} (hs : s ≠ 0) (d1 : 4 * N - s ≠ 0) (d2 : 8 * N - 3 * s ≠ 0) (d3 : 8 * N - s ≠ 0)
    (d4 : 16 * N - 7 * s ≠ 0) (d5 : 16 * N - s ≠ 0) :
    kN N s * piN N s = BN N s / (5 * s ^ 6) := by
  have t1 : 4 / (4 * N - s) * piN N s
      = 4 * ((16 * N - s) * (16 * N - 7 * s) * (8 * N - s) * (8 * N - 3 * s)) := by
    rw [div_mul_eq_mul_div, div_eq_iff d1]
    unfold piN
    ring
  have t2 : 4 / (8 * N - 3 * s) * piN N s
      = 4 * ((16 * N - s) * (16 * N - 7 * s) * (8 * N - s) * (4 * N - s)) := by
    rw [div_mul_eq_mul_div, div_eq_iff d2]
    unfold piN
    ring
  have t3 : 4 / (8 * N - s) * piN N s
      = 4 * ((16 * N - s) * (16 * N - 7 * s) * (8 * N - 3 * s) * (4 * N - s)) := by
    rw [div_mul_eq_mul_div, div_eq_iff d3]
    unfold piN
    ring
  have t4 : 8 / (16 * N - 7 * s) * piN N s
      = 8 * ((16 * N - s) * (8 * N - s) * (8 * N - 3 * s) * (4 * N - s)) := by
    rw [div_mul_eq_mul_div, div_eq_iff d4]
    unfold piN
    ring
  have t5 : 8 / (16 * N - s) * piN N s
      = 8 * ((16 * N - 7 * s) * (8 * N - s) * (8 * N - 3 * s) * (4 * N - s)) := by
    rw [div_mul_eq_mul_div, div_eq_iff d5]
    unfold piN
    ring
  have e : kN N s * piN N s
      = wn1 s * (4 / (4 * N - s) * piN N s)
        + wn2 s * (4 / (8 * N - 3 * s) * piN N s + 4 / (8 * N - s) * piN N s)
        + wn3 s * (8 / (16 * N - 7 * s) * piN N s + 8 / (16 * N - s) * piN N s) := by
    unfold kN
    ring
  rw [e, t1, t2, t3, t4, t5]
  unfold wn1 wn2 wn3 BN
  field_simp
  all_goals ring

theorem AN_BN_eq (N s : ℝ) : 5 * AN N s * piN N s - 2 * N ^ 3 * BN N s = -(5 * s ^ 5 * numN N s) := by
  unfold AN BN piN numN
  ring

/-- **`(h_N - k_N) · 2N³ s Π = -num`** for `N ≥ 1`, `0 < s ≤ 1`. -/
theorem hN_sub_kN_eq {N s : ℝ} (hN1 : 1 ≤ N) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    (hN N s - kN N s) * (2 * N ^ 3 * s * piN N s) = -numN N s := by
  have hN0 : N ≠ 0 := (by linarith : (0 : ℝ) < N).ne'
  have hs : s ≠ 0 := hs0.ne'
  have d1 : 4 * N - s ≠ 0 := (by linarith : (0 : ℝ) < 4 * N - s).ne'
  have d2 : 8 * N - 3 * s ≠ 0 := (by linarith : (0 : ℝ) < 8 * N - 3 * s).ne'
  have d3 : 8 * N - s ≠ 0 := (by linarith : (0 : ℝ) < 8 * N - s).ne'
  have d4 : 16 * N - 7 * s ≠ 0 := (by linarith : (0 : ℝ) < 16 * N - 7 * s).ne'
  have d5 : 16 * N - s ≠ 0 := (by linarith : (0 : ℝ) < 16 * N - s).ne'
  have e1 := hN_mul_eq hN0 hs
  have e2 := kN_mul_eq hs d1 d2 d3 d4 d5
  have e3 := AN_BN_eq N s
  have hs5 : s ^ 5 ≠ 0 := pow_ne_zero 5 hs
  have e : (hN N s - kN N s) * (2 * N ^ 3 * s * piN N s)
      = (hN N s * (2 * N ^ 3 * s)) * piN N s - (kN N s * piN N s) * (2 * N ^ 3 * s) := by ring
  rw [e, e1, e2]
  have e4 : AN N s / s ^ 5 * piN N s - BN N s / (5 * s ^ 6) * (2 * N ^ 3 * s)
      = (5 * AN N s * piN N s - 2 * N ^ 3 * BN N s) / (5 * s ^ 5) := by
    field_simp
    all_goals ring
  rw [e4, e3, neg_div, mul_div_cancel_left₀ _ (by positivity : (5 : ℝ) * s ^ 5 ≠ 0)]

/-! ## The termwise bound -/

theorem mono_le_N6 {N s a : ℝ} (hN1 : 1 ≤ N) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (p q r : ℕ) (hp : p ≤ 6) : 0 ≤ N ^ p * s ^ q * a ^ r ∧ N ^ p * s ^ q * a ^ r ≤ N ^ 6 := by
  have hN0 : 0 ≤ N := by linarith
  have h1 : N ^ p ≤ N ^ 6 := pow_le_pow_right₀ hN1 hp
  have h2 : s ^ q ≤ 1 := pow_le_one₀ hs0 hs1
  have h3 : a ^ r ≤ 1 := pow_le_one₀ ha0 ha1
  have h4 : 0 ≤ s ^ q := pow_nonneg hs0 q
  have h5 : 0 ≤ a ^ r := pow_nonneg ha0 r
  have h6 : 0 ≤ N ^ p := pow_nonneg hN0 p
  refine ⟨mul_nonneg (mul_nonneg h6 h4) h5, ?_⟩
  calc N ^ p * s ^ q * a ^ r ≤ N ^ 6 * 1 * 1 :=
        mul_le_mul (mul_le_mul h1 h2 h4 (pow_nonneg hN0 6)) h3 h5 (by positivity)
    _ = N ^ 6 := by ring

theorem abs_numN_le {N s : ℝ} (hN1 : 1 ≤ N) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    |numN N s| ≤ 1361475 * N ^ 6 := by
  have ha0 : 0 ≤ a0 := a0_pos.le
  have ha1 : a0 ≤ 1 := a0_lt_one.le
  obtain ⟨l1, u1⟩ := mono_le_N6 hN1 hs0 hs1 ha0 ha1 6 0 4 (by norm_num)
  obtain ⟨l2, u2⟩ := mono_le_N6 hN1 hs0 hs1 ha0 ha1 5 1 4 (by norm_num)
  obtain ⟨l3, u3⟩ := mono_le_N6 hN1 hs0 hs1 ha0 ha1 4 2 4 (by norm_num)
  obtain ⟨l4, u4⟩ := mono_le_N6 hN1 hs0 hs1 ha0 ha1 4 1 3 (by norm_num)
  obtain ⟨l5, u5⟩ := mono_le_N6 hN1 hs0 hs1 ha0 ha1 3 3 4 (by norm_num)
  obtain ⟨l6, u6⟩ := mono_le_N6 hN1 hs0 hs1 ha0 ha1 3 2 3 (by norm_num)
  obtain ⟨l7, u7⟩ := mono_le_N6 hN1 hs0 hs1 ha0 ha1 2 4 4 (by norm_num)
  obtain ⟨l8, u8⟩ := mono_le_N6 hN1 hs0 hs1 ha0 ha1 2 3 3 (by norm_num)
  obtain ⟨l9, u9⟩ := mono_le_N6 hN1 hs0 hs1 ha0 ha1 2 2 2 (by norm_num)
  obtain ⟨l10, u10⟩ := mono_le_N6 hN1 hs0 hs1 ha0 ha1 2 1 1 (by norm_num)
  obtain ⟨l11, u11⟩ := mono_le_N6 hN1 hs0 hs1 ha0 ha1 2 0 0 (by norm_num)
  obtain ⟨l12, u12⟩ := mono_le_N6 hN1 hs0 hs1 ha0 ha1 1 4 3 (by norm_num)
  obtain ⟨l13, u13⟩ := mono_le_N6 hN1 hs0 hs1 ha0 ha1 1 3 2 (by norm_num)
  obtain ⟨l14, u14⟩ := mono_le_N6 hN1 hs0 hs1 ha0 ha1 1 2 1 (by norm_num)
  obtain ⟨l15, u15⟩ := mono_le_N6 hN1 hs0 hs1 ha0 ha1 1 1 0 (by norm_num)
  obtain ⟨l16, u16⟩ := mono_le_N6 hN1 hs0 hs1 ha0 ha1 0 4 2 (by norm_num)
  obtain ⟨l17, u17⟩ := mono_le_N6 hN1 hs0 hs1 ha0 ha1 0 3 1 (by norm_num)
  obtain ⟨l18, u18⟩ := mono_le_N6 hN1 hs0 hs1 ha0 ha1 0 2 0 (by norm_num)
  have hN6 : 0 ≤ N ^ 6 := by positivity
  unfold numN
  rw [abs_le]
  constructor <;> linarith

theorem piN_ge {N s : ℝ} (hN1 : 1 ≤ N) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : 14175 * N ^ 5 ≤ piN N s := by
  have hN0 : 0 < N := by linarith
  have f1 : 15 * N ≤ 16 * N - s := by linarith
  have f2 : 9 * N ≤ 16 * N - 7 * s := by linarith
  have f3 : 7 * N ≤ 8 * N - s := by linarith
  have f4 : 5 * N ≤ 8 * N - 3 * s := by linarith
  have f5 : 3 * N ≤ 4 * N - s := by linarith
  have p1 : 0 < 16 * N - s := by linarith
  have p2 : 0 < 16 * N - 7 * s := by linarith
  have p3 : 0 < 8 * N - s := by linarith
  have p4 : 0 < 8 * N - 3 * s := by linarith
  have e : 14175 * N ^ 5 = 15 * N * (9 * N) * (7 * N) * (5 * N) * (3 * N) := by ring
  rw [e, piN]
  refine mul_le_mul ?_ f5 (by positivity) (mul_pos (mul_pos (mul_pos p1 p2) p3) p4).le
  refine mul_le_mul ?_ f4 (by positivity) (mul_pos (mul_pos p1 p2) p3).le
  refine mul_le_mul ?_ f3 (by positivity) (mul_pos p1 p2).le
  exact mul_le_mul f1 f2 (by positivity) p1.le

/-- **`|h_N - k_N| ≤ 49/(s N²)`** for `N ≥ 1`, `0 < s ≤ 1`. -/
theorem abs_hN_sub_kN_le {N s : ℝ} (hN1 : 1 ≤ N) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    |hN N s - kN N s| ≤ 49 / (s * N ^ 2) := by
  have hN0 : 0 < N := by linarith
  have hid := hN_sub_kN_eq hN1 hs0 hs1
  have hnum := abs_numN_le hN1 hs0.le hs1
  have hpi := piN_ge hN1 hs0.le hs1
  have hpi0 : 0 < piN N s := lt_of_lt_of_le (by positivity) hpi
  have hpos : 0 < 2 * N ^ 3 * s * piN N s := by positivity
  have habs : |hN N s - kN N s| * (2 * N ^ 3 * s * piN N s) = |numN N s| := by
    rw [← abs_of_pos hpos, ← abs_mul, hid, abs_neg]
  have h1 : |hN N s - kN N s| * (28350 * s * N ^ 8)
      ≤ |hN N s - kN N s| * (2 * N ^ 3 * s * piN N s) := by
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have e : 28350 * s * N ^ 8 = 2 * N ^ 3 * s * (14175 * N ^ 5) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hpi (by positivity)
  have hX : 28350 * (|hN N s - kN N s| * (s * N ^ 2)) * N ^ 6 ≤ 1361475 * N ^ 6 := by
    calc 28350 * (|hN N s - kN N s| * (s * N ^ 2)) * N ^ 6
        = |hN N s - kN N s| * (28350 * s * N ^ 8) := by ring
      _ ≤ |hN N s - kN N s| * (2 * N ^ 3 * s * piN N s) := h1
      _ = |numN N s| := habs
      _ ≤ 1361475 * N ^ 6 := hnum
  have hX' : 28350 * (|hN N s - kN N s| * (s * N ^ 2)) ≤ 1361475 :=
    le_of_mul_le_mul_right hX (by positivity)
  rw [le_div_iff₀ (by positivity)]
  linarith

/-! ## The two series -/

theorem hN_term (b N s : ℝ) :
    18 / s * Pk 4 s * (b / (2 * N + 0)) + 18 / s * (2 * Pk 3 s) * (b / (4 * N ^ 2))
      + 18 / s * Pk 2 s * (b / (4 * N ^ 3)) = b * hN N s := by
  unfold hN
  ring

theorem kN_term (b N s : ℝ) :
    wn1 s * (b / (2 * N + -(s / 2)) + b / (2 * N + -(s / 2)))
      + wn2 s * (b / (2 * N + -(3 * s / 4)) + b / (2 * N + -(s / 4)))
      + wn3 s * (b / (2 * N + -(7 * s / 8)) + b / (2 * N + -(s / 8))) = b * kN N s := by
  have e1 : 2 * N + -(s / 2) = (4 * N - s) / 2 := by ring
  have e2 : 2 * N + -(3 * s / 4) = (8 * N - 3 * s) / 4 := by ring
  have e3 : 2 * N + -(s / 4) = (8 * N - s) / 4 := by ring
  have e4 : 2 * N + -(7 * s / 8) = (16 * N - 7 * s) / 8 := by ring
  have e5 : 2 * N + -(s / 8) = (16 * N - s) / 8 := by ring
  rw [e1, e2, e3, e4, e5]
  simp only [div_div_eq_mul_div]
  unfold kN
  ring

theorem hasSum_HM_div {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    HasSum (fun n : ℕ => bk s (n + 1) ^ 2 * hN ((n : ℝ) + 1) s) (HM s / s) := by
  have hs2 : s ≤ 2 := by linarith
  have hA := (summable_lam_term (v := 0) hs0.le hs2 (by norm_num)).hasSum
  have hB := (summable_t1_term hs0.le hs2).hasSum
  have hC := (summable_t2_term hs0.le hs2).hasSum
  have h := ((hA.mul_left (18 / s * Pk 4 s)).add (hB.mul_left (18 / s * (2 * Pk 3 s)))).add
    (hC.mul_left (18 / s * Pk 2 s))
  have e : HM s / s = 18 / s * Pk 4 s * lamS s 0 + 18 / s * (2 * Pk 3 s) * t1S s
      + 18 / s * Pk 2 s * t2S s := by
    rw [HM_eq hs0 hs1]
    ring
  have hfun : (fun n : ℕ => bk s (n + 1) ^ 2 * hN ((n : ℝ) + 1) s)
      = fun n : ℕ => 18 / s * Pk 4 s * (bk s (n + 1) ^ 2 / (2 * ((n : ℝ) + 1) + 0))
        + 18 / s * (2 * Pk 3 s) * (bk s (n + 1) ^ 2 / (4 * ((n : ℝ) + 1) ^ 2))
        + 18 / s * Pk 2 s * (bk s (n + 1) ^ 2 / (4 * ((n : ℝ) + 1) ^ 3)) := by
    funext n
    exact (hN_term _ _ _).symm
  rw [hfun, e]
  exact h

theorem hasSum_nodesL {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    HasSum (fun n : ℕ => bk s (n + 1) ^ 2 * kN ((n : ℝ) + 1) s) (nodesL s) := by
  have hs2 : s ≤ 2 := by linarith
  have h1 := (summable_lam_term (v := -(s / 2)) hs0.le hs2 (by linarith)).hasSum
  have h2 := (summable_lam_term (v := -(3 * s / 4)) hs0.le hs2 (by linarith)).hasSum
  have h3 := (summable_lam_term (v := -(s / 4)) hs0.le hs2 (by linarith)).hasSum
  have h4 := (summable_lam_term (v := -(7 * s / 8)) hs0.le hs2 (by linarith)).hasSum
  have h5 := (summable_lam_term (v := -(s / 8)) hs0.le hs2 (by linarith)).hasSum
  have h := (((h1.add h1).mul_left (wn1 s)).add ((h2.add h3).mul_left (wn2 s))).add
    ((h4.add h5).mul_left (wn3 s))
  have hfun : (fun n : ℕ => bk s (n + 1) ^ 2 * kN ((n : ℝ) + 1) s) = fun n : ℕ =>
      wn1 s * (bk s (n + 1) ^ 2 / (2 * ((n : ℝ) + 1) + -(s / 2))
          + bk s (n + 1) ^ 2 / (2 * ((n : ℝ) + 1) + -(s / 2)))
        + wn2 s * (bk s (n + 1) ^ 2 / (2 * ((n : ℝ) + 1) + -(3 * s / 4))
          + bk s (n + 1) ^ 2 / (2 * ((n : ℝ) + 1) + -(s / 4)))
        + wn3 s * (bk s (n + 1) ^ 2 / (2 * ((n : ℝ) + 1) + -(7 * s / 8))
          + bk s (n + 1) ^ 2 / (2 * ((n : ℝ) + 1) + -(s / 8))) := by
    funext n
    exact (kN_term _ _ _).symm
  rw [hfun]
  exact h

/-! ## The node formula -/

theorem term_bound {b N s : ℝ} (hN1 : 1 ≤ N) (hs0 : 0 < s) (hs1 : s ≤ 1) (hb0 : 0 ≤ b)
    (hb : b ≤ s ^ 2 / 4 * (1 / N ^ 2)) :
    |b * hN N s - b * kN N s| ≤ 49 * s / 4 * (1 / N ^ 4) := by
  have hN0 : 0 < N := by linarith
  have hk := abs_hN_sub_kN_le hN1 hs0 hs1
  rw [← mul_sub, abs_mul, abs_of_nonneg hb0]
  calc b * |hN N s - kN N s| ≤ (s ^ 2 / 4 * (1 / N ^ 2)) * (49 / (s * N ^ 2)) :=
        mul_le_mul hb hk (abs_nonneg _) (by positivity)
    _ = 49 * s / 4 * (1 / N ^ 4) := by
        field_simp
        all_goals ring

/-- **The node formula**: `|H_M(s)/s - nodes(s)| ≤ C s` on `0 < s ≤ 1`. -/
theorem HM_div_sub_nodes_le : ∃ C : ℝ, ∀ s : ℝ, 0 < s → s ≤ 1 → |HM s / s - nodesL s| ≤ C * s := by
  refine ⟨49 / 2, fun s hs0 hs1 => ?_⟩
  have hs2 : s ≤ 2 := by linarith
  have hD := (hasSum_HM_div hs0 hs1).sub (hasSum_nodesL hs0 hs1)
  have hg : HasSum (fun n : ℕ => 49 * s / 4 * (1 / ((n : ℝ) + 1) ^ 4)) (49 * s / 4 * zN 4) :=
    ((summable_zN (by norm_num : 2 ≤ 4)).hasSum).mul_left (49 * s / 4)
  have hle : ∀ n : ℕ, |bk s (n + 1) ^ 2 * hN ((n : ℝ) + 1) s - bk s (n + 1) ^ 2 * kN ((n : ℝ) + 1) s|
      ≤ 49 * s / 4 * (1 / ((n : ℝ) + 1) ^ 4) := by
    intro n
    have hN1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by
      have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
      linarith
    exact term_bound hN1 hs0 hs1 (sq_nonneg _) (bk_sq_le hs0.le hs2 n)
  have hup := hasSum_le (fun n => (abs_le.1 (hle n)).2) hD hg
  have hlo := hasSum_le (fun n => (abs_le.1 (hle n)).1) hg.neg hD
  have hz := zN_le_two (by norm_num : 2 ≤ 4)
  have hz0 := zN_nonneg 4
  rw [abs_le]
  constructor <;> nlinarith

end Tower.C6
