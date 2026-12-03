import Mathlib
import Tower.C6.MstarOddTwo

/-!
# The Gram rung, step 16 (part 1): the 37 words in closed form

Written by `tools/gen_wordclosed.py`.  The single-letter part `sw_i` of each word (`WordSplit.lean`) contains a `κ × Mellin` term
(A) and a `Bernoulli × M*` term (D).  With the Bernoulli Fourier series (`fC_two`, `fS_three`, `fS_five`), the Mellin transforms
of `H_L` (`mellin_Hq_even`, `mellin_Hq_odd`, the seven values `IH_n_L`) and the closed forms of `M*` of single letters
(`D_*`, from `MstarSigma`, `MstarOdd0`, `MstarLevel1`), both are multiples of `zr(·) B_k(α) κ_K(β)` and **they cancel** (`AD_i`).
With `M*(lO 3 α, 2) = fS 2 α/(4π²)`, `M*(lO 5 α, 2) = 0`: **`sw_closed_i`**: `sw_i t = Rw_i t`, where `Rw_i` is the correction term
(`(α - 1/2) ∫ Z^a H_K(β)` or `-(1/2π) ∫ Z H_1(β)`) and the `T3` term.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

/-! ### Bernoulli Fourier series -/

theorem hasSum_fC_even {i : ℕ} (hi : 1 ≤ i) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    HasSum (fun m : ℕ => Real.cos (2 * π * ((m : ℝ) + 1) * x) / ((m : ℝ) + 1) ^ (2 * i))
      ((-1) ^ (i + 1) * (2 * π) ^ (2 * i) / 2 / ((2 * i).factorial : ℝ) * bernoulliFun (2 * i) x) := by
  have h := hasSum_one_div_nat_pow_mul_cos (k := i) (by omega) ⟨hx0, hx1⟩
  rw [← hasSum_nat_add_iff' 1] at h
  convert h using 1
  · funext m
    push_cast
    ring
  · rw [Finset.sum_range_one]
    have h0 : (0 : ℝ) ^ (2 * i) = 0 := zero_pow (by omega)
    simp only [Nat.cast_zero, h0, div_zero, zero_mul, sub_zero]
    rfl

theorem fC_two {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : fC 2 x = π ^ 2 * bernoulliFun 2 x := by
  have h : HasSum (fun m : ℕ => Real.cos (2 * π * ((m : ℝ) + 1) * x) / ((m : ℝ) + 1) ^ 2)
      ((-1) ^ (1 + 1) * (2 * π) ^ 2 / 2 / ((Nat.factorial 2 : ℕ) : ℝ) * bernoulliFun 2 x) :=
    hasSum_fC_even (i := 1) le_rfl hx0 hx1
  have hf : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
  unfold fC
  rw [h.tsum_eq, hf]
  ring

theorem fS_three {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : fS 3 x = (2 * π) ^ 3 / 12 * bernoulliFun 3 x := by
  have h : HasSum (fun m : ℕ => Real.sin (2 * π * ((m : ℝ) + 1) * x) / ((m : ℝ) + 1) ^ 3)
      ((-1) ^ (1 + 1) * (2 * π) ^ 3 / 2 / ((Nat.factorial 3 : ℕ) : ℝ) * bernoulliFun 3 x) :=
    hasSum_fS_odd (i := 1) le_rfl hx0 hx1
  have hf : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
  unfold fS
  rw [h.tsum_eq, hf]
  ring

theorem fS_five {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : fS 5 x = -((2 * π) ^ 5 / 240 * bernoulliFun 5 x) := by
  have h : HasSum (fun m : ℕ => Real.sin (2 * π * ((m : ℝ) + 1) * x) / ((m : ℝ) + 1) ^ 5)
      ((-1) ^ (2 + 1) * (2 * π) ^ 5 / 2 / ((Nat.factorial 5 : ℕ) : ℝ) * bernoulliFun 5 x) :=
    hasSum_fS_odd (i := 2) (by norm_num) hx0 hx1
  have hf : ((Nat.factorial 5 : ℕ) : ℝ) = 120 := by norm_num [Nat.factorial]
  unfold fS
  rw [h.tsum_eq, hf]
  ring

/-! ### The Mellin transforms of `H_L` -/

theorem mellin_Hq_even {L n k : ℕ} (hL : Even L) (hL1 : 1 ≤ L) (hk2 : 2 ≤ k) (hk : n + 2 = L + k) {x : ℝ} :
    ∫ Z in Ioi (0 : ℝ), Z ^ n * Hq L x Z = (n.factorial : ℝ) / (2 * π) ^ (n + 1) * zr (n + 1) * fC k x := by
  have e : ∀ Z : ℝ, Z ^ n * Hq L x Z = Z ^ n * qc (L - 1) 0 x Z := fun Z => by
    unfold Hq
    rw [if_pos hL]
  simp_rw [e]
  rw [mellin_qc (L - 1) 0 n (by omega) (by omega) x, Nat.sub_zero, show n + 1 - (L - 1) = k by omega]

theorem mellin_Hq_odd {L n k : ℕ} (hL : Odd L) (hL1 : 1 ≤ L) (hk2 : 2 ≤ k) (hk : n + 2 = L + k) {x : ℝ} :
    ∫ Z in Ioi (0 : ℝ), Z ^ n * Hq L x Z = (n.factorial : ℝ) / (2 * π) ^ (n + 1) * zr (n + 1) * fS k x := by
  have hL' : ¬ Even L := Nat.not_even_iff_odd.mpr hL
  have e : ∀ Z : ℝ, Z ^ n * Hq L x Z = Z ^ n * qs (L - 1) 0 x Z := fun Z => by
    unfold Hq
    rw [if_neg hL']
  simp_rw [e]
  rw [mellin_qs (L - 1) 0 n (by omega) (by omega) x, Nat.sub_zero, show n + 1 - (L - 1) = k by omega]

theorem IH_2_2 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∫ Z in Ioi (0 : ℝ), Z ^ 2 * Hq 2 x Z = zr 3 * bernoulliFun 2 x / (4 * π) := by
  rw [mellin_Hq_even (L := 2) (n := 2) (k := 2) (by decide) (by norm_num) (by norm_num) (by norm_num), fC_two hx0 hx1,
    show (2 + 1 : ℕ) = 3 from rfl]
  have hf : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [hf]
  first | (field_simp; done) | (field_simp; ring)

theorem IH_4_4 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∫ Z in Ioi (0 : ℝ), Z ^ 4 * Hq 4 x Z = 3 * zr 5 * bernoulliFun 2 x / (4 * π ^ 3) := by
  rw [mellin_Hq_even (L := 4) (n := 4) (k := 2) (by decide) (by norm_num) (by norm_num) (by norm_num), fC_two hx0 hx1,
    show (4 + 1 : ℕ) = 5 from rfl]
  have hf : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [hf]
  first | (field_simp; done) | (field_simp; ring)

theorem IH_2_1 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∫ Z in Ioi (0 : ℝ), Z ^ 2 * Hq 1 x Z = zr 3 * bernoulliFun 3 x / 6 := by
  rw [mellin_Hq_odd (L := 1) (n := 2) (k := 3) (by decide) (by norm_num) (by norm_num) (by norm_num), fS_three hx0 hx1,
    show (2 + 1 : ℕ) = 3 from rfl]
  have hf : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [hf]
  first | (field_simp; done) | (field_simp; ring)

theorem IH_4_3 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∫ Z in Ioi (0 : ℝ), Z ^ 4 * Hq 3 x Z = zr 5 * bernoulliFun 3 x / (2 * π ^ 2) := by
  rw [mellin_Hq_odd (L := 3) (n := 4) (k := 3) (by decide) (by norm_num) (by norm_num) (by norm_num), fS_three hx0 hx1,
    show (4 + 1 : ℕ) = 5 from rfl]
  have hf : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [hf]
  first | (field_simp; done) | (field_simp; ring)

theorem IH_6_5 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∫ Z in Ioi (0 : ℝ), Z ^ 6 * Hq 5 x Z = 15 * zr 7 * bernoulliFun 3 x / (4 * π ^ 4) := by
  rw [mellin_Hq_odd (L := 5) (n := 6) (k := 3) (by decide) (by norm_num) (by norm_num) (by norm_num), fS_three hx0 hx1,
    show (6 + 1 : ℕ) = 7 from rfl]
  have hf : ((Nat.factorial 6 : ℕ) : ℝ) = 720 := by norm_num [Nat.factorial]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [hf]
  first | (field_simp; done) | (field_simp; ring)

theorem IH_4_1 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∫ Z in Ioi (0 : ℝ), Z ^ 4 * Hq 1 x Z = -(zr 5 * bernoulliFun 5 x / 10) := by
  rw [mellin_Hq_odd (L := 1) (n := 4) (k := 5) (by decide) (by norm_num) (by norm_num) (by norm_num), fS_five hx0 hx1,
    show (4 + 1 : ℕ) = 5 from rfl]
  have hf : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [hf]
  first | (field_simp; done) | (field_simp; ring)

theorem IH_6_3 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∫ Z in Ioi (0 : ℝ), Z ^ 6 * Hq 3 x Z = -(3 * zr 7 * bernoulliFun 5 x / (4 * π ^ 2)) := by
  rw [mellin_Hq_odd (L := 3) (n := 6) (k := 5) (by decide) (by norm_num) (by norm_num) (by norm_num), fS_five hx0 hx1,
    show (6 + 1 : ℕ) = 7 from rfl]
  have hf : ((Nat.factorial 6 : ℕ) : ℝ) = 720 := by norm_num [Nat.factorial]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [hf]
  first | (field_simp; done) | (field_simp; ring)

/-! ### Constants -/

theorem cl_two : cl 2 = -(4 * π ^ 2) := by
  have h : cl 2 = -(2 * π * sK 1 / ((1 : ℕ) : ℝ)) * cl 1 := rfl
  have h1 : cl 1 = 2 * π := rfl
  rw [h, h1, sK_one]
  push_cast
  ring

theorem cl_three : cl 3 = -(4 * π ^ 3) := by
  have h : cl 3 = -(2 * π * sK 2 / ((2 : ℕ) : ℝ)) * cl 2 := rfl
  rw [h, cl_two, sK_two]
  push_cast
  ring

theorem cl_four : cl 4 = 8 * π ^ 4 / 3 := by
  have h : cl 4 = -(2 * π * sK 3 / ((3 : ℕ) : ℝ)) * cl 3 := rfl
  rw [h, cl_three, sK_three]
  push_cast
  ring

theorem zr_two : zr 2 = π ^ 2 / 6 := by
  have hs := hasSum_zeta_two
  have e : ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 = (1 : ℝ) / ((0 : ℕ) : ℝ) ^ 2 + ∑' n : ℕ, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 :=
    hs.summable.tsum_eq_zero_add
  have h0 : (1 : ℝ) / ((0 : ℕ) : ℝ) ^ 2 = 0 := by simp
  rw [hs.tsum_eq, h0, zero_add] at e
  push_cast at e
  unfold zr
  exact e.symm

theorem zr_four : zr 4 = π ^ 4 / 90 := by
  have hs := hasSum_zeta_four
  have e : ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 4 = (1 : ℝ) / ((0 : ℕ) : ℝ) ^ 4 + ∑' n : ℕ, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 4 :=
    hs.summable.tsum_eq_zero_add
  have h0 : (1 : ℝ) / ((0 : ℕ) : ℝ) ^ 4 = 0 := by simp
  rw [hs.tsum_eq, h0, zero_add] at e
  push_cast at e
  unfold zr
  exact e.symm

theorem kap0_two : kap0 2 = -1 / 12 := by
  unfold kap0
  rw [neg_div, bernoulli_two_div]
  norm_num

theorem kap0_four : kap0 4 = 1 / 120 := by
  unfold kap0
  rw [neg_div, bernoulli_four_div]
  norm_num

/-! ### `M*` of the second letters, divided by `1 - k` -/

theorem D_lO3 {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    Mstar (lO 3 β) (2 - ((2 : ℕ) : ℤ)) / (1 - ((2 : ℕ) : ℝ)) = -(zr 3 * kap 1 β / (2 * π ^ 2)) := by
  rw [show (2 : ℤ) - ((2 : ℕ) : ℤ) = 0 by norm_num, Mstar_lO_zero (l := 3) (by norm_num) (by decide) hβ0 hβ1]
  have hk : kap 1 β = Real.cot (π * β) / 2 := rfl
  rw [hk, show (3 - 1 : ℕ) = 2 from rfl, show (2 / 2 : ℕ) = 1 from rfl]
  have hf : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [hf]
  push_cast
  first | (field_simp; done) | (field_simp; ring)

theorem D_lO5 {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    Mstar (lO 5 β) (2 - ((2 : ℕ) : ℤ)) / (1 - ((2 : ℕ) : ℝ)) = 3 * zr 5 * kap 1 β / (2 * π ^ 4) := by
  rw [show (2 : ℤ) - ((2 : ℕ) : ℤ) = 0 by norm_num, Mstar_lO_zero (l := 5) (by norm_num) (by decide) hβ0 hβ1]
  have hk : kap 1 β = Real.cot (π * β) / 2 := rfl
  rw [hk, show (5 - 1 : ℕ) = 4 from rfl, show (4 / 2 : ℕ) = 2 from rfl]
  have hf : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [hf]
  push_cast
  first | (field_simp; done) | (field_simp; ring)

theorem Mstar_lE_m1 {l : ℕ} (hl : 2 ≤ l) (he : Even l) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    Mstar (lE l β) (2 - ((3 : ℕ) : ℤ))
      = -((-1) ^ (l / 2)) * ((l.factorial : ℝ) / (2 * π) ^ (l + 1) * zr (l + 1)) * (-(4 * π ^ 2) * kap 2 β) := by
  rw [show (2 : ℤ) - ((3 : ℕ) : ℤ) = -((1 : ℕ) : ℤ) by norm_num, Mstar_lE_neg (r := 1) hl he hβ0 hβ1 le_rfl odd_one,
    latS_eq 1 hβ0 hβ1, show 1 + l - 1 = l by omega, show (1 + 1 : ℕ) = 2 from rfl, cl_two]

theorem Mstar_lE_m3 {l : ℕ} (hl : 2 ≤ l) (he : Even l) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    Mstar (lE l β) (2 - ((5 : ℕ) : ℤ))
      = -((-1) ^ (l / 2)) * (((l + 2).factorial : ℝ) / (2 * π) ^ (l + 2 + 1) * zr (l + 2 + 1))
        * (8 * π ^ 4 / 3 * kap 4 β) := by
  rw [show (2 : ℤ) - ((5 : ℕ) : ℤ) = -((3 : ℕ) : ℤ) by norm_num, Mstar_lE_neg (r := 3) hl he hβ0 hβ1 (by norm_num) (by decide),
    latS_eq 3 hβ0 hβ1, show 3 + l - 1 = l + 2 by omega, show (3 + 1 : ℕ) = 4 from rfl, cl_four]

theorem D_lE2_m1 {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    Mstar (lE 2 β) (2 - ((3 : ℕ) : ℤ)) / (1 - ((3 : ℕ) : ℝ)) = zr 3 * kap 2 β / (2 * π) := by
  rw [Mstar_lE_m1 (l := 2) (by norm_num) (by decide) hβ0 hβ1, show (2 / 2 : ℕ) = 1 from rfl, show (2 + 1 : ℕ) = 3 from rfl]
  have hf : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [hf]
  push_cast
  first | (field_simp; done) | (field_simp; ring)

theorem D_lE4_m1 {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    Mstar (lE 4 β) (2 - ((3 : ℕ) : ℤ)) / (1 - ((3 : ℕ) : ℝ)) = -(3 * zr 5 * kap 2 β / (2 * π ^ 3)) := by
  rw [Mstar_lE_m1 (l := 4) (by norm_num) (by decide) hβ0 hβ1, show (4 / 2 : ℕ) = 2 from rfl, show (4 + 1 : ℕ) = 5 from rfl]
  have hf : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [hf]
  push_cast
  first | (field_simp; done) | (field_simp; ring)

theorem D_lE6_m1 {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    Mstar (lE 6 β) (2 - ((3 : ℕ) : ℤ)) / (1 - ((3 : ℕ) : ℝ)) = 45 * zr 7 * kap 2 β / (4 * π ^ 5) := by
  rw [Mstar_lE_m1 (l := 6) (by norm_num) (by decide) hβ0 hβ1, show (6 / 2 : ℕ) = 3 from rfl, show (6 + 1 : ℕ) = 7 from rfl]
  have hf : ((Nat.factorial 6 : ℕ) : ℝ) = 720 := by norm_num [Nat.factorial]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [hf]
  push_cast
  first | (field_simp; done) | (field_simp; ring)

theorem D_lE2_m3 {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    Mstar (lE 2 β) (2 - ((5 : ℕ) : ℤ)) / (1 - ((5 : ℕ) : ℝ)) = -(zr 5 * kap 4 β / (2 * π)) := by
  rw [Mstar_lE_m3 (l := 2) (by norm_num) (by decide) hβ0 hβ1, show (2 / 2 : ℕ) = 1 from rfl, show (2 + 2 : ℕ) = 4 from rfl,
    show (4 + 1 : ℕ) = 5 from rfl]
  have hf : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [hf]
  push_cast
  first | (field_simp; done) | (field_simp; ring)

theorem D_lE4_m3 {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    Mstar (lE 4 β) (2 - ((5 : ℕ) : ℤ)) / (1 - ((5 : ℕ) : ℝ)) = 15 * zr 7 * kap 4 β / (4 * π ^ 3) := by
  rw [Mstar_lE_m3 (l := 4) (by norm_num) (by decide) hβ0 hβ1, show (4 / 2 : ℕ) = 2 from rfl, show (4 + 2 : ℕ) = 6 from rfl,
    show (6 + 1 : ℕ) = 7 from rfl]
  have hf : ((Nat.factorial 6 : ℕ) : ℝ) = 720 := by norm_num [Nat.factorial]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [hf]
  push_cast
  first | (field_simp; done) | (field_simp; ring)

theorem D_lE40_m1 : Mstar (lE 4 0) (2 - ((3 : ℕ) : ℤ)) / (1 - ((3 : ℕ) : ℝ)) = zr 5 / (8 * π ^ 3) := by
  rw [show (2 : ℤ) - ((3 : ℕ) : ℤ) = -((1 : ℕ) : ℤ) by norm_num, Mstar_lE_four_zero_neg (r := 1) le_rfl,
    show (1 + 3 : ℕ) = 4 from rfl, show (1 + 1 : ℕ) = 2 from rfl, show (4 + 1 : ℕ) = 5 from rfl, zr_two]
  have hf : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [hf]
  push_cast
  first | (field_simp; done) | (field_simp; ring)

theorem D_lE60_m1 : Mstar (lE 6 0) (2 - ((3 : ℕ) : ℤ)) / (1 - ((3 : ℕ) : ℝ)) = -(15 * zr 7 / (16 * π ^ 5)) := by
  rw [show (2 : ℤ) - ((3 : ℕ) : ℤ) = -((1 : ℕ) : ℤ) by norm_num, Mstar_lE_six_zero_neg (r := 1) le_rfl,
    show (1 + 5 : ℕ) = 6 from rfl, show (1 + 1 : ℕ) = 2 from rfl, show (6 + 1 : ℕ) = 7 from rfl, zr_two]
  have hf : ((Nat.factorial 6 : ℕ) : ℝ) = 720 := by norm_num [Nat.factorial]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [hf]
  push_cast
  first | (field_simp; done) | (field_simp; ring)

theorem D_lE40_m3 : Mstar (lE 4 0) (2 - ((5 : ℕ) : ℤ)) / (1 - ((5 : ℕ) : ℝ)) = zr 7 / (32 * π ^ 3) := by
  rw [show (2 : ℤ) - ((5 : ℕ) : ℤ) = -((3 : ℕ) : ℤ) by norm_num, Mstar_lE_four_zero_neg (r := 3) (by norm_num),
    show (3 + 3 : ℕ) = 6 from rfl, show (3 + 1 : ℕ) = 4 from rfl, show (6 + 1 : ℕ) = 7 from rfl, zr_four]
  have hf : ((Nat.factorial 6 : ℕ) : ℝ) = 720 := by norm_num [Nat.factorial]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [hf]
  push_cast
  first | (field_simp; done) | (field_simp; ring)

/-! ### The words -/

/-- Word 1: `A + D = 0`. -/
theorem AD1 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    (-1) ^ 1 / π * (-((-1 : ℝ) * (kap 1 (3 * t) * ∫ Z in Ioi (0 : ℝ), Z ^ 2 * Hq 2 (3 * t) Z)))
      + (-1) ^ 1 * (bernoulliFun 2 (3 * t) / ((2 : ℕ) : ℝ)) * (Mstar (lO 3 (3 * t)) (2 - ((2 : ℕ) : ℤ)) / (1 - ((2 : ℕ) : ℝ))) = 0 := by
  have hα0 : (0 : ℝ) ≤ 3 * t := by linarith
  have hα1 : 3 * t ≤ (1 : ℝ) := by linarith
  have hβ0 : (0 : ℝ) < 3 * t := by linarith
  have hβ1 : 3 * t < (1 : ℝ) := by linarith
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [IH_2_2 hα0 hα1, D_lO3 hβ0 hβ1]
  push_cast
  first | (field_simp; done) | (field_simp; ring) | ring

/-- The single-letter part of word 1 in closed form. -/
noncomputable def Rw1 (t : ℝ) : ℝ :=
  (-1) ^ 1 / π * (-(1 / (2 * π)) * (∫ Z in Ioi (0 : ℝ), Z ^ 1 * Hq 1 (3 * t) Z))

theorem sw_closed_1 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) : sw1 t = Rw1 t := by
  have h := AD1 ht0 ht1
  unfold sw1 Rw1
  linear_combination h

/-- Word 2: `A + D = 0`. -/
theorem AD2 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    (-1) ^ 1 / π * (-((1 : ℝ) * (kap 2 (3 * t) * ∫ Z in Ioi (0 : ℝ), Z ^ 2 * Hq 1 (3 * t) Z)))
      + (-1) ^ 1 * (bernoulliFun 3 (3 * t) / ((3 : ℕ) : ℝ)) * (Mstar (lE 2 (3 * t)) (2 - ((3 : ℕ) : ℤ)) / (1 - ((3 : ℕ) : ℝ))) = 0 := by
  have hα0 : (0 : ℝ) ≤ 3 * t := by linarith
  have hα1 : 3 * t ≤ (1 : ℝ) := by linarith
  have hβ0 : (0 : ℝ) < 3 * t := by linarith
  have hβ1 : 3 * t < (1 : ℝ) := by linarith
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [IH_2_1 hα0 hα1, D_lE2_m1 hβ0 hβ1]
  push_cast
  first | (field_simp; done) | (field_simp; ring) | ring

/-- The single-letter part of word 2 in closed form. -/
noncomputable def Rw2 (t : ℝ) : ℝ :=
  (-1) ^ 1 / π * (((3 * t) - 1 / 2) * (∫ Z in Ioi (0 : ℝ), Z ^ 1 * Hq 2 (3 * t) Z))
  - (bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ) * (fS 2 (3 * t) / (4 * π ^ 2))

theorem sw_closed_2 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) : sw2 t = Rw2 t := by
  have h := AD2 ht0 ht1
  have hα0 : (0 : ℝ) < 3 * t := by linarith
  have hα1 : 3 * t < (1 : ℝ) := by linarith
  have h3 := Mstar_lO_three_two hα0 hα1
  unfold sw2 Rw2
  rw [h3]
  linear_combination h

/-- Word 3: `A + D = 0`. -/
theorem AD3 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    (-1) ^ 1 / π * (-((1 : ℝ) * (kap 1 t * ∫ Z in Ioi (0 : ℝ), Z ^ 4 * Hq 4 t Z)))
      + (-1) ^ 1 * (bernoulliFun 2 t / ((2 : ℕ) : ℝ)) * (Mstar (lO 5 t) (2 - ((2 : ℕ) : ℤ)) / (1 - ((2 : ℕ) : ℝ))) = 0 := by
  have hα0 : (0 : ℝ) ≤ t := by linarith
  have hα1 : t ≤ (1 : ℝ) := by linarith
  have hβ0 : (0 : ℝ) < t := by linarith
  have hβ1 : t < (1 : ℝ) := by linarith
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [IH_4_4 hα0 hα1, D_lO5 hβ0 hβ1]
  push_cast
  first | (field_simp; done) | (field_simp; ring) | ring

/-- The single-letter part of word 3 in closed form. -/
noncomputable def Rw3 (t : ℝ) : ℝ :=
  0

theorem sw_closed_3 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) : sw3 t = Rw3 t := by
  have h := AD3 ht0 ht1
  unfold sw3 Rw3
  linear_combination h

/-- Word 4: `A + D = 0`. -/
theorem AD4 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    (-1) ^ 1 / π * (-((1 : ℝ) * (kap 1 (2 * t) * ∫ Z in Ioi (0 : ℝ), Z ^ 4 * Hq 4 t Z)))
      + (-1) ^ 1 * (bernoulliFun 2 t / ((2 : ℕ) : ℝ)) * (Mstar (lO 5 (2 * t)) (2 - ((2 : ℕ) : ℤ)) / (1 - ((2 : ℕ) : ℝ))) = 0 := by
  have hα0 : (0 : ℝ) ≤ t := by linarith
  have hα1 : t ≤ (1 : ℝ) := by linarith
  have hβ0 : (0 : ℝ) < 2 * t := by linarith
  have hβ1 : 2 * t < (1 : ℝ) := by linarith
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [IH_4_4 hα0 hα1, D_lO5 hβ0 hβ1]
  push_cast
  first | (field_simp; done) | (field_simp; ring) | ring

/-- The single-letter part of word 4 in closed form. -/
noncomputable def Rw4 (t : ℝ) : ℝ :=
  0

theorem sw_closed_4 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) : sw4 t = Rw4 t := by
  have h := AD4 ht0 ht1
  unfold sw4 Rw4
  linear_combination h

/-- Word 5: `A + D = 0`. -/
theorem AD5 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    (-1) ^ 1 / π * (-((1 : ℝ) * (kap 1 (3 * t) * ∫ Z in Ioi (0 : ℝ), Z ^ 4 * Hq 4 t Z)))
      + (-1) ^ 1 * (bernoulliFun 2 t / ((2 : ℕ) : ℝ)) * (Mstar (lO 5 (3 * t)) (2 - ((2 : ℕ) : ℤ)) / (1 - ((2 : ℕ) : ℝ))) = 0 := by
  have hα0 : (0 : ℝ) ≤ t := by linarith
  have hα1 : t ≤ (1 : ℝ) := by linarith
  have hβ0 : (0 : ℝ) < 3 * t := by linarith
  have hβ1 : 3 * t < (1 : ℝ) := by linarith
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [IH_4_4 hα0 hα1, D_lO5 hβ0 hβ1]
  push_cast
  first | (field_simp; done) | (field_simp; ring) | ring

/-- The single-letter part of word 5 in closed form. -/
noncomputable def Rw5 (t : ℝ) : ℝ :=
  0

theorem sw_closed_5 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) : sw5 t = Rw5 t := by
  have h := AD5 ht0 ht1
  unfold sw5 Rw5
  linear_combination h

/-- Word 6: `A + D = 0`. -/
theorem AD6 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    (-1) ^ 1 / π * (-((1 : ℝ) * (kap 1 t * ∫ Z in Ioi (0 : ℝ), Z ^ 4 * Hq 4 (3 * t) Z)))
      + (-1) ^ 1 * (bernoulliFun 2 (3 * t) / ((2 : ℕ) : ℝ)) * (Mstar (lO 5 t) (2 - ((2 : ℕ) : ℤ)) / (1 - ((2 : ℕ) : ℝ))) = 0 := by
  have hα0 : (0 : ℝ) ≤ 3 * t := by linarith
  have hα1 : 3 * t ≤ (1 : ℝ) := by linarith
  have hβ0 : (0 : ℝ) < t := by linarith
  have hβ1 : t < (1 : ℝ) := by linarith
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [IH_4_4 hα0 hα1, D_lO5 hβ0 hβ1]
  push_cast
  first | (field_simp; done) | (field_simp; ring) | ring

/-- The single-letter part of word 6 in closed form. -/
noncomputable def Rw6 (t : ℝ) : ℝ :=
  0

theorem sw_closed_6 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) : sw6 t = Rw6 t := by
  have h := AD6 ht0 ht1
  unfold sw6 Rw6
  linear_combination h

/-- Word 7: `A + D = 0`. -/
theorem AD7 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    (-1) ^ 1 / π * (-((1 : ℝ) * (kap 1 (2 * t) * ∫ Z in Ioi (0 : ℝ), Z ^ 4 * Hq 4 (3 * t) Z)))
      + (-1) ^ 1 * (bernoulliFun 2 (3 * t) / ((2 : ℕ) : ℝ)) * (Mstar (lO 5 (2 * t)) (2 - ((2 : ℕ) : ℤ)) / (1 - ((2 : ℕ) : ℝ))) = 0 := by
  have hα0 : (0 : ℝ) ≤ 3 * t := by linarith
  have hα1 : 3 * t ≤ (1 : ℝ) := by linarith
  have hβ0 : (0 : ℝ) < 2 * t := by linarith
  have hβ1 : 2 * t < (1 : ℝ) := by linarith
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [IH_4_4 hα0 hα1, D_lO5 hβ0 hβ1]
  push_cast
  first | (field_simp; done) | (field_simp; ring) | ring

/-- The single-letter part of word 7 in closed form. -/
noncomputable def Rw7 (t : ℝ) : ℝ :=
  0

theorem sw_closed_7 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) : sw7 t = Rw7 t := by
  have h := AD7 ht0 ht1
  unfold sw7 Rw7
  linear_combination h

/-- Word 8: `A + D = 0`. -/
theorem AD8 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    (-1) ^ 1 / π * (-((-1 : ℝ) * (kap0 2 * ∫ Z in Ioi (0 : ℝ), Z ^ 4 * Hq 3 t Z)))
      + (-1) ^ 1 * (bernoulliFun 3 t / ((3 : ℕ) : ℝ)) * (Mstar (lE 4 0) (2 - ((3 : ℕ) : ℤ)) / (1 - ((3 : ℕ) : ℝ))) = 0 := by
  have hα0 : (0 : ℝ) ≤ t := by linarith
  have hα1 : t ≤ (1 : ℝ) := by linarith
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [IH_4_3 hα0 hα1, D_lE40_m1, kap0_two]
  push_cast
  first | (field_simp; done) | (field_simp; ring) | ring

/-- The single-letter part of word 8 in closed form. -/
noncomputable def Rw8 (t : ℝ) : ℝ :=
  - (bernoulli 4 : ℝ) / ((4 : ℕ) : ℝ) * (fS 2 t / (4 * π ^ 2))

theorem sw_closed_8 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) : sw8 t = Rw8 t := by
  have h := AD8 ht0 ht1
  have hα0 : (0 : ℝ) < t := by linarith
  have hα1 : t < (1 : ℝ) := by linarith
  have h3 := Mstar_lO_three_two hα0 hα1
  unfold sw8 Rw8
  rw [h3]
  linear_combination h

/-- Word 9: `A + D = 0`. -/
theorem AD9 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    (-1) ^ 1 / π * (-((-1 : ℝ) * (kap 2 t * ∫ Z in Ioi (0 : ℝ), Z ^ 4 * Hq 3 t Z)))
      + (-1) ^ 1 * (bernoulliFun 3 t / ((3 : ℕ) : ℝ)) * (Mstar (lE 4 t) (2 - ((3 : ℕ) : ℤ)) / (1 - ((3 : ℕ) : ℝ))) = 0 := by
  have hα0 : (0 : ℝ) ≤ t := by linarith
  have hα1 : t ≤ (1 : ℝ) := by linarith
  have hβ0 : (0 : ℝ) < t := by linarith
  have hβ1 : t < (1 : ℝ) := by linarith
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [IH_4_3 hα0 hα1, D_lE4_m1 hβ0 hβ1]
  push_cast
  first | (field_simp; done) | (field_simp; ring) | ring

/-- The single-letter part of word 9 in closed form. -/
noncomputable def Rw9 (t : ℝ) : ℝ :=
  - (bernoulli 4 : ℝ) / ((4 : ℕ) : ℝ) * (fS 2 t / (4 * π ^ 2))

theorem sw_closed_9 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) : sw9 t = Rw9 t := by
  have h := AD9 ht0 ht1
  have hα0 : (0 : ℝ) < t := by linarith
  have hα1 : t < (1 : ℝ) := by linarith
  have h3 := Mstar_lO_three_two hα0 hα1
  unfold sw9 Rw9
  rw [h3]
  linear_combination h

/-- Word 10: `A + D = 0`. -/
theorem AD10 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    (-1) ^ 1 / π * (-((-1 : ℝ) * (kap 2 (2 * t) * ∫ Z in Ioi (0 : ℝ), Z ^ 4 * Hq 3 t Z)))
      + (-1) ^ 1 * (bernoulliFun 3 t / ((3 : ℕ) : ℝ)) * (Mstar (lE 4 (2 * t)) (2 - ((3 : ℕ) : ℤ)) / (1 - ((3 : ℕ) : ℝ))) = 0 := by
  have hα0 : (0 : ℝ) ≤ t := by linarith
  have hα1 : t ≤ (1 : ℝ) := by linarith
  have hβ0 : (0 : ℝ) < 2 * t := by linarith
  have hβ1 : 2 * t < (1 : ℝ) := by linarith
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [IH_4_3 hα0 hα1, D_lE4_m1 hβ0 hβ1]
  push_cast
  first | (field_simp; done) | (field_simp; ring) | ring

/-- The single-letter part of word 10 in closed form. -/
noncomputable def Rw10 (t : ℝ) : ℝ :=
  - (bernoulli 4 : ℝ) / ((4 : ℕ) : ℝ) * (fS 2 t / (4 * π ^ 2))

theorem sw_closed_10 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) : sw10 t = Rw10 t := by
  have h := AD10 ht0 ht1
  have hα0 : (0 : ℝ) < t := by linarith
  have hα1 : t < (1 : ℝ) := by linarith
  have h3 := Mstar_lO_three_two hα0 hα1
  unfold sw10 Rw10
  rw [h3]
  linear_combination h

/-- Word 11: `A + D = 0`. -/
theorem AD11 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    (-1) ^ 1 / π * (-((-1 : ℝ) * (kap 2 (3 * t) * ∫ Z in Ioi (0 : ℝ), Z ^ 4 * Hq 3 t Z)))
      + (-1) ^ 1 * (bernoulliFun 3 t / ((3 : ℕ) : ℝ)) * (Mstar (lE 4 (3 * t)) (2 - ((3 : ℕ) : ℤ)) / (1 - ((3 : ℕ) : ℝ))) = 0 := by
  have hα0 : (0 : ℝ) ≤ t := by linarith
  have hα1 : t ≤ (1 : ℝ) := by linarith
  have hβ0 : (0 : ℝ) < 3 * t := by linarith
  have hβ1 : 3 * t < (1 : ℝ) := by linarith
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [IH_4_3 hα0 hα1, D_lE4_m1 hβ0 hβ1]
  push_cast
  first | (field_simp; done) | (field_simp; ring) | ring

/-- The single-letter part of word 11 in closed form. -/
noncomputable def Rw11 (t : ℝ) : ℝ :=
  - (bernoulli 4 : ℝ) / ((4 : ℕ) : ℝ) * (fS 2 t / (4 * π ^ 2))

theorem sw_closed_11 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) : sw11 t = Rw11 t := by
  have h := AD11 ht0 ht1
  have hα0 : (0 : ℝ) < t := by linarith
  have hα1 : t < (1 : ℝ) := by linarith
  have h3 := Mstar_lO_three_two hα0 hα1
  unfold sw11 Rw11
  rw [h3]
  linear_combination h

/-- Word 12: `A + D = 0`. -/
theorem AD12 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    (-1) ^ 1 / π * (-((-1 : ℝ) * (kap0 2 * ∫ Z in Ioi (0 : ℝ), Z ^ 4 * Hq 3 (2 * t) Z)))
      + (-1) ^ 1 * (bernoulliFun 3 (2 * t) / ((3 : ℕ) : ℝ)) * (Mstar (lE 4 0) (2 - ((3 : ℕ) : ℤ)) / (1 - ((3 : ℕ) : ℝ))) = 0 := by
  have hα0 : (0 : ℝ) ≤ 2 * t := by linarith
  have hα1 : 2 * t ≤ (1 : ℝ) := by linarith
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [IH_4_3 hα0 hα1, D_lE40_m1, kap0_two]
  push_cast
  first | (field_simp; done) | (field_simp; ring) | ring

/-- The single-letter part of word 12 in closed form. -/
noncomputable def Rw12 (t : ℝ) : ℝ :=
  - (bernoulli 4 : ℝ) / ((4 : ℕ) : ℝ) * (fS 2 (2 * t) / (4 * π ^ 2))

theorem sw_closed_12 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) : sw12 t = Rw12 t := by
  have h := AD12 ht0 ht1
  have hα0 : (0 : ℝ) < 2 * t := by linarith
  have hα1 : 2 * t < (1 : ℝ) := by linarith
  have h3 := Mstar_lO_three_two hα0 hα1
  unfold sw12 Rw12
  rw [h3]
  linear_combination h

/-- Word 13: `A + D = 0`. -/
theorem AD13 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    (-1) ^ 1 / π * (-((-1 : ℝ) * (kap 2 t * ∫ Z in Ioi (0 : ℝ), Z ^ 4 * Hq 3 (2 * t) Z)))
      + (-1) ^ 1 * (bernoulliFun 3 (2 * t) / ((3 : ℕ) : ℝ)) * (Mstar (lE 4 t) (2 - ((3 : ℕ) : ℤ)) / (1 - ((3 : ℕ) : ℝ))) = 0 := by
  have hα0 : (0 : ℝ) ≤ 2 * t := by linarith
  have hα1 : 2 * t ≤ (1 : ℝ) := by linarith
  have hβ0 : (0 : ℝ) < t := by linarith
  have hβ1 : t < (1 : ℝ) := by linarith
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [IH_4_3 hα0 hα1, D_lE4_m1 hβ0 hβ1]
  push_cast
  first | (field_simp; done) | (field_simp; ring) | ring

/-- The single-letter part of word 13 in closed form. -/
noncomputable def Rw13 (t : ℝ) : ℝ :=
  - (bernoulli 4 : ℝ) / ((4 : ℕ) : ℝ) * (fS 2 (2 * t) / (4 * π ^ 2))

theorem sw_closed_13 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) : sw13 t = Rw13 t := by
  have h := AD13 ht0 ht1
  have hα0 : (0 : ℝ) < 2 * t := by linarith
  have hα1 : 2 * t < (1 : ℝ) := by linarith
  have h3 := Mstar_lO_three_two hα0 hα1
  unfold sw13 Rw13
  rw [h3]
  linear_combination h

/-- Word 14: `A + D = 0`. -/
theorem AD14 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    (-1) ^ 1 / π * (-((-1 : ℝ) * (kap 2 (2 * t) * ∫ Z in Ioi (0 : ℝ), Z ^ 4 * Hq 3 (2 * t) Z)))
      + (-1) ^ 1 * (bernoulliFun 3 (2 * t) / ((3 : ℕ) : ℝ)) * (Mstar (lE 4 (2 * t)) (2 - ((3 : ℕ) : ℤ)) / (1 - ((3 : ℕ) : ℝ))) = 0 := by
  have hα0 : (0 : ℝ) ≤ 2 * t := by linarith
  have hα1 : 2 * t ≤ (1 : ℝ) := by linarith
  have hβ0 : (0 : ℝ) < 2 * t := by linarith
  have hβ1 : 2 * t < (1 : ℝ) := by linarith
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [IH_4_3 hα0 hα1, D_lE4_m1 hβ0 hβ1]
  push_cast
  first | (field_simp; done) | (field_simp; ring) | ring

/-- The single-letter part of word 14 in closed form. -/
noncomputable def Rw14 (t : ℝ) : ℝ :=
  - (bernoulli 4 : ℝ) / ((4 : ℕ) : ℝ) * (fS 2 (2 * t) / (4 * π ^ 2))

theorem sw_closed_14 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) : sw14 t = Rw14 t := by
  have h := AD14 ht0 ht1
  have hα0 : (0 : ℝ) < 2 * t := by linarith
  have hα1 : 2 * t < (1 : ℝ) := by linarith
  have h3 := Mstar_lO_three_two hα0 hα1
  unfold sw14 Rw14
  rw [h3]
  linear_combination h

/-- Word 15: `A + D = 0`. -/
theorem AD15 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    (-1) ^ 1 / π * (-((-1 : ℝ) * (kap 2 (3 * t) * ∫ Z in Ioi (0 : ℝ), Z ^ 4 * Hq 3 (2 * t) Z)))
      + (-1) ^ 1 * (bernoulliFun 3 (2 * t) / ((3 : ℕ) : ℝ)) * (Mstar (lE 4 (3 * t)) (2 - ((3 : ℕ) : ℤ)) / (1 - ((3 : ℕ) : ℝ))) = 0 := by
  have hα0 : (0 : ℝ) ≤ 2 * t := by linarith
  have hα1 : 2 * t ≤ (1 : ℝ) := by linarith
  have hβ0 : (0 : ℝ) < 3 * t := by linarith
  have hβ1 : 3 * t < (1 : ℝ) := by linarith
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [IH_4_3 hα0 hα1, D_lE4_m1 hβ0 hβ1]
  push_cast
  first | (field_simp; done) | (field_simp; ring) | ring

/-- The single-letter part of word 15 in closed form. -/
noncomputable def Rw15 (t : ℝ) : ℝ :=
  - (bernoulli 4 : ℝ) / ((4 : ℕ) : ℝ) * (fS 2 (2 * t) / (4 * π ^ 2))

theorem sw_closed_15 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) : sw15 t = Rw15 t := by
  have h := AD15 ht0 ht1
  have hα0 : (0 : ℝ) < 2 * t := by linarith
  have hα1 : 2 * t < (1 : ℝ) := by linarith
  have h3 := Mstar_lO_three_two hα0 hα1
  unfold sw15 Rw15
  rw [h3]
  linear_combination h

/-- Word 16: `A + D = 0`. -/
theorem AD16 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    (-1) ^ 2 / π * (-((1 : ℝ) * (kap 4 (3 * t) * ∫ Z in Ioi (0 : ℝ), Z ^ 4 * Hq 1 t Z)))
      + (-1) ^ 2 * (bernoulliFun 5 t / ((5 : ℕ) : ℝ)) * (Mstar (lE 2 (3 * t)) (2 - ((5 : ℕ) : ℤ)) / (1 - ((5 : ℕ) : ℝ))) = 0 := by
  have hα0 : (0 : ℝ) ≤ t := by linarith
  have hα1 : t ≤ (1 : ℝ) := by linarith
  have hβ0 : (0 : ℝ) < 3 * t := by linarith
  have hβ1 : 3 * t < (1 : ℝ) := by linarith
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [IH_4_1 hα0 hα1, D_lE2_m3 hβ0 hβ1]
  push_cast
  first | (field_simp; done) | (field_simp; ring) | ring

/-- The single-letter part of word 16 in closed form. -/
noncomputable def Rw16 (t : ℝ) : ℝ :=
  (-1) ^ 2 / π * ((t - 1 / 2) * (∫ Z in Ioi (0 : ℝ), Z ^ 3 * Hq 4 (3 * t) Z))

theorem sw_closed_16 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) : sw16 t = Rw16 t := by
  have h := AD16 ht0 ht1
  have hα0 : (0 : ℝ) < t := by linarith
  have hα1 : t < (1 : ℝ) := by linarith
  have h3 := Mstar_lO_five_two hα0 hα1
  unfold sw16 Rw16
  rw [h3]
  linear_combination h

/-- Word 17: `A + D = 0`. -/
theorem AD17 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    (-1) ^ 2 / π * (-((1 : ℝ) * (kap 4 (3 * t) * ∫ Z in Ioi (0 : ℝ), Z ^ 4 * Hq 1 (2 * t) Z)))
      + (-1) ^ 2 * (bernoulliFun 5 (2 * t) / ((5 : ℕ) : ℝ)) * (Mstar (lE 2 (3 * t)) (2 - ((5 : ℕ) : ℤ)) / (1 - ((5 : ℕ) : ℝ))) = 0 := by
  have hα0 : (0 : ℝ) ≤ 2 * t := by linarith
  have hα1 : 2 * t ≤ (1 : ℝ) := by linarith
  have hβ0 : (0 : ℝ) < 3 * t := by linarith
  have hβ1 : 3 * t < (1 : ℝ) := by linarith
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [IH_4_1 hα0 hα1, D_lE2_m3 hβ0 hβ1]
  push_cast
  first | (field_simp; done) | (field_simp; ring) | ring

/-- The single-letter part of word 17 in closed form. -/
noncomputable def Rw17 (t : ℝ) : ℝ :=
  (-1) ^ 2 / π * (((2 * t) - 1 / 2) * (∫ Z in Ioi (0 : ℝ), Z ^ 3 * Hq 4 (3 * t) Z))

theorem sw_closed_17 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) : sw17 t = Rw17 t := by
  have h := AD17 ht0 ht1
  have hα0 : (0 : ℝ) < 2 * t := by linarith
  have hα1 : 2 * t < (1 : ℝ) := by linarith
  have h3 := Mstar_lO_five_two hα0 hα1
  unfold sw17 Rw17
  rw [h3]
  linear_combination h

/-- Word 18: `A + D = 0`. -/
theorem AD18 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    (-1) ^ 1 / π * (-((1 : ℝ) * (kap0 2 * ∫ Z in Ioi (0 : ℝ), Z ^ 6 * Hq 5 t Z)))
      + (-1) ^ 1 * (bernoulliFun 3 t / ((3 : ℕ) : ℝ)) * (Mstar (lE 6 0) (2 - ((3 : ℕ) : ℤ)) / (1 - ((3 : ℕ) : ℝ))) = 0 := by
  have hα0 : (0 : ℝ) ≤ t := by linarith
  have hα1 : t ≤ (1 : ℝ) := by linarith
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [IH_6_5 hα0 hα1, D_lE60_m1, kap0_two]
  push_cast
  first | (field_simp; done) | (field_simp; ring) | ring

/-- The single-letter part of word 18 in closed form. -/
noncomputable def Rw18 (t : ℝ) : ℝ :=
  - (bernoulli 6 : ℝ) / ((6 : ℕ) : ℝ) * (fS 2 t / (4 * π ^ 2))

theorem sw_closed_18 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) : sw18 t = Rw18 t := by
  have h := AD18 ht0 ht1
  have hα0 : (0 : ℝ) < t := by linarith
  have hα1 : t < (1 : ℝ) := by linarith
  have h3 := Mstar_lO_three_two hα0 hα1
  unfold sw18 Rw18
  rw [h3]
  linear_combination h

/-- Word 19: `A + D = 0`. -/
theorem AD19 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    (-1) ^ 1 / π * (-((1 : ℝ) * (kap 2 (3 * t) * ∫ Z in Ioi (0 : ℝ), Z ^ 6 * Hq 5 t Z)))
      + (-1) ^ 1 * (bernoulliFun 3 t / ((3 : ℕ) : ℝ)) * (Mstar (lE 6 (3 * t)) (2 - ((3 : ℕ) : ℤ)) / (1 - ((3 : ℕ) : ℝ))) = 0 := by
  have hα0 : (0 : ℝ) ≤ t := by linarith
  have hα1 : t ≤ (1 : ℝ) := by linarith
  have hβ0 : (0 : ℝ) < 3 * t := by linarith
  have hβ1 : 3 * t < (1 : ℝ) := by linarith
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [IH_6_5 hα0 hα1, D_lE6_m1 hβ0 hβ1]
  push_cast
  first | (field_simp; done) | (field_simp; ring) | ring

/-- The single-letter part of word 19 in closed form. -/
noncomputable def Rw19 (t : ℝ) : ℝ :=
  - (bernoulli 6 : ℝ) / ((6 : ℕ) : ℝ) * (fS 2 t / (4 * π ^ 2))

theorem sw_closed_19 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) : sw19 t = Rw19 t := by
  have h := AD19 ht0 ht1
  have hα0 : (0 : ℝ) < t := by linarith
  have hα1 : t < (1 : ℝ) := by linarith
  have h3 := Mstar_lO_three_two hα0 hα1
  unfold sw19 Rw19
  rw [h3]
  linear_combination h

/-- Word 20: `A + D = 0`. -/
theorem AD20 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    (-1) ^ 1 / π * (-((1 : ℝ) * (kap0 2 * ∫ Z in Ioi (0 : ℝ), Z ^ 6 * Hq 5 (2 * t) Z)))
      + (-1) ^ 1 * (bernoulliFun 3 (2 * t) / ((3 : ℕ) : ℝ)) * (Mstar (lE 6 0) (2 - ((3 : ℕ) : ℤ)) / (1 - ((3 : ℕ) : ℝ))) = 0 := by
  have hα0 : (0 : ℝ) ≤ 2 * t := by linarith
  have hα1 : 2 * t ≤ (1 : ℝ) := by linarith
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [IH_6_5 hα0 hα1, D_lE60_m1, kap0_two]
  push_cast
  first | (field_simp; done) | (field_simp; ring) | ring

/-- The single-letter part of word 20 in closed form. -/
noncomputable def Rw20 (t : ℝ) : ℝ :=
  - (bernoulli 6 : ℝ) / ((6 : ℕ) : ℝ) * (fS 2 (2 * t) / (4 * π ^ 2))

theorem sw_closed_20 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) : sw20 t = Rw20 t := by
  have h := AD20 ht0 ht1
  have hα0 : (0 : ℝ) < 2 * t := by linarith
  have hα1 : 2 * t < (1 : ℝ) := by linarith
  have h3 := Mstar_lO_three_two hα0 hα1
  unfold sw20 Rw20
  rw [h3]
  linear_combination h

/-- Word 21: `A + D = 0`. -/
theorem AD21 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    (-1) ^ 1 / π * (-((1 : ℝ) * (kap 2 (3 * t) * ∫ Z in Ioi (0 : ℝ), Z ^ 6 * Hq 5 (2 * t) Z)))
      + (-1) ^ 1 * (bernoulliFun 3 (2 * t) / ((3 : ℕ) : ℝ)) * (Mstar (lE 6 (3 * t)) (2 - ((3 : ℕ) : ℤ)) / (1 - ((3 : ℕ) : ℝ))) = 0 := by
  have hα0 : (0 : ℝ) ≤ 2 * t := by linarith
  have hα1 : 2 * t ≤ (1 : ℝ) := by linarith
  have hβ0 : (0 : ℝ) < 3 * t := by linarith
  have hβ1 : 3 * t < (1 : ℝ) := by linarith
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [IH_6_5 hα0 hα1, D_lE6_m1 hβ0 hβ1]
  push_cast
  first | (field_simp; done) | (field_simp; ring) | ring

/-- The single-letter part of word 21 in closed form. -/
noncomputable def Rw21 (t : ℝ) : ℝ :=
  - (bernoulli 6 : ℝ) / ((6 : ℕ) : ℝ) * (fS 2 (2 * t) / (4 * π ^ 2))

theorem sw_closed_21 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) : sw21 t = Rw21 t := by
  have h := AD21 ht0 ht1
  have hα0 : (0 : ℝ) < 2 * t := by linarith
  have hα1 : 2 * t < (1 : ℝ) := by linarith
  have h3 := Mstar_lO_three_two hα0 hα1
  unfold sw21 Rw21
  rw [h3]
  linear_combination h

/-- Word 22: `A + D = 0`. -/
theorem AD22 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    (-1) ^ 1 / π * (-((1 : ℝ) * (kap0 2 * ∫ Z in Ioi (0 : ℝ), Z ^ 6 * Hq 5 (3 * t) Z)))
      + (-1) ^ 1 * (bernoulliFun 3 (3 * t) / ((3 : ℕ) : ℝ)) * (Mstar (lE 6 0) (2 - ((3 : ℕ) : ℤ)) / (1 - ((3 : ℕ) : ℝ))) = 0 := by
  have hα0 : (0 : ℝ) ≤ 3 * t := by linarith
  have hα1 : 3 * t ≤ (1 : ℝ) := by linarith
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [IH_6_5 hα0 hα1, D_lE60_m1, kap0_two]
  push_cast
  first | (field_simp; done) | (field_simp; ring) | ring

/-- The single-letter part of word 22 in closed form. -/
noncomputable def Rw22 (t : ℝ) : ℝ :=
  - (bernoulli 6 : ℝ) / ((6 : ℕ) : ℝ) * (fS 2 (3 * t) / (4 * π ^ 2))

theorem sw_closed_22 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) : sw22 t = Rw22 t := by
  have h := AD22 ht0 ht1
  have hα0 : (0 : ℝ) < 3 * t := by linarith
  have hα1 : 3 * t < (1 : ℝ) := by linarith
  have h3 := Mstar_lO_three_two hα0 hα1
  unfold sw22 Rw22
  rw [h3]
  linear_combination h

/-- Word 23: `A + D = 0`. -/
theorem AD23 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    (-1) ^ 1 / π * (-((1 : ℝ) * (kap 2 t * ∫ Z in Ioi (0 : ℝ), Z ^ 6 * Hq 5 (3 * t) Z)))
      + (-1) ^ 1 * (bernoulliFun 3 (3 * t) / ((3 : ℕ) : ℝ)) * (Mstar (lE 6 t) (2 - ((3 : ℕ) : ℤ)) / (1 - ((3 : ℕ) : ℝ))) = 0 := by
  have hα0 : (0 : ℝ) ≤ 3 * t := by linarith
  have hα1 : 3 * t ≤ (1 : ℝ) := by linarith
  have hβ0 : (0 : ℝ) < t := by linarith
  have hβ1 : t < (1 : ℝ) := by linarith
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [IH_6_5 hα0 hα1, D_lE6_m1 hβ0 hβ1]
  push_cast
  first | (field_simp; done) | (field_simp; ring) | ring

/-- The single-letter part of word 23 in closed form. -/
noncomputable def Rw23 (t : ℝ) : ℝ :=
  - (bernoulli 6 : ℝ) / ((6 : ℕ) : ℝ) * (fS 2 (3 * t) / (4 * π ^ 2))

theorem sw_closed_23 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) : sw23 t = Rw23 t := by
  have h := AD23 ht0 ht1
  have hα0 : (0 : ℝ) < 3 * t := by linarith
  have hα1 : 3 * t < (1 : ℝ) := by linarith
  have h3 := Mstar_lO_three_two hα0 hα1
  unfold sw23 Rw23
  rw [h3]
  linear_combination h

/-- Word 24: `A + D = 0`. -/
theorem AD24 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    (-1) ^ 1 / π * (-((1 : ℝ) * (kap 2 (2 * t) * ∫ Z in Ioi (0 : ℝ), Z ^ 6 * Hq 5 (3 * t) Z)))
      + (-1) ^ 1 * (bernoulliFun 3 (3 * t) / ((3 : ℕ) : ℝ)) * (Mstar (lE 6 (2 * t)) (2 - ((3 : ℕ) : ℤ)) / (1 - ((3 : ℕ) : ℝ))) = 0 := by
  have hα0 : (0 : ℝ) ≤ 3 * t := by linarith
  have hα1 : 3 * t ≤ (1 : ℝ) := by linarith
  have hβ0 : (0 : ℝ) < 2 * t := by linarith
  have hβ1 : 2 * t < (1 : ℝ) := by linarith
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [IH_6_5 hα0 hα1, D_lE6_m1 hβ0 hβ1]
  push_cast
  first | (field_simp; done) | (field_simp; ring) | ring

/-- The single-letter part of word 24 in closed form. -/
noncomputable def Rw24 (t : ℝ) : ℝ :=
  - (bernoulli 6 : ℝ) / ((6 : ℕ) : ℝ) * (fS 2 (3 * t) / (4 * π ^ 2))

theorem sw_closed_24 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) : sw24 t = Rw24 t := by
  have h := AD24 ht0 ht1
  have hα0 : (0 : ℝ) < 3 * t := by linarith
  have hα1 : 3 * t < (1 : ℝ) := by linarith
  have h3 := Mstar_lO_three_two hα0 hα1
  unfold sw24 Rw24
  rw [h3]
  linear_combination h

/-- Word 25: `A + D = 0`. -/
theorem AD25 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    (-1) ^ 1 / π * (-((1 : ℝ) * (kap 2 (3 * t) * ∫ Z in Ioi (0 : ℝ), Z ^ 6 * Hq 5 (3 * t) Z)))
      + (-1) ^ 1 * (bernoulliFun 3 (3 * t) / ((3 : ℕ) : ℝ)) * (Mstar (lE 6 (3 * t)) (2 - ((3 : ℕ) : ℤ)) / (1 - ((3 : ℕ) : ℝ))) = 0 := by
  have hα0 : (0 : ℝ) ≤ 3 * t := by linarith
  have hα1 : 3 * t ≤ (1 : ℝ) := by linarith
  have hβ0 : (0 : ℝ) < 3 * t := by linarith
  have hβ1 : 3 * t < (1 : ℝ) := by linarith
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [IH_6_5 hα0 hα1, D_lE6_m1 hβ0 hβ1]
  push_cast
  first | (field_simp; done) | (field_simp; ring) | ring

/-- The single-letter part of word 25 in closed form. -/
noncomputable def Rw25 (t : ℝ) : ℝ :=
  - (bernoulli 6 : ℝ) / ((6 : ℕ) : ℝ) * (fS 2 (3 * t) / (4 * π ^ 2))

theorem sw_closed_25 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) : sw25 t = Rw25 t := by
  have h := AD25 ht0 ht1
  have hα0 : (0 : ℝ) < 3 * t := by linarith
  have hα1 : 3 * t < (1 : ℝ) := by linarith
  have h3 := Mstar_lO_three_two hα0 hα1
  unfold sw25 Rw25
  rw [h3]
  linear_combination h

/-- Word 26: `A + D = 0`. -/
theorem AD26 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    (-1) ^ 2 / π * (-((-1 : ℝ) * (kap0 4 * ∫ Z in Ioi (0 : ℝ), Z ^ 6 * Hq 3 t Z)))
      + (-1) ^ 2 * (bernoulliFun 5 t / ((5 : ℕ) : ℝ)) * (Mstar (lE 4 0) (2 - ((5 : ℕ) : ℤ)) / (1 - ((5 : ℕ) : ℝ))) = 0 := by
  have hα0 : (0 : ℝ) ≤ t := by linarith
  have hα1 : t ≤ (1 : ℝ) := by linarith
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [IH_6_3 hα0 hα1, D_lE40_m3, kap0_four]
  push_cast
  first | (field_simp; done) | (field_simp; ring) | ring

/-- The single-letter part of word 26 in closed form. -/
noncomputable def Rw26 (t : ℝ) : ℝ :=
  0

theorem sw_closed_26 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) : sw26 t = Rw26 t := by
  have h := AD26 ht0 ht1
  have hα0 : (0 : ℝ) < t := by linarith
  have hα1 : t < (1 : ℝ) := by linarith
  have h3 := Mstar_lO_five_two hα0 hα1
  unfold sw26 Rw26
  rw [h3]
  linear_combination h

/-- Word 27: `A + D = 0`. -/
theorem AD27 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    (-1) ^ 2 / π * (-((-1 : ℝ) * (kap 4 t * ∫ Z in Ioi (0 : ℝ), Z ^ 6 * Hq 3 t Z)))
      + (-1) ^ 2 * (bernoulliFun 5 t / ((5 : ℕ) : ℝ)) * (Mstar (lE 4 t) (2 - ((5 : ℕ) : ℤ)) / (1 - ((5 : ℕ) : ℝ))) = 0 := by
  have hα0 : (0 : ℝ) ≤ t := by linarith
  have hα1 : t ≤ (1 : ℝ) := by linarith
  have hβ0 : (0 : ℝ) < t := by linarith
  have hβ1 : t < (1 : ℝ) := by linarith
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [IH_6_3 hα0 hα1, D_lE4_m3 hβ0 hβ1]
  push_cast
  first | (field_simp; done) | (field_simp; ring) | ring

/-- The single-letter part of word 27 in closed form. -/
noncomputable def Rw27 (t : ℝ) : ℝ :=
  0

theorem sw_closed_27 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) : sw27 t = Rw27 t := by
  have h := AD27 ht0 ht1
  have hα0 : (0 : ℝ) < t := by linarith
  have hα1 : t < (1 : ℝ) := by linarith
  have h3 := Mstar_lO_five_two hα0 hα1
  unfold sw27 Rw27
  rw [h3]
  linear_combination h

/-- Word 28: `A + D = 0`. -/
theorem AD28 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    (-1) ^ 2 / π * (-((-1 : ℝ) * (kap 4 (2 * t) * ∫ Z in Ioi (0 : ℝ), Z ^ 6 * Hq 3 t Z)))
      + (-1) ^ 2 * (bernoulliFun 5 t / ((5 : ℕ) : ℝ)) * (Mstar (lE 4 (2 * t)) (2 - ((5 : ℕ) : ℤ)) / (1 - ((5 : ℕ) : ℝ))) = 0 := by
  have hα0 : (0 : ℝ) ≤ t := by linarith
  have hα1 : t ≤ (1 : ℝ) := by linarith
  have hβ0 : (0 : ℝ) < 2 * t := by linarith
  have hβ1 : 2 * t < (1 : ℝ) := by linarith
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [IH_6_3 hα0 hα1, D_lE4_m3 hβ0 hβ1]
  push_cast
  first | (field_simp; done) | (field_simp; ring) | ring

/-- The single-letter part of word 28 in closed form. -/
noncomputable def Rw28 (t : ℝ) : ℝ :=
  0

theorem sw_closed_28 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) : sw28 t = Rw28 t := by
  have h := AD28 ht0 ht1
  have hα0 : (0 : ℝ) < t := by linarith
  have hα1 : t < (1 : ℝ) := by linarith
  have h3 := Mstar_lO_five_two hα0 hα1
  unfold sw28 Rw28
  rw [h3]
  linear_combination h

/-- Word 29: `A + D = 0`. -/
theorem AD29 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    (-1) ^ 2 / π * (-((-1 : ℝ) * (kap 4 (3 * t) * ∫ Z in Ioi (0 : ℝ), Z ^ 6 * Hq 3 t Z)))
      + (-1) ^ 2 * (bernoulliFun 5 t / ((5 : ℕ) : ℝ)) * (Mstar (lE 4 (3 * t)) (2 - ((5 : ℕ) : ℤ)) / (1 - ((5 : ℕ) : ℝ))) = 0 := by
  have hα0 : (0 : ℝ) ≤ t := by linarith
  have hα1 : t ≤ (1 : ℝ) := by linarith
  have hβ0 : (0 : ℝ) < 3 * t := by linarith
  have hβ1 : 3 * t < (1 : ℝ) := by linarith
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [IH_6_3 hα0 hα1, D_lE4_m3 hβ0 hβ1]
  push_cast
  first | (field_simp; done) | (field_simp; ring) | ring

/-- The single-letter part of word 29 in closed form. -/
noncomputable def Rw29 (t : ℝ) : ℝ :=
  0

theorem sw_closed_29 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) : sw29 t = Rw29 t := by
  have h := AD29 ht0 ht1
  have hα0 : (0 : ℝ) < t := by linarith
  have hα1 : t < (1 : ℝ) := by linarith
  have h3 := Mstar_lO_five_two hα0 hα1
  unfold sw29 Rw29
  rw [h3]
  linear_combination h

/-- Word 30: `A + D = 0`. -/
theorem AD30 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    (-1) ^ 2 / π * (-((-1 : ℝ) * (kap0 4 * ∫ Z in Ioi (0 : ℝ), Z ^ 6 * Hq 3 (2 * t) Z)))
      + (-1) ^ 2 * (bernoulliFun 5 (2 * t) / ((5 : ℕ) : ℝ)) * (Mstar (lE 4 0) (2 - ((5 : ℕ) : ℤ)) / (1 - ((5 : ℕ) : ℝ))) = 0 := by
  have hα0 : (0 : ℝ) ≤ 2 * t := by linarith
  have hα1 : 2 * t ≤ (1 : ℝ) := by linarith
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [IH_6_3 hα0 hα1, D_lE40_m3, kap0_four]
  push_cast
  first | (field_simp; done) | (field_simp; ring) | ring

/-- The single-letter part of word 30 in closed form. -/
noncomputable def Rw30 (t : ℝ) : ℝ :=
  0

theorem sw_closed_30 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) : sw30 t = Rw30 t := by
  have h := AD30 ht0 ht1
  have hα0 : (0 : ℝ) < 2 * t := by linarith
  have hα1 : 2 * t < (1 : ℝ) := by linarith
  have h3 := Mstar_lO_five_two hα0 hα1
  unfold sw30 Rw30
  rw [h3]
  linear_combination h

/-- Word 31: `A + D = 0`. -/
theorem AD31 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    (-1) ^ 2 / π * (-((-1 : ℝ) * (kap 4 t * ∫ Z in Ioi (0 : ℝ), Z ^ 6 * Hq 3 (2 * t) Z)))
      + (-1) ^ 2 * (bernoulliFun 5 (2 * t) / ((5 : ℕ) : ℝ)) * (Mstar (lE 4 t) (2 - ((5 : ℕ) : ℤ)) / (1 - ((5 : ℕ) : ℝ))) = 0 := by
  have hα0 : (0 : ℝ) ≤ 2 * t := by linarith
  have hα1 : 2 * t ≤ (1 : ℝ) := by linarith
  have hβ0 : (0 : ℝ) < t := by linarith
  have hβ1 : t < (1 : ℝ) := by linarith
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [IH_6_3 hα0 hα1, D_lE4_m3 hβ0 hβ1]
  push_cast
  first | (field_simp; done) | (field_simp; ring) | ring

/-- The single-letter part of word 31 in closed form. -/
noncomputable def Rw31 (t : ℝ) : ℝ :=
  0

theorem sw_closed_31 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) : sw31 t = Rw31 t := by
  have h := AD31 ht0 ht1
  have hα0 : (0 : ℝ) < 2 * t := by linarith
  have hα1 : 2 * t < (1 : ℝ) := by linarith
  have h3 := Mstar_lO_five_two hα0 hα1
  unfold sw31 Rw31
  rw [h3]
  linear_combination h

/-- Word 32: `A + D = 0`. -/
theorem AD32 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    (-1) ^ 2 / π * (-((-1 : ℝ) * (kap 4 (2 * t) * ∫ Z in Ioi (0 : ℝ), Z ^ 6 * Hq 3 (2 * t) Z)))
      + (-1) ^ 2 * (bernoulliFun 5 (2 * t) / ((5 : ℕ) : ℝ)) * (Mstar (lE 4 (2 * t)) (2 - ((5 : ℕ) : ℤ)) / (1 - ((5 : ℕ) : ℝ))) = 0 := by
  have hα0 : (0 : ℝ) ≤ 2 * t := by linarith
  have hα1 : 2 * t ≤ (1 : ℝ) := by linarith
  have hβ0 : (0 : ℝ) < 2 * t := by linarith
  have hβ1 : 2 * t < (1 : ℝ) := by linarith
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [IH_6_3 hα0 hα1, D_lE4_m3 hβ0 hβ1]
  push_cast
  first | (field_simp; done) | (field_simp; ring) | ring

/-- The single-letter part of word 32 in closed form. -/
noncomputable def Rw32 (t : ℝ) : ℝ :=
  0

theorem sw_closed_32 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) : sw32 t = Rw32 t := by
  have h := AD32 ht0 ht1
  have hα0 : (0 : ℝ) < 2 * t := by linarith
  have hα1 : 2 * t < (1 : ℝ) := by linarith
  have h3 := Mstar_lO_five_two hα0 hα1
  unfold sw32 Rw32
  rw [h3]
  linear_combination h

/-- Word 33: `A + D = 0`. -/
theorem AD33 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    (-1) ^ 2 / π * (-((-1 : ℝ) * (kap 4 (3 * t) * ∫ Z in Ioi (0 : ℝ), Z ^ 6 * Hq 3 (2 * t) Z)))
      + (-1) ^ 2 * (bernoulliFun 5 (2 * t) / ((5 : ℕ) : ℝ)) * (Mstar (lE 4 (3 * t)) (2 - ((5 : ℕ) : ℤ)) / (1 - ((5 : ℕ) : ℝ))) = 0 := by
  have hα0 : (0 : ℝ) ≤ 2 * t := by linarith
  have hα1 : 2 * t ≤ (1 : ℝ) := by linarith
  have hβ0 : (0 : ℝ) < 3 * t := by linarith
  have hβ1 : 3 * t < (1 : ℝ) := by linarith
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [IH_6_3 hα0 hα1, D_lE4_m3 hβ0 hβ1]
  push_cast
  first | (field_simp; done) | (field_simp; ring) | ring

/-- The single-letter part of word 33 in closed form. -/
noncomputable def Rw33 (t : ℝ) : ℝ :=
  0

theorem sw_closed_33 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) : sw33 t = Rw33 t := by
  have h := AD33 ht0 ht1
  have hα0 : (0 : ℝ) < 2 * t := by linarith
  have hα1 : 2 * t < (1 : ℝ) := by linarith
  have h3 := Mstar_lO_five_two hα0 hα1
  unfold sw33 Rw33
  rw [h3]
  linear_combination h

/-- Word 34: `A + D = 0`. -/
theorem AD34 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    (-1) ^ 2 / π * (-((-1 : ℝ) * (kap0 4 * ∫ Z in Ioi (0 : ℝ), Z ^ 6 * Hq 3 (3 * t) Z)))
      + (-1) ^ 2 * (bernoulliFun 5 (3 * t) / ((5 : ℕ) : ℝ)) * (Mstar (lE 4 0) (2 - ((5 : ℕ) : ℤ)) / (1 - ((5 : ℕ) : ℝ))) = 0 := by
  have hα0 : (0 : ℝ) ≤ 3 * t := by linarith
  have hα1 : 3 * t ≤ (1 : ℝ) := by linarith
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [IH_6_3 hα0 hα1, D_lE40_m3, kap0_four]
  push_cast
  first | (field_simp; done) | (field_simp; ring) | ring

/-- The single-letter part of word 34 in closed form. -/
noncomputable def Rw34 (t : ℝ) : ℝ :=
  0

theorem sw_closed_34 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) : sw34 t = Rw34 t := by
  have h := AD34 ht0 ht1
  have hα0 : (0 : ℝ) < 3 * t := by linarith
  have hα1 : 3 * t < (1 : ℝ) := by linarith
  have h3 := Mstar_lO_five_two hα0 hα1
  unfold sw34 Rw34
  rw [h3]
  linear_combination h

/-- Word 35: `A + D = 0`. -/
theorem AD35 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    (-1) ^ 2 / π * (-((-1 : ℝ) * (kap 4 t * ∫ Z in Ioi (0 : ℝ), Z ^ 6 * Hq 3 (3 * t) Z)))
      + (-1) ^ 2 * (bernoulliFun 5 (3 * t) / ((5 : ℕ) : ℝ)) * (Mstar (lE 4 t) (2 - ((5 : ℕ) : ℤ)) / (1 - ((5 : ℕ) : ℝ))) = 0 := by
  have hα0 : (0 : ℝ) ≤ 3 * t := by linarith
  have hα1 : 3 * t ≤ (1 : ℝ) := by linarith
  have hβ0 : (0 : ℝ) < t := by linarith
  have hβ1 : t < (1 : ℝ) := by linarith
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [IH_6_3 hα0 hα1, D_lE4_m3 hβ0 hβ1]
  push_cast
  first | (field_simp; done) | (field_simp; ring) | ring

/-- The single-letter part of word 35 in closed form. -/
noncomputable def Rw35 (t : ℝ) : ℝ :=
  0

theorem sw_closed_35 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) : sw35 t = Rw35 t := by
  have h := AD35 ht0 ht1
  have hα0 : (0 : ℝ) < 3 * t := by linarith
  have hα1 : 3 * t < (1 : ℝ) := by linarith
  have h3 := Mstar_lO_five_two hα0 hα1
  unfold sw35 Rw35
  rw [h3]
  linear_combination h

/-- Word 36: `A + D = 0`. -/
theorem AD36 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    (-1) ^ 2 / π * (-((-1 : ℝ) * (kap 4 (2 * t) * ∫ Z in Ioi (0 : ℝ), Z ^ 6 * Hq 3 (3 * t) Z)))
      + (-1) ^ 2 * (bernoulliFun 5 (3 * t) / ((5 : ℕ) : ℝ)) * (Mstar (lE 4 (2 * t)) (2 - ((5 : ℕ) : ℤ)) / (1 - ((5 : ℕ) : ℝ))) = 0 := by
  have hα0 : (0 : ℝ) ≤ 3 * t := by linarith
  have hα1 : 3 * t ≤ (1 : ℝ) := by linarith
  have hβ0 : (0 : ℝ) < 2 * t := by linarith
  have hβ1 : 2 * t < (1 : ℝ) := by linarith
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [IH_6_3 hα0 hα1, D_lE4_m3 hβ0 hβ1]
  push_cast
  first | (field_simp; done) | (field_simp; ring) | ring

/-- The single-letter part of word 36 in closed form. -/
noncomputable def Rw36 (t : ℝ) : ℝ :=
  0

theorem sw_closed_36 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) : sw36 t = Rw36 t := by
  have h := AD36 ht0 ht1
  have hα0 : (0 : ℝ) < 3 * t := by linarith
  have hα1 : 3 * t < (1 : ℝ) := by linarith
  have h3 := Mstar_lO_five_two hα0 hα1
  unfold sw36 Rw36
  rw [h3]
  linear_combination h

/-- Word 37: `A + D = 0`. -/
theorem AD37 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    (-1) ^ 2 / π * (-((-1 : ℝ) * (kap 4 (3 * t) * ∫ Z in Ioi (0 : ℝ), Z ^ 6 * Hq 3 (3 * t) Z)))
      + (-1) ^ 2 * (bernoulliFun 5 (3 * t) / ((5 : ℕ) : ℝ)) * (Mstar (lE 4 (3 * t)) (2 - ((5 : ℕ) : ℤ)) / (1 - ((5 : ℕ) : ℝ))) = 0 := by
  have hα0 : (0 : ℝ) ≤ 3 * t := by linarith
  have hα1 : 3 * t ≤ (1 : ℝ) := by linarith
  have hβ0 : (0 : ℝ) < 3 * t := by linarith
  have hβ1 : 3 * t < (1 : ℝ) := by linarith
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [IH_6_3 hα0 hα1, D_lE4_m3 hβ0 hβ1]
  push_cast
  first | (field_simp; done) | (field_simp; ring) | ring

/-- The single-letter part of word 37 in closed form. -/
noncomputable def Rw37 (t : ℝ) : ℝ :=
  0

theorem sw_closed_37 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) : sw37 t = Rw37 t := by
  have h := AD37 ht0 ht1
  have hα0 : (0 : ℝ) < 3 * t := by linarith
  have hα1 : 3 * t < (1 : ℝ) := by linarith
  have h3 := Mstar_lO_five_two hα0 hα1
  unfold sw37 Rw37
  rw [h3]
  linear_combination h

end Tower.C6
