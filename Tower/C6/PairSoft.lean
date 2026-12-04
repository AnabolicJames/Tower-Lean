import Mathlib
import Tower.C6.GroupS2

/-!
# Wave C6-L138: the pair-soft theorem (design v5)

Two soft factors in the `Z`-frame (`Z = 1/y ≥ 1`, `ε → 0⁺`):
`X(1/Z) = ρ Z^a (α + s ε^{a-1} S(εZ) + H_X(Z))` and `R(1/Z) = c_z + β Z^{q+1} + τ F̃_q(εZ) + K_R(Z)`
(`R` is meant to be `rp Y`), with `|H_X|, |K_R| ≤ C e^{-cZ}`.  With `w = 1 - r` and `a + r = p + 2`,
**`pair_soft_tendsto`**: `μ(ε) (M*(X R, 1 - r) - L(ε) - polZero(A, 1 - r)) → 0`, where
`L = ρατ ε^{-(p+1)} F̃_{p+q+1}(0)/(p+1) + ρ s ε^{a-1} (c_z ε^{-(p+1)} F̃_p(0) + β ε^{-(p+q+2)} F̃_{p+q+1}(0))
  + ρ s τ ε^{a-1} ε^{-(p+1)} J(p,q)`,
provided `μ` is bounded, `μ H_X → 0`, `μ K_R → 0`, `μ α → 0`, `μ ε^{a-2} → 0` and the top half `μ ∫₁^∞ X R y^{w-1} → 0`.
All cut-off pieces `∫₀^ε` are bounded crudely (`S(V) ≤ 1/(2πV)`): no expansion of `S` is needed.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

/-! ### Scaling and cut-offs -/

theorem integral_Ioi_one_scale (G : ℝ → ℝ) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∫ Z in Ioi (1 : ℝ), Z ^ n * G (ε * Z) = (ε ^ (n + 1))⁻¹ * ∫ V in Ioi ε, V ^ n * G V := by
  have h := integral_comp_mul_left_Ioi (fun V : ℝ => V ^ n * G V) 1 hε
  have hn : ε ^ n ≠ 0 := pow_ne_zero n hε.ne'
  have e : ∀ Z : ℝ, Z ^ n * G (ε * Z) = (ε ^ n)⁻¹ * ((ε * Z) ^ n * G (ε * Z)) := fun Z => by
    rw [mul_pow, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  simp_rw [e]
  rw [integral_const_mul, h, smul_eq_mul, mul_one, pow_succ, mul_inv]
  ring

theorem integrableOn_Ioi_one_scale {G : ℝ → ℝ} (n : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hG : IntegrableOn (fun V => V ^ n * G V) (Ioi ε)) :
    IntegrableOn (fun Z => Z ^ n * G (ε * Z)) (Ioi 1) := by
  have h : IntegrableOn (fun Z : ℝ => (ε * Z) ^ n * G (ε * Z)) (Ioi 1) :=
    (integrableOn_Ioi_comp_mul_left_iff (fun V : ℝ => V ^ n * G V) 1 hε).mpr (by rwa [mul_one])
  have h2 : IntegrableOn (fun Z : ℝ => (ε ^ n)⁻¹ * ((ε * Z) ^ n * G (ε * Z))) (Ioi 1) := h.const_mul _
  refine h2.congr_fun (fun Z _ => ?_) measurableSet_Ioi
  show (ε ^ n)⁻¹ * ((ε * Z) ^ n * G (ε * Z)) = Z ^ n * G (ε * Z)
  rw [mul_pow, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero n hε.ne'), one_mul]

theorem integral_Ioi_eq_sub {f : ℝ → ℝ} {ε : ℝ} (hε : 0 ≤ ε) (hf : IntegrableOn f (Ioi 0)) :
    ∫ V in Ioi ε, f V = (∫ V in Ioi (0 : ℝ), f V) - ∫ V in Ioc (0 : ℝ) ε, f V := by
  have h := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi (hf.mono_set Ioc_subset_Ioi_self)
    (hf.mono_set (Ioi_subset_Ioi hε))
  rw [Ioc_union_Ioi_eq_Ioi hε] at h
  rw [h]
  ring

theorem integral_Ioc_pow_eq (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    ∫ V in Ioc (0 : ℝ) ε, V ^ n = ε ^ (n + 1) / ((n : ℝ) + 1) := by
  rw [← intervalIntegral.integral_of_le hε, integral_pow]
  simp

theorem integrableOn_Ioc_pow (n : ℕ) (ε : ℝ) : IntegrableOn (fun V : ℝ => V ^ n) (Ioc 0 ε) :=
  ((continuous_pow n).integrableOn_Icc).mono_set Ioc_subset_Icc_self

/-- `|∫₀^ε V^{n+1} S(V) F(V)| ≤ B ε^{n+1}/(2π(n+1))` for `|F| ≤ B`. -/
theorem abs_integral_Ioc_Sb_le (n : ℕ) {ε B : ℝ} (hε : 0 < ε) (hB : 0 ≤ B) {F : ℝ → ℝ}
    (hF : ∀ V, 0 < V → V ≤ ε → |F V| ≤ B) :
    |∫ V in Ioc (0 : ℝ) ε, V ^ (n + 1) * Sb V * F V| ≤ B / (2 * π) * (ε ^ (n + 1) / ((n : ℝ) + 1)) := by
  have hpi := Real.pi_pos
  have hg : IntegrableOn (fun V : ℝ => B / (2 * π) * V ^ n) (Ioc 0 ε) := (integrableOn_Ioc_pow n ε).const_mul _
  have hle : ∀ V ∈ Ioc (0 : ℝ) ε, ‖V ^ (n + 1) * Sb V * F V‖ ≤ B / (2 * π) * V ^ n := by
    intro V hV
    have hV0 : 0 < V := hV.1
    have hS := Sb_le hV0
    have hS0 := (Sb_pos hV0).le
    have hFV := hF V hV0 hV.2
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hV0.le _), abs_of_nonneg hS0]
    have e : V ^ (n + 1) * (1 / (2 * π * V)) = V ^ n / (2 * π) := by
      rw [pow_succ, one_div, mul_inv, div_eq_mul_inv]
      calc V ^ n * V * ((2 * π)⁻¹ * V⁻¹) = V ^ n * (2 * π)⁻¹ * (V * V⁻¹) := by ring
        _ = V ^ n * (2 * π)⁻¹ := by rw [mul_inv_cancel₀ hV0.ne', mul_one]
    calc V ^ (n + 1) * Sb V * |F V| ≤ V ^ (n + 1) * (1 / (2 * π * V)) * B :=
          mul_le_mul (mul_le_mul_of_nonneg_left hS (pow_nonneg hV0.le _)) hFV (abs_nonneg _) (by positivity)
      _ = B / (2 * π) * V ^ n := by rw [e]; ring
  have h := norm_integral_le_of_norm_le hg (ae_restrict_of_forall_mem measurableSet_Ioc hle)
  rw [integral_const_mul, integral_Ioc_pow_eq n hε.le] at h
  rw [← Real.norm_eq_abs]
  exact h

/-- `|∫₀^ε V^n F(V)| ≤ B ε^{n+1}/(n+1)` for `|F| ≤ B`. -/
theorem abs_integral_Ioc_pow_le (n : ℕ) {ε B : ℝ} (hε : 0 < ε) (hB : 0 ≤ B) {F : ℝ → ℝ}
    (hF : ∀ V, 0 < V → V ≤ ε → |F V| ≤ B) :
    |∫ V in Ioc (0 : ℝ) ε, V ^ n * F V| ≤ B * (ε ^ (n + 1) / ((n : ℝ) + 1)) := by
  have hg : IntegrableOn (fun V : ℝ => B * V ^ n) (Ioc 0 ε) := (integrableOn_Ioc_pow n ε).const_mul _
  have hle : ∀ V ∈ Ioc (0 : ℝ) ε, ‖V ^ n * F V‖ ≤ B * V ^ n := by
    intro V hV
    have hV0 : 0 < V := hV.1
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hV0.le _), mul_comm B]
    exact mul_le_mul_of_nonneg_left (hF V hV0 hV.2) (pow_nonneg hV0.le _)
  have h := norm_integral_le_of_norm_le hg (ae_restrict_of_forall_mem measurableSet_Ioc hle)
  rw [integral_const_mul, integral_Ioc_pow_eq n hε.le] at h
  rw [← Real.norm_eq_abs]
  exact h

theorem abs_Fbt_le (q : ℕ) (hq : 1 ≤ q) {V : ℝ} (hV : 0 ≤ V) : |Fbt q V| ≤ Fbt q 0 := by
  rw [abs_of_nonneg (Fbt_nonneg q hV)]
  exact Fbt_le q hq hV

/-! ### The explicit pieces -/

/-- `∫₁^∞ Z^p F̃_q(εZ) = ε^{-(p+1)} (F̃_{p+1+q}(0)/(p+1) - ∫₀^ε V^p F̃_q)`. -/
theorem integral_piece_F (p q : ℕ) (hq : 1 ≤ q) {ε : ℝ} (hε : 0 < ε) :
    ∫ Z in Ioi (1 : ℝ), Z ^ p * Fbt q (ε * Z)
      = (ε ^ (p + 1))⁻¹ * (Fbt (p + 1 + q) 0 / ((p : ℝ) + 1) - ∫ V in Ioc (0 : ℝ) ε, V ^ p * Fbt q V) := by
  rw [integral_Ioi_one_scale (Fbt q) p hε, integral_Ioi_eq_sub hε.le (integrableOn_pow_mul_Fbt p q hq),
    integral_pow_mul_Fbt p q hq]

theorem integrableOn_piece_F (p q : ℕ) (hq : 1 ≤ q) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun Z => Z ^ p * Fbt q (ε * Z)) (Ioi 1) :=
  integrableOn_Ioi_one_scale p hε ((integrableOn_pow_mul_Fbt p q hq).mono_set (Ioi_subset_Ioi hε.le))

/-- `∫₁^∞ Z^{n+1} S(εZ) = ε^{-(n+2)} (F̃_{n+1}(0) - ∫₀^ε V^{n+1} S)`. -/
theorem integral_piece_S (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∫ Z in Ioi (1 : ℝ), Z ^ (n + 1) * Sb (ε * Z)
      = (ε ^ (n + 1 + 1))⁻¹ * (Fbt (n + 1) 0 - ∫ V in Ioc (0 : ℝ) ε, V ^ (n + 1) * Sb V * 1) := by
  rw [integral_Ioi_one_scale Sb (n + 1) hε, integral_Ioi_eq_sub hε.le (integrableOn_pow_mul_Sb (n + 1) (by omega)),
    Fbt]
  simp only [mul_one]

theorem integrableOn_piece_S (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun Z => Z ^ n * Sb (ε * Z)) (Ioi 1) :=
  integrableOn_Ioi_one_scale n hε (integrableOn_pow_mul_Sb_Ioi n hε)

/-- `∫₁^∞ Z^{n+1} S(εZ) F̃_q(εZ) = ε^{-(n+2)} (J(n+1,q) - ∫₀^ε V^{n+1} S F̃_q)`. -/
theorem integral_piece_J (n q : ℕ) (hq : 1 ≤ q) {ε : ℝ} (hε : 0 < ε) :
    ∫ Z in Ioi (1 : ℝ), Z ^ (n + 1) * (Sb (ε * Z) * Fbt q (ε * Z))
      = (ε ^ (n + 1 + 1))⁻¹ * (Jb (n + 1) q - ∫ V in Ioc (0 : ℝ) ε, V ^ (n + 1) * Sb V * Fbt q V) := by
  have hJ : IntegrableOn (fun V => V ^ (n + 1) * (Sb V * Fbt q V)) (Ioi 0) := by
    refine (integrableOn_Jb (n + 1) q (by omega) hq).congr_fun (fun V _ => ?_) measurableSet_Ioi
    ring
  rw [integral_Ioi_one_scale (fun V => Sb V * Fbt q V) (n + 1) hε, integral_Ioi_eq_sub hε.le hJ]
  unfold Jb
  simp only [mul_assoc]

theorem integrableOn_piece_J (n q : ℕ) (hq : 1 ≤ q) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun Z => Z ^ (n + 1) * (Sb (ε * Z) * Fbt q (ε * Z))) (Ioi 1) := by
  have hJ : IntegrableOn (fun V => V ^ (n + 1) * (Sb V * Fbt q V)) (Ioi 0) := by
    refine (integrableOn_Jb (n + 1) q (by omega) hq).congr_fun (fun V _ => ?_) measurableSet_Ioi
    ring
  exact integrableOn_Ioi_one_scale (G := fun V => Sb V * Fbt q V) (n + 1) hε (hJ.mono_set (Ioi_subset_Ioi hε.le))

/-! ### The pair-soft theorem -/

/-- The expansion at `0` of the product: `ρα Z^a (c_z + β Z^{q+1})`. -/
noncomputable def Apair (ρ α cz β : ℝ) (a q : ℕ) : Polynomial ℝ :=
  Polynomial.C (ρ * α * cz) * Polynomial.X ^ a + Polynomial.C (ρ * α * β) * Polynomial.X ^ (a + q + 1)

/-- The leading part. -/
noncomputable def Lpair (ρ s τ α cz β ε : ℝ) (a p q : ℕ) : ℝ :=
  ρ * α * τ * ((ε ^ (p + 1))⁻¹ * (Fbt (p + 1 + q) 0 / ((p : ℝ) + 1)))
    + ρ * s * ε ^ (a - 1) * cz * ((ε ^ (p + 1))⁻¹ * Fbt p 0)
    + ρ * s * ε ^ (a - 1) * β * ((ε ^ (p + q + 1 + 1))⁻¹ * Fbt (p + q + 1) 0)
    + ρ * s * τ * ε ^ (a - 1) * ((ε ^ (p + 1))⁻¹ * Jb p q)

theorem inv_zpow_shift {u : ℝ} (r : ℕ) : u⁻¹ ^ ((1 - (r : ℤ)) - 1) = u ^ r := by
  rw [show (1 - (r : ℤ)) - 1 = -(r : ℤ) by ring, zpow_neg, zpow_natCast, inv_pow, inv_inv]

theorem eps_pow_cut {ε : ℝ} (hε : 0 < ε) {a : ℕ} (ha : 2 ≤ a) (m : ℕ) :
    ε ^ (a - 1) * (ε ^ (m + 1))⁻¹ * ε ^ m = ε ^ (a - 2) := by
  have h1 : ε ^ (a - 1) = ε ^ (a - 2) * ε := by
    rw [← pow_succ]
    congr 1
    omega
  have hm : ε ^ m ≠ 0 := pow_ne_zero m hε.ne'
  rw [h1, pow_succ, mul_inv]
  calc ε ^ (a - 2) * ε * ((ε ^ m)⁻¹ * ε⁻¹) * ε ^ m = ε ^ (a - 2) * (ε * ε⁻¹) * ((ε ^ m)⁻¹ * ε ^ m) := by ring
    _ = ε ^ (a - 2) := by rw [mul_inv_cancel₀ hε.ne', inv_mul_cancel₀ hm]; ring

theorem eps_Sb_le {ε u : ℝ} {a : ℕ} (ha : 2 ≤ a) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hu : 1 ≤ u) :
    ε ^ (a - 1) * Sb (ε * u) ≤ 1 / (2 * π) := by
  have hpi := Real.pi_pos
  have hu0 : 0 < u := by linarith
  have hεu : 0 < ε * u := mul_pos hε0 hu0
  have h1 : ε ^ (a - 1) = ε ^ (a - 2) * ε := by
    rw [← pow_succ]
    congr 1
    omega
  have hεa : ε ^ (a - 2) ≤ 1 := pow_le_one₀ hε0.le hε1
  have hεa0 : 0 ≤ ε ^ (a - 2) := pow_nonneg hε0.le _
  have hcan : ε ^ (a - 1) * (1 / (2 * π * (ε * u))) = ε ^ (a - 2) / (2 * π * u) := by
    rw [h1, one_div, div_eq_mul_inv, show 2 * π * (ε * u) = ε * (2 * π * u) by ring, mul_inv]
    calc ε ^ (a - 2) * ε * (ε⁻¹ * (2 * π * u)⁻¹) = ε ^ (a - 2) * (ε * ε⁻¹) * (2 * π * u)⁻¹ := by ring
      _ = ε ^ (a - 2) * (2 * π * u)⁻¹ := by rw [mul_inv_cancel₀ hε0.ne', mul_one]
  have hfin : ε ^ (a - 2) / (2 * π * u) ≤ 1 / (2 * π) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have c1 : ε ^ (a - 2) * (2 * π) ≤ 1 * (2 * π) := mul_le_mul_of_nonneg_right hεa (by positivity)
    have c2 : 2 * π * 1 ≤ 2 * π * u := mul_le_mul_of_nonneg_left hu (by positivity)
    linarith
  calc ε ^ (a - 1) * Sb (ε * u) ≤ ε ^ (a - 1) * (1 / (2 * π * (ε * u))) :=
        mul_le_mul_of_nonneg_left (Sb_le hεu) (pow_nonneg hε0.le _)
    _ = ε ^ (a - 2) / (2 * π * u) := hcan
    _ ≤ 1 / (2 * π) := hfin

theorem pair_soft_tendsto {X R HX KR : ℝ → ℝ → ℝ} {α cz β μ : ℝ → ℝ} {a p q r : ℕ} {ρ s τ C c : ℝ}
    (ha : 2 ≤ a) (hq : 1 ≤ q) (hp : 1 ≤ p) (hpr : a + r = p + 2) (hc : 0 < c) (hC : 0 ≤ C)
    (hPP : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsPP (fun y => X ε y * R ε y) (Apair ρ (α ε) (cz ε) (β ε) a q) 0)
    (hXz : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ Z, 1 ≤ Z →
      X ε Z⁻¹ = ρ * Z ^ a * (α ε + s * ε ^ (a - 1) * Sb (ε * Z) + HX ε Z))
    (hRz : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ Z, 1 ≤ Z →
      R ε Z⁻¹ = cz ε + β ε * Z ^ (q + 1) + τ * Fbt q (ε * Z) + KR ε Z)
    (hH : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ Z, 1 ≤ Z → |HX ε Z| ≤ C * Real.exp (-(c * Z)))
    (hK : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ Z, 1 ≤ Z → |KR ε Z| ≤ C * Real.exp (-(c * Z)))
    (hbd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |α ε| ≤ C ∧ |cz ε| ≤ C ∧ |β ε| ≤ C ∧ |μ ε| ≤ C)
    (hμH : ∀ Z, 1 ≤ Z → Tendsto (fun ε => μ ε * HX ε Z) (𝓝[>] 0) (𝓝 0))
    (hμK : ∀ Z, 1 ≤ Z → Tendsto (fun ε => μ ε * KR ε Z) (𝓝[>] 0) (𝓝 0))
    (hμα : Tendsto (fun ε => μ ε * α ε) (𝓝[>] 0) (𝓝 0))
    (hμε : Tendsto (fun ε => μ ε * ε ^ (a - 2)) (𝓝[>] 0) (𝓝 0))
    (htop : Tendsto (fun ε => μ ε * ∫ y in Ioi (1 : ℝ), X ε y * R ε y * y ^ ((1 - (r : ℤ)) - 1)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε => μ ε * (Mstar (fun y => X ε y * R ε y) (1 - (r : ℤ))
      - Lpair ρ s τ (α ε) (cz ε) (β ε) ε a p q
      - polZero (Apair ρ (α ε) (cz ε) (β ε) a q) (1 - (r : ℤ)))) (𝓝[>] 0) (𝓝 0) := by
  have hpi := Real.pi_pos
  set w : ℤ := 1 - (r : ℤ) with hw
  obtain ⟨Fq, hFq⟩ : ∃ F : ℝ, F = Fbt q 0 := ⟨_, rfl⟩
  have hFq0 : 0 ≤ Fq := by rw [hFq]; exact Fbt_nonneg q le_rfl
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  -- the Z-frame integrand of the bottom half and its explicit part
  let Bz : ℝ → ℝ → ℝ := fun ε u => (X ε u⁻¹ * R ε u⁻¹ - (Apair ρ (α ε) (cz ε) (β ε) a q).eval u⁻¹⁻¹)
    * u⁻¹ ^ (w - 1) * (u ^ 2)⁻¹
  let E1 : ℝ → ℝ → ℝ := fun ε u => ρ * α ε * τ * (u ^ p * Fbt q (ε * u))
  let E2 : ℝ → ℝ → ℝ := fun ε u => ρ * s * ε ^ (a - 1) * cz ε * (u ^ p * Sb (ε * u))
  let E3 : ℝ → ℝ → ℝ := fun ε u => ρ * s * ε ^ (a - 1) * β ε * (u ^ (p + q + 1) * Sb (ε * u))
  let E4 : ℝ → ℝ → ℝ := fun ε u => ρ * s * τ * ε ^ (a - 1) * (u ^ p * (Sb (ε * u) * Fbt q (ε * u)))
  let Rz : ℝ → ℝ → ℝ := fun ε u => Bz ε u - (E1 ε u + E2 ε u + E3 ε u + E4 ε u)
  -- the rest in closed form
  have hRest : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u, 1 ≤ u → Rz ε u = ρ * u ^ p * (α ε * KR ε u
      + s * ε ^ (a - 1) * Sb (ε * u) * KR ε u
      + HX ε u * (cz ε + β ε * u ^ (q + 1) + τ * Fbt q (ε * u) + KR ε u)) := by
    filter_upwards [hXz, hRz] with ε hx hr u hu
    have hu0 : 0 < u := by linarith
    have hX := hx u hu
    have hR := hr u hu
    show (X ε u⁻¹ * R ε u⁻¹ - (Apair ρ (α ε) (cz ε) (β ε) a q).eval u⁻¹⁻¹) * u⁻¹ ^ (w - 1) * (u ^ 2)⁻¹
        - (ρ * α ε * τ * (u ^ p * Fbt q (ε * u)) + ρ * s * ε ^ (a - 1) * cz ε * (u ^ p * Sb (ε * u))
          + ρ * s * ε ^ (a - 1) * β ε * (u ^ (p + q + 1) * Sb (ε * u))
          + ρ * s * τ * ε ^ (a - 1) * (u ^ p * (Sb (ε * u) * Fbt q (ε * u)))) = _
    rw [hX, hR, inv_inv, hw, inv_zpow_shift]
    unfold Apair
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu0.ne'
    have e1 : u ^ a * u ^ r = u ^ p * u ^ 2 := by rw [← pow_add, ← pow_add, hpr]
    have e1' : u ^ a * u ^ r * (u ^ 2)⁻¹ = u ^ p := by rw [e1, mul_assoc, mul_inv_cancel₀ hu2, mul_one]
    have e2 : u ^ (a + q + 1) = u ^ a * u ^ (q + 1) := by rw [← pow_add, Nat.add_assoc]
    have e3 : u ^ (p + q + 1) = u ^ p * u ^ (q + 1) := by rw [← pow_add, Nat.add_assoc]
    rw [e2, e3]
    linear_combination (ρ * ((α ε + s * ε ^ (a - 1) * Sb (ε * u) + HX ε u)
      * (cz ε + β ε * u ^ (q + 1) + τ * Fbt q (ε * u) + KR ε u) - α ε * (cz ε + β ε * u ^ (q + 1)))) * e1'
  -- the bound of the rest
  obtain ⟨Kr, hKr⟩ : ∃ K : ℝ, K = |ρ| * C * (C + |s| / (2 * π) + (3 * C + |τ| * Fq)) := ⟨_, rfl⟩
  have hKr0 : 0 ≤ Kr := by rw [hKr]; positivity
  have hRbd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u, 1 ≤ u →
      |Rz ε u| ≤ Kr * (u ^ (p + q + 1) * Real.exp (-(c * u))) := by
    filter_upwards [hRest, hH, hK, hbd, hev] with ε hR hh hk hb hε u hu
    obtain ⟨hα, hcz, hβ, -⟩ := hb
    have hu0 : 0 < u := by linarith
    have hε0 : 0 < ε := hε.1
    have hεu : 0 < ε * u := mul_pos hε0 hu0
    have hS := Sb_le hεu
    have hS0 := (Sb_pos hεu).le
    have hHu := hh u hu
    have hKu := hk u hu
    have hF := abs_Fbt_le q hq hεu.le
    rw [← hFq] at hF
    have hE := Real.exp_pos (-(c * u))
    have hE1 : Real.exp (-(c * u)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hup : 1 ≤ u ^ (q + 1) := one_le_pow₀ hu
    have hε1 : ε ^ (a - 2) ≤ 1 := pow_le_one₀ hε0.le hε.2.le
    have hεS : ε ^ (a - 1) * Sb (ε * u) ≤ 1 / (2 * π) := eps_Sb_le ha hε0 hε.2.le hu
    have hεS0 : 0 ≤ ε ^ (a - 1) * Sb (ε * u) := mul_nonneg (pow_nonneg hε0.le _) hS0
    have hbr : |cz ε + β ε * u ^ (q + 1) + τ * Fbt q (ε * u) + KR ε u| ≤ (3 * C + |τ| * Fq) * u ^ (q + 1) := by
      have a1 := abs_add_le (cz ε + β ε * u ^ (q + 1) + τ * Fbt q (ε * u)) (KR ε u)
      have a2 := abs_add_le (cz ε + β ε * u ^ (q + 1)) (τ * Fbt q (ε * u))
      have a3 := abs_add_le (cz ε) (β ε * u ^ (q + 1))
      have a4 : |β ε * u ^ (q + 1)| ≤ C * u ^ (q + 1) := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ u ^ (q + 1))]
        exact mul_le_mul_of_nonneg_right hβ (by positivity)
      have a5 : |τ * Fbt q (ε * u)| ≤ |τ| * Fq := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hF (abs_nonneg _)
      have a6 : |KR ε u| ≤ C := le_trans hKu (mul_le_of_le_one_right hC hE1)
      have a7 : C ≤ C * u ^ (q + 1) := le_mul_of_one_le_right hC hup
      have a8 : |τ| * Fq ≤ |τ| * Fq * u ^ (q + 1) := le_mul_of_one_le_right (by positivity) hup
      linarith
    rw [hR u hu, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hu0.le _)]
    have hsum : |α ε * KR ε u + s * ε ^ (a - 1) * Sb (ε * u) * KR ε u
        + HX ε u * (cz ε + β ε * u ^ (q + 1) + τ * Fbt q (ε * u) + KR ε u)|
        ≤ C * (C + |s| / (2 * π) + (3 * C + |τ| * Fq)) * u ^ (q + 1) * Real.exp (-(c * u)) := by
      have a1 := abs_add_le (α ε * KR ε u + s * ε ^ (a - 1) * Sb (ε * u) * KR ε u)
        (HX ε u * (cz ε + β ε * u ^ (q + 1) + τ * Fbt q (ε * u) + KR ε u))
      have a2 := abs_add_le (α ε * KR ε u) (s * ε ^ (a - 1) * Sb (ε * u) * KR ε u)
      have b1 : |α ε * KR ε u| ≤ C * (C * Real.exp (-(c * u))) := by
        rw [abs_mul]; exact mul_le_mul hα hKu (abs_nonneg _) hC
      have b2 : |s * ε ^ (a - 1) * Sb (ε * u) * KR ε u| ≤ |s| / (2 * π) * (C * Real.exp (-(c * u))) := by
        rw [mul_assoc s, abs_mul, abs_mul, abs_of_nonneg hεS0]
        calc |s| * (ε ^ (a - 1) * Sb (ε * u)) * |KR ε u| ≤ |s| * (1 / (2 * π)) * (C * Real.exp (-(c * u))) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hεS (abs_nonneg _)) hKu (abs_nonneg _) (by positivity)
          _ = _ := by ring
      have b3 : |HX ε u * (cz ε + β ε * u ^ (q + 1) + τ * Fbt q (ε * u) + KR ε u)|
          ≤ C * Real.exp (-(c * u)) * ((3 * C + |τ| * Fq) * u ^ (q + 1)) := by
        rw [abs_mul]; exact mul_le_mul hHu hbr (abs_nonneg _) (by positivity)
      have hs := abs_nonneg s
      have hτ := abs_nonneg τ
      have hCe : 0 ≤ C * Real.exp (-(c * u)) := by positivity
      have hk1 : C * (C * Real.exp (-(c * u))) ≤ C * C * u ^ (q + 1) * Real.exp (-(c * u)) := by
        have : C * C * Real.exp (-(c * u)) * 1 ≤ C * C * Real.exp (-(c * u)) * u ^ (q + 1) :=
          mul_le_mul_of_nonneg_left hup (by positivity)
        linarith
      have hk2 : |s| / (2 * π) * (C * Real.exp (-(c * u)))
          ≤ |s| / (2 * π) * C * u ^ (q + 1) * Real.exp (-(c * u)) := by
        have : |s| / (2 * π) * C * Real.exp (-(c * u)) * 1 ≤ |s| / (2 * π) * C * Real.exp (-(c * u)) * u ^ (q + 1) :=
          mul_le_mul_of_nonneg_left hup (by positivity)
        linarith
      linarith
    calc |ρ| * u ^ p * |α ε * KR ε u + s * ε ^ (a - 1) * Sb (ε * u) * KR ε u
          + HX ε u * (cz ε + β ε * u ^ (q + 1) + τ * Fbt q (ε * u) + KR ε u)|
        ≤ |ρ| * u ^ p * (C * (C + |s| / (2 * π) + (3 * C + |τ| * Fq)) * u ^ (q + 1) * Real.exp (-(c * u))) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = Kr * (u ^ (p + q + 1) * Real.exp (-(c * u))) := by
          rw [hKr, show p + q + 1 = p + (q + 1) by ring, pow_add u p (q + 1)]; ring
  have hKint : IntegrableOn (fun u : ℝ => Kr * (u ^ (p + q + 1) * Real.exp (-(c * u)))) (Ioi 1) :=
    ((integrableOn_pow_mul_exp_neg hc (p + q + 1)).mono_set (Ioi_subset_Ioi zero_le_one)).const_mul Kr
  -- continuity of the pieces
  have hcont : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ContinuousOn (Rz ε) (Ioi 1) := by
    filter_upwards [hPP, hev] with ε hpp hε
    have hε0 : 0 < ε := hε.1
    have hinv : ContinuousOn (fun u : ℝ => u⁻¹) (Ioi 1) :=
      continuousOn_inv₀.mono (fun u hu => (lt_trans one_pos hu).ne')
    have hmaps : MapsTo (fun u : ℝ => u⁻¹) (Ioi 1) (Ioi 0) := fun u hu => Set.mem_Ioi.mpr (inv_pos.mpr (lt_trans one_pos hu))
    have hF : ContinuousOn (fun u => X ε u⁻¹ * R ε u⁻¹) (Ioi 1) := hpp.1.comp hinv hmaps
    have hA : ContinuousOn (fun u : ℝ => (Apair ρ (α ε) (cz ε) (β ε) a q).eval u⁻¹⁻¹) (Ioi 1) :=
      (Polynomial.continuous _).continuousOn.comp (hinv.inv₀ (fun u hu => inv_ne_zero (lt_trans one_pos hu).ne'))
        (mapsTo_univ _ _)
    have hz : ContinuousOn (fun u : ℝ => u⁻¹ ^ (w - 1)) (Ioi 1) :=
      ((continuousOn_zpow₀ (w - 1)).comp hinv (fun u hu => (inv_pos.mpr (lt_trans one_pos hu)).ne'))
    have hu2 : ContinuousOn (fun u : ℝ => (u ^ 2)⁻¹) (Ioi 1) :=
      ((continuous_pow 2).continuousOn).inv₀ (fun u hu => pow_ne_zero 2 (lt_trans one_pos hu).ne')
    have hεu : MapsTo (fun u : ℝ => ε * u) (Ioi 1) (Ioi 0) :=
      fun u hu => Set.mem_Ioi.mpr (mul_pos hε0 (lt_trans one_pos hu))
    have hSc : ContinuousOn (fun u : ℝ => Sb (ε * u)) (Ioi 1) :=
      continuousOn_Sb.comp (continuousOn_const.mul continuousOn_id) hεu
    have hFc : ContinuousOn (fun u : ℝ => Fbt q (ε * u)) (Ioi 1) :=
      (continuousOn_Fbt q hq).comp (continuousOn_const.mul continuousOn_id) hεu
    have hp' : ∀ n : ℕ, ContinuousOn (fun u : ℝ => u ^ n) (Ioi 1) := fun n => (continuous_pow n).continuousOn
    exact (((hF.sub hA).mul hz).mul hu2).sub ((((continuousOn_const.mul ((hp' p).mul hFc)).add
      (continuousOn_const.mul ((hp' p).mul hSc))).add (continuousOn_const.mul ((hp' (p + q + 1)).mul hSc))).add
      (continuousOn_const.mul ((hp' p).mul (hSc.mul hFc))))
  have hRint : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IntegrableOn (Rz ε) (Ioi 1) := by
    filter_upwards [hcont, hRbd] with ε hcε hbε
    refine Integrable.mono' hKint (hcε.aestronglyMeasurable measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi (fun u hu => ?_))
    rw [Real.norm_eq_abs]
    exact hbε u (le_of_lt hu)
  -- the rest tends to 0
  have hrest : Tendsto (fun ε => μ ε * ∫ u in Ioi (1 : ℝ), Rz ε u) (𝓝[>] 0) (𝓝 0) := by
    have hmeas : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (fun u => μ ε * Rz ε u) (volume.restrict (Ioi (1 : ℝ))) := by
      filter_upwards [hcont] with ε hcε
      exact (continuousOn_const.mul hcε).aestronglyMeasurable measurableSet_Ioi
    have hbd2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ u ∂(volume.restrict (Ioi (1 : ℝ))),
        ‖μ ε * Rz ε u‖ ≤ C * (Kr * (u ^ (p + q + 1) * Real.exp (-(c * u)))) := by
      filter_upwards [hRbd, hbd] with ε hbε hb
      refine ae_restrict_of_forall_mem measurableSet_Ioi (fun u hu => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul hb.2.2.2 (hbε u (le_of_lt hu)) (abs_nonneg _) hC
    have hint : Integrable (fun u : ℝ => C * (Kr * (u ^ (p + q + 1) * Real.exp (-(c * u)))))
        (volume.restrict (Ioi (1 : ℝ))) := hKint.const_mul C
    have hlim : ∀ᵐ u ∂(volume.restrict (Ioi (1 : ℝ))), Tendsto (fun ε => μ ε * Rz ε u) (𝓝[>] 0) (𝓝 0) := by
      refine ae_restrict_of_forall_mem measurableSet_Ioi (fun u hu => ?_)
      have hu1 : 1 ≤ u := le_of_lt hu
      have hu0 : 0 < u := by linarith
      have hg : Tendsto (fun ε => |ρ| * u ^ p * ((C + |s| / (2 * π)) * |μ ε * KR ε u|
          + |μ ε * HX ε u| * ((3 * C + |τ| * Fq) * u ^ (q + 1)))) (𝓝[>] 0) (𝓝 0) := by
        have h := ((((hμK u hu1).abs.const_mul (C + |s| / (2 * π))).add
          ((hμH u hu1).abs.mul_const ((3 * C + |τ| * Fq) * u ^ (q + 1)))).const_mul (|ρ| * u ^ p))
        simpa using h
      refine squeeze_zero_norm' ?_ hg
      filter_upwards [hRest, hK, hbd, hev] with ε hR hk hb hε
      obtain ⟨hα, hcz, hβ, -⟩ := hb
      have hε0 : 0 < ε := hε.1
      have hεu : 0 < ε * u := mul_pos hε0 hu0
      have hS := Sb_le hεu
      have hS0 := (Sb_pos hεu).le
      have hF := abs_Fbt_le q hq hεu.le
      rw [← hFq] at hF
      have hε1 : ε ^ (a - 2) ≤ 1 := pow_le_one₀ hε0.le hε.2.le
      have hεS : ε ^ (a - 1) * Sb (ε * u) ≤ 1 / (2 * π) := eps_Sb_le ha hε0 hε.2.le hu1
      have hεS0 : 0 ≤ ε ^ (a - 1) * Sb (ε * u) := mul_nonneg (pow_nonneg hε0.le _) hS0
      have hup : 1 ≤ u ^ (q + 1) := one_le_pow₀ hu1
      have hKu := hk u hu1
      have hE1 : Real.exp (-(c * u)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hbr : |cz ε + β ε * u ^ (q + 1) + τ * Fbt q (ε * u) + KR ε u| ≤ (3 * C + |τ| * Fq) * u ^ (q + 1) := by
        have a1 := abs_add_le (cz ε + β ε * u ^ (q + 1) + τ * Fbt q (ε * u)) (KR ε u)
        have a2 := abs_add_le (cz ε + β ε * u ^ (q + 1)) (τ * Fbt q (ε * u))
        have a3 := abs_add_le (cz ε) (β ε * u ^ (q + 1))
        have a4 : |β ε * u ^ (q + 1)| ≤ C * u ^ (q + 1) := by
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ u ^ (q + 1))]
          exact mul_le_mul_of_nonneg_right hβ (by positivity)
        have a5 : |τ * Fbt q (ε * u)| ≤ |τ| * Fq := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left hF (abs_nonneg _)
        have a6 : |KR ε u| ≤ C := le_trans hKu (mul_le_of_le_one_right hC hE1)
        have a7 : C ≤ C * u ^ (q + 1) := le_mul_of_one_le_right hC hup
        have a8 : |τ| * Fq ≤ |τ| * Fq * u ^ (q + 1) := le_mul_of_one_le_right (by positivity) hup
        linarith
      rw [Real.norm_eq_abs, hR u hu1]
      have e : μ ε * (ρ * u ^ p * (α ε * KR ε u + s * ε ^ (a - 1) * Sb (ε * u) * KR ε u
          + HX ε u * (cz ε + β ε * u ^ (q + 1) + τ * Fbt q (ε * u) + KR ε u)))
          = ρ * u ^ p * ((α ε + s * (ε ^ (a - 1) * Sb (ε * u))) * (μ ε * KR ε u)
            + (μ ε * HX ε u) * (cz ε + β ε * u ^ (q + 1) + τ * Fbt q (ε * u) + KR ε u)) := by ring
      rw [e, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hu0.le _)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have c1 := abs_add_le ((α ε + s * (ε ^ (a - 1) * Sb (ε * u))) * (μ ε * KR ε u))
        ((μ ε * HX ε u) * (cz ε + β ε * u ^ (q + 1) + τ * Fbt q (ε * u) + KR ε u))
      have c2 : |(α ε + s * (ε ^ (a - 1) * Sb (ε * u))) * (μ ε * KR ε u)| ≤ (C + |s| / (2 * π)) * |μ ε * KR ε u| := by
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        have d1 := abs_add_le (α ε) (s * (ε ^ (a - 1) * Sb (ε * u)))
        have d2 : |s * (ε ^ (a - 1) * Sb (ε * u))| ≤ |s| / (2 * π) := by
          rw [abs_mul, abs_of_nonneg hεS0]
          calc |s| * (ε ^ (a - 1) * Sb (ε * u)) ≤ |s| * (1 / (2 * π)) := mul_le_mul_of_nonneg_left hεS (abs_nonneg _)
            _ = |s| / (2 * π) := by ring
        linarith
      have c3 : |(μ ε * HX ε u) * (cz ε + β ε * u ^ (q + 1) + τ * Fbt q (ε * u) + KR ε u)|
          ≤ |μ ε * HX ε u| * ((3 * C + |τ| * Fq) * u ^ (q + 1)) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hbr (abs_nonneg _)
      linarith
    have h := tendsto_integral_filter_of_dominated_convergence _ hmeas hbd2 hint hlim
    simp only [integral_zero] at h
    refine h.congr' ?_
    filter_upwards with ε
    exact integral_const_mul (μ ε) (Rz ε)
  -- the explicit pieces minus the leading part
  obtain ⟨p', hp'⟩ : ∃ p' : ℕ, p = p' + 1 := ⟨p - 1, by omega⟩
  have hEint : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IntegrableOn (fun u => E1 ε u + E2 ε u + E3 ε u + E4 ε u) (Ioi 1) := by
    filter_upwards [hev] with ε hε
    have hε0 : 0 < ε := hε.1
    have i1 : IntegrableOn (E1 ε) (Ioi 1) := (integrableOn_piece_F p q hq hε0).const_mul (ρ * α ε * τ)
    have i2 : IntegrableOn (E2 ε) (Ioi 1) := (integrableOn_piece_S p hε0).const_mul (ρ * s * ε ^ (a - 1) * cz ε)
    have i3 : IntegrableOn (E3 ε) (Ioi 1) :=
      (integrableOn_piece_S (p + q + 1) hε0).const_mul (ρ * s * ε ^ (a - 1) * β ε)
    have i4' : IntegrableOn (fun u => u ^ (p' + 1) * (Sb (ε * u) * Fbt q (ε * u))) (Ioi 1) :=
      integrableOn_piece_J p' q hq hε0
    rw [← hp'] at i4'
    have i4 : IntegrableOn (E4 ε) (Ioi 1) := i4'.const_mul (ρ * s * τ * ε ^ (a - 1))
    exact ((i1.add i2).add i3).add i4
  have hEeq : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∫ u in Ioi (1 : ℝ), E1 ε u + E2 ε u + E3 ε u + E4 ε u)
      - Lpair ρ s τ (α ε) (cz ε) (β ε) ε a p q
      = -(ρ * α ε * τ * ((ε ^ (p + 1))⁻¹ * (∫ V in Ioc (0 : ℝ) ε, V ^ p * Fbt q V)) + ρ * s * ε ^ (a - 1) * cz ε * ((ε ^ (p' + 1 + 1))⁻¹ * (∫ V in Ioc (0 : ℝ) ε, V ^ (p' + 1) * Sb V * 1))
        + ρ * s * ε ^ (a - 1) * β ε * ((ε ^ (p + q + 1 + 1))⁻¹ * (∫ V in Ioc (0 : ℝ) ε, V ^ (p + q + 1) * Sb V * 1))
        + ρ * s * τ * ε ^ (a - 1) * ((ε ^ (p' + 1 + 1))⁻¹ * (∫ V in Ioc (0 : ℝ) ε, V ^ (p' + 1) * Sb V * Fbt q V))) := by
    filter_upwards [hev] with ε hε
    have hε0 : 0 < ε := hε.1
    have i1 : IntegrableOn (E1 ε) (Ioi 1) := (integrableOn_piece_F p q hq hε0).const_mul (ρ * α ε * τ)
    have i2 : IntegrableOn (E2 ε) (Ioi 1) := (integrableOn_piece_S p hε0).const_mul (ρ * s * ε ^ (a - 1) * cz ε)
    have i3 : IntegrableOn (E3 ε) (Ioi 1) :=
      (integrableOn_piece_S (p + q + 1) hε0).const_mul (ρ * s * ε ^ (a - 1) * β ε)
    have i4' : IntegrableOn (fun u => u ^ (p' + 1) * (Sb (ε * u) * Fbt q (ε * u))) (Ioi 1) :=
      integrableOn_piece_J p' q hq hε0
    rw [← hp'] at i4'
    have i4 : IntegrableOn (E4 ε) (Ioi 1) := i4'.const_mul (ρ * s * τ * ε ^ (a - 1))
    have i12 : IntegrableOn (fun u => E1 ε u + E2 ε u) (Ioi 1) := i1.add i2
    have i123 : IntegrableOn (fun u => E1 ε u + E2 ε u + E3 ε u) (Ioi 1) := i12.add i3
    rw [integral_add i123 i4, integral_add i12 i3, integral_add i1 i2]
    have j1 : ∫ u in Ioi (1 : ℝ), E1 ε u = ρ * α ε * τ * ((ε ^ (p + 1))⁻¹
        * (Fbt (p + 1 + q) 0 / ((p : ℝ) + 1) - (∫ V in Ioc (0 : ℝ) ε, V ^ p * Fbt q V))) := by
      rw [← integral_piece_F p q hq hε0]
      exact integral_const_mul _ _
    have j2 : ∫ u in Ioi (1 : ℝ), E2 ε u = ρ * s * ε ^ (a - 1) * cz ε * ((ε ^ (p' + 1 + 1))⁻¹
        * (Fbt (p' + 1) 0 - (∫ V in Ioc (0 : ℝ) ε, V ^ (p' + 1) * Sb V * 1))) := by
      rw [← integral_piece_S p' hε0]
      show ∫ u in Ioi (1 : ℝ), ρ * s * ε ^ (a - 1) * cz ε * (u ^ p * Sb (ε * u)) = _
      rw [integral_const_mul, hp']
    have j3 : ∫ u in Ioi (1 : ℝ), E3 ε u = ρ * s * ε ^ (a - 1) * β ε * ((ε ^ (p + q + 1 + 1))⁻¹
        * (Fbt (p + q + 1) 0 - (∫ V in Ioc (0 : ℝ) ε, V ^ (p + q + 1) * Sb V * 1))) := by
      rw [← integral_piece_S (p + q) hε0]
      exact integral_const_mul _ _
    have j4 : ∫ u in Ioi (1 : ℝ), E4 ε u = ρ * s * τ * ε ^ (a - 1) * ((ε ^ (p' + 1 + 1))⁻¹
        * (Jb (p' + 1) q - (∫ V in Ioc (0 : ℝ) ε, V ^ (p' + 1) * Sb V * Fbt q V))) := by
      rw [← integral_piece_J p' q hq hε0]
      show ∫ u in Ioi (1 : ℝ), ρ * s * τ * ε ^ (a - 1) * (u ^ p * (Sb (ε * u) * Fbt q (ε * u))) = _
      rw [integral_const_mul, hp']
    rw [j1, j2, j3, j4]
    unfold Lpair
    rw [hp']
    ring
  have hcut : Tendsto (fun ε => μ ε * ((∫ u in Ioi (1 : ℝ), E1 ε u + E2 ε u + E3 ε u + E4 ε u)
      - Lpair ρ s τ (α ε) (cz ε) (β ε) ε a p q)) (𝓝[>] 0) (𝓝 0) := by
    have t1 : Tendsto (fun ε => μ ε * (ρ * α ε * τ * ((ε ^ (p + 1))⁻¹ * (∫ V in Ioc (0 : ℝ) ε, V ^ p * Fbt q V)))) (𝓝[>] 0) (𝓝 0) := by
      have hg : Tendsto (fun ε => |ρ * τ| * (Fq / ((p : ℝ) + 1)) * |μ ε * α ε|) (𝓝[>] 0) (𝓝 0) := by
        simpa using hμα.abs.const_mul (|ρ * τ| * (Fq / ((p : ℝ) + 1)))
      refine squeeze_zero_norm' ?_ hg
      filter_upwards [hev] with ε hε
      have hε0 : 0 < ε := hε.1
      have hb := abs_integral_Ioc_pow_le p hε0 hFq0 (F := Fbt q) (fun V hV _ => by rw [hFq]; exact abs_Fbt_le q hq hV.le)
      have hpos : 0 < ε ^ (p + 1) := pow_pos hε0 _
      rw [Real.norm_eq_abs]
      have e : μ ε * (ρ * α ε * τ * ((ε ^ (p + 1))⁻¹ * (∫ V in Ioc (0 : ℝ) ε, V ^ p * Fbt q V))) = (ρ * τ) * (μ ε * α ε) * ((ε ^ (p + 1))⁻¹ * (∫ V in Ioc (0 : ℝ) ε, V ^ p * Fbt q V)) := by ring
      rw [e, abs_mul (ρ * τ * (μ ε * α ε)), abs_mul (ρ * τ) (μ ε * α ε), abs_mul (ε ^ (p + 1))⁻¹,
        abs_of_pos (inv_pos.mpr hpos)]
      have h2 : (ε ^ (p + 1))⁻¹ * |(∫ V in Ioc (0 : ℝ) ε, V ^ p * Fbt q V)| ≤ Fq / ((p : ℝ) + 1) := by
        calc (ε ^ (p + 1))⁻¹ * |(∫ V in Ioc (0 : ℝ) ε, V ^ p * Fbt q V)| ≤ (ε ^ (p + 1))⁻¹ * (Fq * (ε ^ (p + 1) / ((p : ℝ) + 1))) :=
              mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hpos.le)
          _ = Fq / ((p : ℝ) + 1) := by
            rw [show (ε ^ (p + 1))⁻¹ * (Fq * (ε ^ (p + 1) / ((p : ℝ) + 1)))
                = ((ε ^ (p + 1))⁻¹ * ε ^ (p + 1)) * (Fq / ((p : ℝ) + 1)) by ring, inv_mul_cancel₀ hpos.ne', one_mul]
      calc |ρ * τ| * |μ ε * α ε| * ((ε ^ (p + 1))⁻¹ * |(∫ V in Ioc (0 : ℝ) ε, V ^ p * Fbt q V)|) ≤ |ρ * τ| * |μ ε * α ε| * (Fq / ((p : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = _ := by ring
    have tS : ∀ (K0 : ℝ) (m : ℕ) (k cc : ℝ → ℝ) (Ck B : ℝ), 0 ≤ Ck → 0 ≤ B → (∀ᶠ ε in 𝓝[>] (0 : ℝ), |k ε| ≤ Ck)
        → (∀ᶠ ε in 𝓝[>] (0 : ℝ), |cc ε| ≤ B / (2 * π) * (ε ^ (m + 1) / ((m : ℝ) + 1)))
        → Tendsto (fun ε => μ ε * (K0 * ε ^ (a - 1) * k ε * ((ε ^ (m + 1 + 1))⁻¹ * cc ε))) (𝓝[>] 0) (𝓝 0) := by
      intro K0 m k cc Ck B hCk hB hk hcc
      have hg : Tendsto (fun ε => |K0| * Ck * (B / (2 * π) * (1 / ((m : ℝ) + 1))) * |μ ε * ε ^ (a - 2)|)
          (𝓝[>] 0) (𝓝 0) := by
        simpa using hμε.abs.const_mul (|K0| * Ck * (B / (2 * π) * (1 / ((m : ℝ) + 1))))
      refine squeeze_zero_norm' ?_ hg
      filter_upwards [hev, hk, hcc] with ε hε hkε hccε
      have hε0 : 0 < ε := hε.1
      have hcut' := eps_pow_cut hε0 ha (m + 1)
      have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      rw [Real.norm_eq_abs]
      calc |μ ε * (K0 * ε ^ (a - 1) * k ε * ((ε ^ (m + 1 + 1))⁻¹ * cc ε))|
          = |K0| * |k ε| * |μ ε| * (ε ^ (a - 1) * (ε ^ (m + 1 + 1))⁻¹ * |cc ε|) := by
            simp only [abs_mul, abs_inv, abs_pow, abs_of_pos hε0]
            ring
        _ ≤ |K0| * Ck * |μ ε| * (ε ^ (a - 1) * (ε ^ (m + 1 + 1))⁻¹ * (B / (2 * π) * (ε ^ (m + 1) / ((m : ℝ) + 1)))) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkε (abs_nonneg _)) (abs_nonneg _))
              (mul_le_mul_of_nonneg_left hccε (by positivity)) (by positivity) (by positivity)
        _ = |K0| * Ck * (B / (2 * π) * (1 / ((m : ℝ) + 1))) * (|μ ε| * (ε ^ (a - 1) * (ε ^ (m + 1 + 1))⁻¹ * ε ^ (m + 1))) := by
            ring
        _ = |K0| * Ck * (B / (2 * π) * (1 / ((m : ℝ) + 1))) * |μ ε * ε ^ (a - 2)| := by
            rw [hcut', abs_mul, abs_of_nonneg (pow_nonneg hε0.le _)]
    have hb2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |(∫ V in Ioc (0 : ℝ) ε, V ^ (p' + 1) * Sb V * 1)| ≤ 1 / (2 * π) * (ε ^ (p' + 1) / ((p' : ℝ) + 1)) := by
      filter_upwards [hev] with ε hε
      exact abs_integral_Ioc_Sb_le p' hε.1 zero_le_one (F := fun _ => 1) (fun V _ _ => by simp)
    have hb3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |(∫ V in Ioc (0 : ℝ) ε, V ^ (p + q + 1) * Sb V * 1)| ≤ 1 / (2 * π) * (ε ^ (p + q + 1) / (((p + q : ℕ) : ℝ) + 1)) := by
      filter_upwards [hev] with ε hε
      exact abs_integral_Ioc_Sb_le (p + q) hε.1 zero_le_one (F := fun _ => 1) (fun V _ _ => by simp)
    have hb4 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |(∫ V in Ioc (0 : ℝ) ε, V ^ (p' + 1) * Sb V * Fbt q V)| ≤ Fq / (2 * π) * (ε ^ (p' + 1) / ((p' : ℝ) + 1)) := by
      filter_upwards [hev] with ε hε
      exact abs_integral_Ioc_Sb_le p' hε.1 hFq0 (F := Fbt q) (fun V hV _ => by rw [hFq]; exact abs_Fbt_le q hq hV.le)
    have hcz' : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |cz ε| ≤ C := by
      filter_upwards [hbd] with ε hb
      exact hb.2.1
    have hβ' : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |β ε| ≤ C := by
      filter_upwards [hbd] with ε hb
      exact hb.2.2.1
    have t2 := tS (ρ * s) p' cz (fun ε => ∫ V in Ioc (0 : ℝ) ε, V ^ (p' + 1) * Sb V * 1) C 1 hC zero_le_one hcz' hb2
    have t3 := tS (ρ * s) (p + q) β (fun ε => ∫ V in Ioc (0 : ℝ) ε, V ^ (p + q + 1) * Sb V * 1) C 1 hC zero_le_one hβ' hb3
    have t4' := tS (ρ * s) p' (fun _ => τ) (fun ε => ∫ V in Ioc (0 : ℝ) ε, V ^ (p' + 1) * Sb V * Fbt q V) |τ| Fq (abs_nonneg τ) hFq0 (Eventually.of_forall (fun _ => le_rfl)) hb4
    have t4 : Tendsto (fun ε => μ ε * (ρ * s * τ * ε ^ (a - 1) * ((ε ^ (p' + 1 + 1))⁻¹ * (∫ V in Ioc (0 : ℝ) ε, V ^ (p' + 1) * Sb V * Fbt q V)))) (𝓝[>] 0) (𝓝 0) := by
      refine t4'.congr' (Eventually.of_forall (fun ε => ?_))
      ring
    have h := (((t1.add t2).add t3).add t4).neg
    rw [show -((0 : ℝ) + 0 + 0 + 0) = 0 by norm_num] at h
    refine h.congr' ?_
    filter_upwards [hEeq] with ε he
    rw [he]
    ring
  -- assembly
  have hdecomp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), μ ε * (Mstar (fun y => X ε y * R ε y) w
      - Lpair ρ s τ (α ε) (cz ε) (β ε) ε a p q - polZero (Apair ρ (α ε) (cz ε) (β ε) a q) w)
      = μ ε * (∫ y in Ioi (1 : ℝ), X ε y * R ε y * y ^ (w - 1))
        + μ ε * ((∫ u in Ioi (1 : ℝ), E1 ε u + E2 ε u + E3 ε u + E4 ε u) - Lpair ρ s τ (α ε) (cz ε) (β ε) ε a p q)
        + μ ε * (∫ u in Ioi (1 : ℝ), Rz ε u) := by
    filter_upwards [hPP, hRint, hEint] with ε hpp hri hei
    rw [hpp.Mstar_eq]
    unfold MsAB
    rw [polInf_zero]
    have htop' : ∫ y in Ioi (1 : ℝ), (X ε y * R ε y - (0 : Polynomial ℝ).eval y) * y ^ (w - 1)
        = ∫ y in Ioi (1 : ℝ), X ε y * R ε y * y ^ (w - 1) := by
      simp only [Polynomial.eval_zero, sub_zero]
    have hbot : ∫ y in Ioc (0 : ℝ) 1, (X ε y * R ε y - (Apair ρ (α ε) (cz ε) (β ε) a q).eval y⁻¹) * y ^ (w - 1)
        = ∫ u in Ioi (1 : ℝ), Bz ε u := by
      rw [integral_Ioc_inv_gen _ one_pos, inv_one]
      try rfl
    have hsplit : ∫ u in Ioi (1 : ℝ), Bz ε u
        = (∫ u in Ioi (1 : ℝ), E1 ε u + E2 ε u + E3 ε u + E4 ε u) + ∫ u in Ioi (1 : ℝ), Rz ε u := by
      rw [← integral_add hei hri]
      refine setIntegral_congr_fun measurableSet_Ioi (fun u _ => ?_)
      show Bz ε u = E1 ε u + E2 ε u + E3 ε u + E4 ε u + (Bz ε u - (E1 ε u + E2 ε u + E3 ε u + E4 ε u))
      ring
    rw [htop', hbot, hsplit]
    ring
  refine Tendsto.congr' (EventuallyEq.symm hdecomp) ?_
  have h := (htop.add hcut).add hrest
  rw [show (0 : ℝ) + 0 + 0 = 0 by norm_num] at h
  exact h

end Tower.C6
