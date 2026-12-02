import Mathlib
import Tower.C6.CurveTop

/-!
# The Gram rung, step 7 (part 4): the towers, termwise Taylor bounds and the `x`-derivative

With `m = p.1 + 1`, `J = p.2`: `twr a b x Y = Σ m^a (J + x)^b e^{-2πmY(J + x)}` (so `hT k = twr 0 (k - 1)`, `hT_eq_tw`), its termwise
`x`-derivative `twrx`, and the majorant `twU a b x₀ Y = Σ m^a (J + 1)^b e^{-2πmY(J + x₀)}` for `x ∈ [x₀, 1]`, which decays like
`e^{-πx₀Y}` (`twU_le`).  For `x₁, x₂ ∈ [x₀, 1]`:
`|twr(x₂) - twr(x₁) - (x₂ - x₁) twrx(x₁)| ≤ (b + 2πY)² twU_{a+2,b}(x₀, Y) (x₂ - x₁)²` (`tw_taylor`), hence `∂ₓ twr = twrx`
(`hasDerivAt_tw`), and `|twrx| ≤ (b + 2πY) twU_{a+1,b}` (`abs_twx_le`).
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

/-- The Taylor bound for one tower term `c (J + x)^b e^{-α(J + x)}` on `[x₀, 1]`. -/
theorem phi_taylor (b : ℕ) {c J α x0 x1 x2 : ℝ} (hc : 0 ≤ c) (hJ : 0 ≤ J) (hα : 0 ≤ α) (hx0 : 0 < x0)
    (h1 : x1 ∈ Icc x0 1) (h2 : x2 ∈ Icc x0 1) :
    |c * ((J + x2) ^ b * Real.exp (-(α * (J + x2)))) - c * ((J + x1) ^ b * Real.exp (-(α * (J + x1))))
        - (x2 - x1) * (c * (((b : ℝ) * (J + x1) ^ (b - 1) - α * (J + x1) ^ b) * Real.exp (-(α * (J + x1)))))|
      ≤ c * (((b : ℝ) + α) ^ 2 * (J + 1) ^ b * Real.exp (-(α * (J + x0)))) * (x2 - x1) ^ 2 := by
  have hu : ∀ x : ℝ, HasDerivAt (fun x : ℝ => J + x) 1 x := fun x => by
    simpa using (hasDerivAt_id x).const_add J
  have hp : ∀ (n : ℕ) (x : ℝ), HasDerivAt (fun x : ℝ => (J + x) ^ n) ((n : ℝ) * (J + x) ^ (n - 1)) x :=
    fun n x => by
      have h := (hu x).fun_pow n
      rwa [mul_one] at h
  have he : ∀ x : ℝ, HasDerivAt (fun x : ℝ => Real.exp (-(α * (J + x))))
      (Real.exp (-(α * (J + x))) * (-α)) x := fun x => by
    have h := (((hu x).const_mul α).fun_neg).exp
    rwa [mul_one] at h
  refine taylor2
    (f := fun x => c * ((J + x) ^ b * Real.exp (-(α * (J + x)))))
    (f' := fun x => c * (((b : ℝ) * (J + x) ^ (b - 1) - α * (J + x) ^ b) * Real.exp (-(α * (J + x)))))
    (f'' := fun x => c * (((b : ℝ) * (((b - 1 : ℕ) : ℝ) * (J + x) ^ (b - 1 - 1))
      - 2 * α * ((b : ℝ) * (J + x) ^ (b - 1)) + α ^ 2 * (J + x) ^ b) * Real.exp (-(α * (J + x)))))
    (lo := x0) (hi := 1)
    (fun x => (((hp b x).fun_mul (he x)).const_mul c).congr_deriv (by beta_reduce; ring))
    (fun x => (((((hp (b - 1) x).const_mul (b : ℝ)).fun_sub ((hp b x).const_mul α)).fun_mul (he x)).const_mul
      c).congr_deriv (by beta_reduce; ring))
    (fun x hx => ?_) h1 h2
  show |c * (((b : ℝ) * (((b - 1 : ℕ) : ℝ) * (J + x) ^ (b - 1 - 1))
      - 2 * α * ((b : ℝ) * (J + x) ^ (b - 1)) + α ^ 2 * (J + x) ^ b) * Real.exp (-(α * (J + x))))|
    ≤ c * (((b : ℝ) + α) ^ 2 * (J + 1) ^ b * Real.exp (-(α * (J + x0))))
  obtain ⟨hxl, hxu⟩ := hx
  have hz0 : 0 ≤ J + x := by linarith
  have hz1 : J + x ≤ J + 1 := by linarith
  have hJ1 : (1 : ℝ) ≤ J + 1 := by linarith
  have hpw : ∀ n : ℕ, n ≤ b → (J + x) ^ n ≤ (J + 1) ^ b := fun n hn =>
    (pow_le_pow_left₀ hz0 hz1 n).trans (pow_le_pow_right₀ hJ1 hn)
  have hpn : ∀ n : ℕ, 0 ≤ (J + x) ^ n := fun n => pow_nonneg hz0 n
  have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  have hb1 : (((b - 1 : ℕ)) : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr (Nat.sub_le b 1)
  have hb10 : (0 : ℝ) ≤ ((b - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hP : 0 ≤ (J + 1) ^ b := pow_nonneg (by linarith) b
  have h2α : 0 ≤ 2 * α := by linarith
  have hexp : Real.exp (-(α * (J + x))) ≤ Real.exp (-(α * (J + x0))) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (by linarith) hα))
  have hinner : |(b : ℝ) * (((b - 1 : ℕ) : ℝ) * (J + x) ^ (b - 1 - 1))
      - 2 * α * ((b : ℝ) * (J + x) ^ (b - 1)) + α ^ 2 * (J + x) ^ b| ≤ ((b : ℝ) + α) ^ 2 * (J + 1) ^ b := by
    have t1 : (b : ℝ) * (((b - 1 : ℕ) : ℝ) * (J + x) ^ (b - 1 - 1)) ≤ (b : ℝ) * ((b : ℝ) * (J + 1) ^ b) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hb1 (hpw _ (by omega)) (hpn _) hb0) hb0
    have t1' : 0 ≤ (b : ℝ) * (((b - 1 : ℕ) : ℝ) * (J + x) ^ (b - 1 - 1)) :=
      mul_nonneg hb0 (mul_nonneg hb10 (hpn _))
    have t2 : 2 * α * ((b : ℝ) * (J + x) ^ (b - 1)) ≤ 2 * α * ((b : ℝ) * (J + 1) ^ b) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hpw _ (by omega)) hb0) h2α
    have t2' : 0 ≤ 2 * α * ((b : ℝ) * (J + x) ^ (b - 1)) := mul_nonneg h2α (mul_nonneg hb0 (hpn _))
    have t3 : α ^ 2 * (J + x) ^ b ≤ α ^ 2 * (J + 1) ^ b := mul_le_mul_of_nonneg_left (hpw b le_rfl) (sq_nonneg α)
    have t3' : 0 ≤ α ^ 2 * (J + x) ^ b := mul_nonneg (sq_nonneg α) (hpn b)
    have e : ((b : ℝ) + α) ^ 2 * (J + 1) ^ b
        = (b : ℝ) * ((b : ℝ) * (J + 1) ^ b) + 2 * α * ((b : ℝ) * (J + 1) ^ b) + α ^ 2 * (J + 1) ^ b := by ring
    rw [e, abs_le]
    constructor <;> linarith
  rw [abs_mul, abs_of_nonneg hc, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul hinner hexp (Real.exp_pos _).le (mul_nonneg (sq_nonneg _) hP)) hc

/-! ### The tower sums -/

/-- `twr a b x Y = Σ m^a (J + x)^b e^{-2πmY(J + x)}`. -/
noncomputable def twr (a b : ℕ) (x Y : ℝ) : ℝ := ∑' p : ℕ × ℕ, ((p.1 : ℝ) + 1) ^ a * (((p.2 : ℝ) + x) ^ b * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * Y * ((p.2 : ℝ) + x))))

/-- The termwise `x`-derivative of `twr`. -/
noncomputable def twrx (a b : ℕ) (x Y : ℝ) : ℝ := ∑' p : ℕ × ℕ, ((p.1 : ℝ) + 1) ^ a * (((b : ℝ) * ((p.2 : ℝ) + x) ^ (b - 1) - 2 * π * ((p.1 : ℝ) + 1) * Y * ((p.2 : ℝ) + x) ^ b) * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * Y * ((p.2 : ℝ) + x))))

/-- The majorant `twU a b x₀ Y = Σ m^a (J + 1)^b e^{-2πmY(J + x₀)}`. -/
noncomputable def twU (a b : ℕ) (x0 Y : ℝ) : ℝ := ∑' p : ℕ × ℕ, ((p.1 : ℝ) + 1) ^ a * (((p.2 : ℝ) + 1) ^ b * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * Y * ((p.2 : ℝ) + x0))))

theorem hT_eq_tw (k : ℕ) (x Y : ℝ) : hT k x Y = twr 0 (k - 1) x Y := by
  unfold hT twr
  refine tsum_congr (fun p => ?_)
  have e : 2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x) * Y = 2 * π * ((p.1 : ℝ) + 1) * Y * ((p.2 : ℝ) + x) := by ring
  rw [e, pow_zero, one_mul]

theorem summable_twU (a b : ℕ) {x0 Y : ℝ} (hx0 : 0 < x0) (hY : 0 < Y) :
    Summable fun p : ℕ × ℕ => ((p.1 : ℝ) + 1) ^ a * (((p.2 : ℝ) + 1) ^ b * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * Y * ((p.2 : ℝ) + x0)))) := by
  refine (summable_tower_bound a b hx0 hY).congr (fun p => ?_)
  beta_reduce
  have e : 2 * π * ((p.1 : ℝ) + 1) * Y * ((p.2 : ℝ) + x0) = 2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x0) * Y := by ring
  rw [e]
  ring

theorem twU_nonneg (a b : ℕ) (x0 Y : ℝ) : 0 ≤ twU a b x0 Y :=
  tsum_nonneg (fun p => mul_nonneg (by positivity) (mul_nonneg (by positivity) (Real.exp_pos _).le))

theorem twU_le (a b : ℕ) {x0 Y : ℝ} (hx0 : 0 < x0) (hY : 1 ≤ Y) :
    twU a b x0 Y ≤ twU a b x0 (1 / 2) * Real.exp (-(π * x0 * Y)) := by
  have hY0 : 0 < Y := by linarith
  have hs1 := summable_twU a b hx0 hY0
  have hs2 := summable_twU a b hx0 (by norm_num : (0 : ℝ) < 1 / 2)
  unfold twU
  rw [← tsum_mul_right]
  refine hs1.tsum_le_tsum (fun p => ?_) (hs2.mul_right _)
  have hm : (0 : ℝ) ≤ (p.1 : ℝ) := Nat.cast_nonneg _
  have hJ : (0 : ℝ) ≤ (p.2 : ℝ) := Nat.cast_nonneg _
  have hpi := Real.pi_pos
  have hb : x0 ≤ ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x0) := by nlinarith
  have he : Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * Y * ((p.2 : ℝ) + x0))) ≤ Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * (1 / 2) * ((p.2 : ℝ) + x0))) * Real.exp (-(π * x0 * Y)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h1 : 0 ≤ π * ((((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x0)) * (Y - 1)) :=
      mul_nonneg hpi.le (mul_nonneg (by positivity) (by linarith))
    have h2 : 0 ≤ π * (Y * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x0) - x0)) :=
      mul_nonneg hpi.le (mul_nonneg hY0.le (by linarith))
    nlinarith [h1, h2]
  have hp : 0 ≤ ((p.1 : ℝ) + 1) ^ a * ((p.2 : ℝ) + 1) ^ b := by positivity
  calc ((p.1 : ℝ) + 1) ^ a * (((p.2 : ℝ) + 1) ^ b * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * Y * ((p.2 : ℝ) + x0))))
      = ((p.1 : ℝ) + 1) ^ a * ((p.2 : ℝ) + 1) ^ b * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * Y * ((p.2 : ℝ) + x0))) := by ring
    _ ≤ ((p.1 : ℝ) + 1) ^ a * ((p.2 : ℝ) + 1) ^ b * (Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * (1 / 2) * ((p.2 : ℝ) + x0))) * Real.exp (-(π * x0 * Y))) :=
        mul_le_mul_of_nonneg_left he hp
    _ = ((p.1 : ℝ) + 1) ^ a * (((p.2 : ℝ) + 1) ^ b * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * (1 / 2) * ((p.2 : ℝ) + x0)))) * Real.exp (-(π * x0 * Y)) := by ring

/-! ### Term bounds on `[x₀, 1]` -/

theorem tw_term_le (a b : ℕ) {x0 x Y : ℝ} (hx0 : 0 < x0) (hx : x ∈ Icc x0 1) (hY : 0 < Y) (p : ℕ × ℕ) :
    |((p.1 : ℝ) + 1) ^ a * (((p.2 : ℝ) + x) ^ b * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * Y * ((p.2 : ℝ) + x))))| ≤ ((p.1 : ℝ) + 1) ^ a * (((p.2 : ℝ) + 1) ^ b * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * Y * ((p.2 : ℝ) + x0)))) := by
  obtain ⟨hxl, hxu⟩ := hx
  have hJ : (0 : ℝ) ≤ (p.2 : ℝ) := Nat.cast_nonneg _
  have hm : (0 : ℝ) ≤ (p.1 : ℝ) := Nat.cast_nonneg _
  have hm1 : (1 : ℝ) ≤ ((p.1 : ℝ) + 1) := by linarith
  have hma : 0 ≤ ((p.1 : ℝ) + 1) ^ a := pow_nonneg (by linarith) a
  have hα : 0 ≤ 2 * π * ((p.1 : ℝ) + 1) * Y := by positivity
  have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  have hz0 : 0 ≤ (p.2 : ℝ) + x := by linarith
  have hexp : Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * Y * ((p.2 : ℝ) + x))) ≤ Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * Y * ((p.2 : ℝ) + x0))) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (by linarith) hα))
  have hpw : ((p.2 : ℝ) + x) ^ b ≤ ((p.2 : ℝ) + 1) ^ b := pow_le_pow_left₀ hz0 (by linarith) b
  rw [abs_of_nonneg (mul_nonneg hma (mul_nonneg (pow_nonneg hz0 b) (Real.exp_pos _).le))]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul hpw hexp (Real.exp_pos _).le (pow_nonneg (by linarith) b)) hma

theorem twx_term_le (a b : ℕ) {x0 x Y : ℝ} (hx0 : 0 < x0) (hx : x ∈ Icc x0 1) (hY : 0 < Y) (p : ℕ × ℕ) :
    |((p.1 : ℝ) + 1) ^ a * (((b : ℝ) * ((p.2 : ℝ) + x) ^ (b - 1) - 2 * π * ((p.1 : ℝ) + 1) * Y * ((p.2 : ℝ) + x) ^ b) * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * Y * ((p.2 : ℝ) + x))))| ≤ ((b : ℝ) + 2 * π * Y) * (((p.1 : ℝ) + 1) ^ (a + 1) * (((p.2 : ℝ) + 1) ^ b * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * Y * ((p.2 : ℝ) + x0))))) := by
  obtain ⟨hxl, hxu⟩ := hx
  have hJ : (0 : ℝ) ≤ (p.2 : ℝ) := Nat.cast_nonneg _
  have hm : (0 : ℝ) ≤ (p.1 : ℝ) := Nat.cast_nonneg _
  have hm1 : (1 : ℝ) ≤ ((p.1 : ℝ) + 1) := by linarith
  have hma : 0 ≤ ((p.1 : ℝ) + 1) ^ a := pow_nonneg (by linarith) a
  have hα : 0 ≤ 2 * π * ((p.1 : ℝ) + 1) * Y := by positivity
  have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  have hz0 : 0 ≤ (p.2 : ℝ) + x := by linarith
  have hz1 : (p.2 : ℝ) + x ≤ (p.2 : ℝ) + 1 := by linarith
  have hJ1 : (1 : ℝ) ≤ (p.2 : ℝ) + 1 := by linarith
  have hP : 0 ≤ ((p.2 : ℝ) + 1) ^ b := pow_nonneg (by linarith) b
  have hexp : Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * Y * ((p.2 : ℝ) + x))) ≤ Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * Y * ((p.2 : ℝ) + x0))) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (by linarith) hα))
  have hpw : ((p.2 : ℝ) + x) ^ b ≤ ((p.2 : ℝ) + 1) ^ b := pow_le_pow_left₀ hz0 hz1 b
  have hpw1 : ((p.2 : ℝ) + x) ^ (b - 1) ≤ ((p.2 : ℝ) + 1) ^ b :=
    (pow_le_pow_left₀ hz0 hz1 _).trans (pow_le_pow_right₀ hJ1 (Nat.sub_le b 1))
  have hinner : |(b : ℝ) * ((p.2 : ℝ) + x) ^ (b - 1) - 2 * π * ((p.1 : ℝ) + 1) * Y * ((p.2 : ℝ) + x) ^ b|
      ≤ ((p.1 : ℝ) + 1) * ((b : ℝ) + 2 * π * Y) * ((p.2 : ℝ) + 1) ^ b := by
    have t1 : (b : ℝ) * ((p.2 : ℝ) + x) ^ (b - 1) ≤ (b : ℝ) * ((p.2 : ℝ) + 1) ^ b := mul_le_mul_of_nonneg_left hpw1 hb0
    have t1' : 0 ≤ (b : ℝ) * ((p.2 : ℝ) + x) ^ (b - 1) := mul_nonneg hb0 (pow_nonneg hz0 _)
    have t2 : 2 * π * ((p.1 : ℝ) + 1) * Y * ((p.2 : ℝ) + x) ^ b ≤ 2 * π * ((p.1 : ℝ) + 1) * Y * ((p.2 : ℝ) + 1) ^ b :=
      mul_le_mul_of_nonneg_left hpw hα
    have t2' : 0 ≤ 2 * π * ((p.1 : ℝ) + 1) * Y * ((p.2 : ℝ) + x) ^ b := mul_nonneg hα (pow_nonneg hz0 b)
    have t4 : (b : ℝ) * ((p.2 : ℝ) + 1) ^ b ≤ ((p.1 : ℝ) + 1) * ((b : ℝ) * ((p.2 : ℝ) + 1) ^ b) :=
      le_mul_of_one_le_left (mul_nonneg hb0 hP) hm1
    have e : ((p.1 : ℝ) + 1) * ((b : ℝ) + 2 * π * Y) * ((p.2 : ℝ) + 1) ^ b
        = ((p.1 : ℝ) + 1) * ((b : ℝ) * ((p.2 : ℝ) + 1) ^ b) + 2 * π * ((p.1 : ℝ) + 1) * Y * ((p.2 : ℝ) + 1) ^ b := by ring
    rw [e, abs_le]
    constructor <;> linarith
  have hY0 : 0 ≤ Y := hY.le
  have hBY : 0 ≤ ((p.1 : ℝ) + 1) * ((b : ℝ) + 2 * π * Y) * ((p.2 : ℝ) + 1) ^ b := by positivity
  rw [abs_mul, abs_of_nonneg hma, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc ((p.1 : ℝ) + 1) ^ a * (|(b : ℝ) * ((p.2 : ℝ) + x) ^ (b - 1) - 2 * π * ((p.1 : ℝ) + 1) * Y * ((p.2 : ℝ) + x) ^ b| * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * Y * ((p.2 : ℝ) + x))))
      ≤ ((p.1 : ℝ) + 1) ^ a * (((p.1 : ℝ) + 1) * ((b : ℝ) + 2 * π * Y) * ((p.2 : ℝ) + 1) ^ b * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * Y * ((p.2 : ℝ) + x0)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hinner hexp (Real.exp_pos _).le hBY) hma
    _ = ((b : ℝ) + 2 * π * Y) * (((p.1 : ℝ) + 1) ^ (a + 1) * (((p.2 : ℝ) + 1) ^ b * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * Y * ((p.2 : ℝ) + x0))))) := by ring

theorem tw_term_taylor (a b : ℕ) {x0 x1 x2 Y : ℝ} (hx0 : 0 < x0) (h1 : x1 ∈ Icc x0 1) (h2 : x2 ∈ Icc x0 1)
    (hY : 0 < Y) (p : ℕ × ℕ) :
    |((p.1 : ℝ) + 1) ^ a * (((p.2 : ℝ) + x2) ^ b * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * Y * ((p.2 : ℝ) + x2)))) - ((p.1 : ℝ) + 1) ^ a * (((p.2 : ℝ) + x1) ^ b * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * Y * ((p.2 : ℝ) + x1))))
        - (x2 - x1) * (((p.1 : ℝ) + 1) ^ a * (((b : ℝ) * ((p.2 : ℝ) + x1) ^ (b - 1) - 2 * π * ((p.1 : ℝ) + 1) * Y * ((p.2 : ℝ) + x1) ^ b) * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * Y * ((p.2 : ℝ) + x1)))))|
      ≤ ((b : ℝ) + 2 * π * Y) ^ 2 * (((p.1 : ℝ) + 1) ^ (a + 2) * (((p.2 : ℝ) + 1) ^ b * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * Y * ((p.2 : ℝ) + x0))))) * (x2 - x1) ^ 2 := by
  have hJ : (0 : ℝ) ≤ (p.2 : ℝ) := Nat.cast_nonneg _
  have hm : (0 : ℝ) ≤ (p.1 : ℝ) := Nat.cast_nonneg _
  have hm1 : (1 : ℝ) ≤ ((p.1 : ℝ) + 1) := by linarith
  have hma : 0 ≤ ((p.1 : ℝ) + 1) ^ a := pow_nonneg (by linarith) a
  have hα : 0 ≤ 2 * π * ((p.1 : ℝ) + 1) * Y := by positivity
  have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  have h := phi_taylor b hma hJ hα hx0 h1 h2
  refine h.trans ?_
  have hba : (b : ℝ) + 2 * π * ((p.1 : ℝ) + 1) * Y ≤ ((p.1 : ℝ) + 1) * ((b : ℝ) + 2 * π * Y) := by
    have e : ((p.1 : ℝ) + 1) * ((b : ℝ) + 2 * π * Y) = (b : ℝ) + 2 * π * ((p.1 : ℝ) + 1) * Y + (((p.1 : ℝ) + 1) - 1) * (b : ℝ) := by ring
    have h3 : 0 ≤ (((p.1 : ℝ) + 1) - 1) * (b : ℝ) := mul_nonneg (by linarith) hb0
    linarith
  have hsq : ((b : ℝ) + 2 * π * ((p.1 : ℝ) + 1) * Y) ^ 2 ≤ (((p.1 : ℝ) + 1) * ((b : ℝ) + 2 * π * Y)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) hba 2
  have hPe : 0 ≤ ((p.2 : ℝ) + 1) ^ b * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * Y * ((p.2 : ℝ) + x0))) :=
    mul_nonneg (pow_nonneg (by linarith) b) (Real.exp_pos _).le
  have hx2 : 0 ≤ (x2 - x1) ^ 2 := sq_nonneg _
  calc ((p.1 : ℝ) + 1) ^ a * (((b : ℝ) + 2 * π * ((p.1 : ℝ) + 1) * Y) ^ 2 * ((p.2 : ℝ) + 1) ^ b * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * Y * ((p.2 : ℝ) + x0)))) * (x2 - x1) ^ 2
      = ((b : ℝ) + 2 * π * ((p.1 : ℝ) + 1) * Y) ^ 2 * (((p.1 : ℝ) + 1) ^ a * (((p.2 : ℝ) + 1) ^ b * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * Y * ((p.2 : ℝ) + x0)))) * (x2 - x1) ^ 2) := by ring
    _ ≤ (((p.1 : ℝ) + 1) * ((b : ℝ) + 2 * π * Y)) ^ 2 * (((p.1 : ℝ) + 1) ^ a * (((p.2 : ℝ) + 1) ^ b * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * Y * ((p.2 : ℝ) + x0)))) * (x2 - x1) ^ 2) :=
        mul_le_mul_of_nonneg_right hsq (mul_nonneg (mul_nonneg hma hPe) hx2)
    _ = ((b : ℝ) + 2 * π * Y) ^ 2 * (((p.1 : ℝ) + 1) ^ (a + 2) * (((p.2 : ℝ) + 1) ^ b * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * Y * ((p.2 : ℝ) + x0))))) * (x2 - x1) ^ 2 := by ring

/-! ### The sums on `[x₀, 1]` -/

theorem summable_tw (a b : ℕ) {x0 x Y : ℝ} (hx0 : 0 < x0) (hx : x ∈ Icc x0 1) (hY : 0 < Y) :
    Summable fun p : ℕ × ℕ => ((p.1 : ℝ) + 1) ^ a * (((p.2 : ℝ) + x) ^ b * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * Y * ((p.2 : ℝ) + x)))) :=
  Summable.of_norm_bounded (summable_twU a b hx0 hY)
    (fun p => (Real.norm_eq_abs _).le.trans (tw_term_le a b hx0 hx hY p))

theorem summable_twx (a b : ℕ) {x0 x Y : ℝ} (hx0 : 0 < x0) (hx : x ∈ Icc x0 1) (hY : 0 < Y) :
    Summable fun p : ℕ × ℕ => ((p.1 : ℝ) + 1) ^ a * (((b : ℝ) * ((p.2 : ℝ) + x) ^ (b - 1) - 2 * π * ((p.1 : ℝ) + 1) * Y * ((p.2 : ℝ) + x) ^ b) * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * Y * ((p.2 : ℝ) + x)))) :=
  Summable.of_norm_bounded ((summable_twU (a + 1) b hx0 hY).mul_left ((b : ℝ) + 2 * π * Y))
    (fun p => (Real.norm_eq_abs _).le.trans (twx_term_le a b hx0 hx hY p))

theorem abs_tw_le (a b : ℕ) {x0 x Y : ℝ} (hx0 : 0 < x0) (hx : x ∈ Icc x0 1) (hY : 0 < Y) :
    |twr a b x Y| ≤ twU a b x0 Y := by
  have h := tsum_of_norm_bounded (summable_twU a b hx0 hY).hasSum
    (fun p => (Real.norm_eq_abs _).le.trans (tw_term_le a b hx0 hx hY p))
  rw [Real.norm_eq_abs] at h
  exact h

theorem abs_twx_le (a b : ℕ) {x0 x Y : ℝ} (hx0 : 0 < x0) (hx : x ∈ Icc x0 1) (hY : 0 < Y) :
    |twrx a b x Y| ≤ ((b : ℝ) + 2 * π * Y) * twU (a + 1) b x0 Y := by
  have h := tsum_of_norm_bounded ((summable_twU (a + 1) b hx0 hY).hasSum.mul_left ((b : ℝ) + 2 * π * Y))
    (fun p => (Real.norm_eq_abs _).le.trans (twx_term_le a b hx0 hx hY p))
  rw [Real.norm_eq_abs] at h
  exact h

theorem tw_taylor (a b : ℕ) {x0 x1 x2 Y : ℝ} (hx0 : 0 < x0) (h1 : x1 ∈ Icc x0 1) (h2 : x2 ∈ Icc x0 1)
    (hY : 0 < Y) :
    |twr a b x2 Y - twr a b x1 Y - (x2 - x1) * twrx a b x1 Y|
      ≤ ((b : ℝ) + 2 * π * Y) ^ 2 * twU (a + 2) b x0 Y * (x2 - x1) ^ 2 := by
  have e2 : HasSum (fun p : ℕ × ℕ => ((p.1 : ℝ) + 1) ^ a * (((p.2 : ℝ) + x2) ^ b * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * Y * ((p.2 : ℝ) + x2))))) (twr a b x2 Y) := (summable_tw a b hx0 h2 hY).hasSum
  have e1 : HasSum (fun p : ℕ × ℕ => ((p.1 : ℝ) + 1) ^ a * (((p.2 : ℝ) + x1) ^ b * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * Y * ((p.2 : ℝ) + x1))))) (twr a b x1 Y) := (summable_tw a b hx0 h1 hY).hasSum
  have hd : HasSum (fun p : ℕ × ℕ => ((p.1 : ℝ) + 1) ^ a * (((b : ℝ) * ((p.2 : ℝ) + x1) ^ (b - 1) - 2 * π * ((p.1 : ℝ) + 1) * Y * ((p.2 : ℝ) + x1) ^ b) * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * Y * ((p.2 : ℝ) + x1))))) (twrx a b x1 Y) := (summable_twx a b hx0 h1 hY).hasSum
  have hsum := (e2.sub e1).sub (hd.mul_left (x2 - x1))
  have hB : HasSum (fun p : ℕ × ℕ => ((b : ℝ) + 2 * π * Y) ^ 2 * (((p.1 : ℝ) + 1) ^ (a + 2) * (((p.2 : ℝ) + 1) ^ b * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * Y * ((p.2 : ℝ) + x0))))) * (x2 - x1) ^ 2)
      (((b : ℝ) + 2 * π * Y) ^ 2 * twU (a + 2) b x0 Y * (x2 - x1) ^ 2) :=
    ((summable_twU (a + 2) b hx0 hY).hasSum.mul_left (((b : ℝ) + 2 * π * Y) ^ 2)).mul_right ((x2 - x1) ^ 2)
  refine (Real.norm_eq_abs _).symm.trans_le (hsum.norm_le_of_bounded hB (fun p => ?_))
  exact (Real.norm_eq_abs _).le.trans (tw_term_taylor a b hx0 h1 h2 hY p)

/-- **`∂ₓ twr = twrx`** on `0 < x < 1`. -/
theorem hasDerivAt_tw (a b : ℕ) {x Y : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hY : 0 < Y) :
    HasDerivAt (fun x => twr a b x Y) (twrx a b x Y) x := by
  have hδ : 0 < min (x / 2) (1 - x) := lt_min (by linarith) (by linarith)
  refine hasDerivAt_of_sq_bound (M := ((b : ℝ) + 2 * π * Y) ^ 2 * twU (a + 2) b (x / 2) Y) hδ (fun s hs => ?_)
  have hs1 : |s - x| < x / 2 := lt_of_lt_of_le hs (min_le_left _ _)
  have hs2 : |s - x| < 1 - x := lt_of_lt_of_le hs (min_le_right _ _)
  obtain ⟨l1, u1⟩ := abs_lt.mp hs1
  obtain ⟨l2, u2⟩ := abs_lt.mp hs2
  have h := tw_taylor a b (x0 := x / 2) (x1 := x) (x2 := s) (by linarith) ⟨by linarith, hx1.le⟩
    ⟨by linarith, by linarith⟩ hY
  rw [sq_abs]
  exact h

end Tower.C6
