import Mathlib
import Tower.C6.AnchorPsi1
import Tower.C6.T1Sums

/-!
# The anchor, Ψ-side step 2: a uniform bound, and `Pq` is jointly continuous

`|H_{j+1}(x, Z)| ≤ HC j · Z^{-(j+5/4)}` for every real `x` and `Z > 0` (**`abs_Hq_le_rpow`**), from
`e^{-u} ≤ k! u^{-s}` and `Σ m^{-5/4} n^{-(a+5/4)} < ∞`.  Hence for `i + j + 2 ≤ n` the integrand of `Pq (i+1) (j+1) x y n` is
dominated, uniformly in `(x, y) ∈ ℝ²`, by `gPq = C Z^{-1/2} e^{-πZ} + C' Z^n e^{-πZ}`, so

* **`integrableOn_Pq_all`**: the integrand is integrable for all real `x, y` (soft and level-1 points included);
* **`continuous_Pq`**: `(x, y) ↦ Pq (i+1) (j+1) x y n` is continuous on `ℝ × ℝ`.

At `t = 1/3 - s` every `Pq` term of `Ψ^S` therefore tends to its value at `s = 0`, the both-soft and level-1×soft terms included.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

/-- `e^{-u} ≤ k! u^{-s}` for `u > 0`, `0 ≤ s ≤ k`. -/
theorem exp_neg_le_rpow (k : ℕ) {s u : ℝ} (hs0 : 0 ≤ s) (hsk : s ≤ k) (hu : 0 < u) :
    Real.exp (-u) ≤ (k.factorial : ℝ) * u ^ (-s) := by
  have hf : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero k)
  rcases le_total u 1 with hu1 | hu1
  · have h1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h2 : (1 : ℝ) ≤ u ^ (-s) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu hu1 (by linarith)
    calc Real.exp (-u) ≤ 1 := h1
      _ ≤ (k.factorial : ℝ) * u ^ (-s) := one_le_mul_of_one_le_of_one_le hf h2
  · have h1 := exp_neg_le_factorial_div k hu
    have h2 : u ^ (-(k : ℝ)) ≤ u ^ (-s) := Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
    have h3 : (k.factorial : ℝ) / u ^ k = (k.factorial : ℝ) * u ^ (-(k : ℝ)) := by
      rw [Real.rpow_neg hu.le, Real.rpow_natCast, div_eq_mul_inv]
    calc Real.exp (-u) ≤ (k.factorial : ℝ) / u ^ k := h1
      _ = (k.factorial : ℝ) * u ^ (-(k : ℝ)) := h3
      _ ≤ (k.factorial : ℝ) * u ^ (-s) := mul_le_mul_of_nonneg_left h2 (by positivity)

theorem summable_shift_rpow {r : ℝ} (hr : r < -1) : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ r) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr hr)
  refine h.congr (fun n => ?_)
  rw [Nat.cast_add_one]

/-- `RC a = Σ_{m,n ≥ 1} m^{-5/4} n^{-(a+5/4)}`. -/
noncomputable def RC (a : ℕ) : ℝ :=
  ∑' p : ℕ × ℕ, ((p.1 : ℝ) + 1) ^ (-(5 / 4 : ℝ)) * ((p.2 : ℝ) + 1) ^ (-((a : ℝ) + 5 / 4))

theorem summable_RC (a : ℕ) :
    Summable (fun p : ℕ × ℕ => ((p.1 : ℝ) + 1) ^ (-(5 / 4 : ℝ)) * ((p.2 : ℝ) + 1) ^ (-((a : ℝ) + 5 / 4))) := by
  have h1 : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-(5 / 4 : ℝ))) := summable_shift_rpow (by norm_num)
  have h2 : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-((a : ℝ) + 5 / 4))) :=
    summable_shift_rpow (by have := Nat.cast_nonneg (α := ℝ) a; linarith)
  have p1 : (0 : ℕ → ℝ) ≤ fun n : ℕ => ((n : ℝ) + 1) ^ (-(5 / 4 : ℝ)) :=
    Pi.le_def.mpr (fun n => Real.rpow_nonneg (Nat.cast_add_one_pos n).le _)
  have p2 : (0 : ℕ → ℝ) ≤ fun n : ℕ => ((n : ℝ) + 1) ^ (-((a : ℝ) + 5 / 4)) :=
    Pi.le_def.mpr (fun n => Real.rpow_nonneg (Nat.cast_add_one_pos n).le _)
  have h := Summable.mul_of_nonneg h1 h2 p1 p2
  exact h

theorem RC_nonneg (a : ℕ) : 0 ≤ RC a :=
  tsum_nonneg (fun p => mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _))

theorem mnS_rpow_term (a : ℕ) {Z : ℝ} (hZ : 0 < Z) (p : ℕ × ℕ) :
    ((p.1 : ℝ) + 1) ^ a * ((p.2 : ℝ) + 1) ^ 0 * ew Z p
      ≤ ((a + 2).factorial : ℝ) * (2 * π * Z) ^ (-((a : ℝ) + 5 / 4))
        * (((p.1 : ℝ) + 1) ^ (-(5 / 4 : ℝ)) * ((p.2 : ℝ) + 1) ^ (-((a : ℝ) + 5 / 4))) := by
  have hm : 0 < (p.1 : ℝ) + 1 := by positivity
  have hn : 0 < (p.2 : ℝ) + 1 := by positivity
  have hc : 0 < 2 * π * Z := by positivity
  have hs0 : 0 ≤ (a : ℝ) + 5 / 4 := by positivity
  have hsk : (a : ℝ) + 5 / 4 ≤ ((a + 2 : ℕ) : ℝ) := by push_cast; linarith
  have hu : 0 < 2 * π * Z * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) := by positivity
  have he := exp_neg_le_rpow (a + 2) hs0 hsk hu
  have hew : ew Z p = Real.exp (-(2 * π * Z * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1))) := by
    unfold ew
    congr 1
    ring
  have hsplit : (2 * π * Z * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) ^ (-((a : ℝ) + 5 / 4))
      = (2 * π * Z) ^ (-((a : ℝ) + 5 / 4)) * ((p.1 : ℝ) + 1) ^ (-((a : ℝ) + 5 / 4))
        * ((p.2 : ℝ) + 1) ^ (-((a : ℝ) + 5 / 4)) := by
    rw [Real.mul_rpow (x := 2 * π * Z * ((p.1 : ℝ) + 1)) (y := (p.2 : ℝ) + 1) (by positivity) hn.le,
      Real.mul_rpow (x := 2 * π * Z) (y := (p.1 : ℝ) + 1) hc.le hm.le]
  have hmm : ((p.1 : ℝ) + 1) ^ a * ((p.1 : ℝ) + 1) ^ (-((a : ℝ) + 5 / 4)) = ((p.1 : ℝ) + 1) ^ (-(5 / 4 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hm]
    congr 1
    ring
  rw [hew, pow_zero, mul_one]
  calc ((p.1 : ℝ) + 1) ^ a * Real.exp (-(2 * π * Z * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)))
      ≤ ((p.1 : ℝ) + 1) ^ a
        * (((a + 2).factorial : ℝ) * (2 * π * Z * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) ^ (-((a : ℝ) + 5 / 4))) :=
        mul_le_mul_of_nonneg_left he (by positivity)
    _ = ((a + 2).factorial : ℝ) * (2 * π * Z) ^ (-((a : ℝ) + 5 / 4))
        * ((((p.1 : ℝ) + 1) ^ a * ((p.1 : ℝ) + 1) ^ (-((a : ℝ) + 5 / 4))) * ((p.2 : ℝ) + 1) ^ (-((a : ℝ) + 5 / 4))) := by
        rw [hsplit]
        ring
    _ = ((a + 2).factorial : ℝ) * (2 * π * Z) ^ (-((a : ℝ) + 5 / 4))
        * (((p.1 : ℝ) + 1) ^ (-(5 / 4 : ℝ)) * ((p.2 : ℝ) + 1) ^ (-((a : ℝ) + 5 / 4))) := by
        rw [hmm]

/-- **`S_{a,0}(Z) ≤ (a+2)! (2πZ)^{-(a+5/4)} RC a`** for `Z > 0`. -/
theorem mnS_le_rpow (a : ℕ) {Z : ℝ} (hZ : 0 < Z) :
    mnS a 0 Z ≤ ((a + 2).factorial : ℝ) * (2 * π * Z) ^ (-((a : ℝ) + 5 / 4)) * RC a := by
  have hS := (summable_RC a).mul_left (((a + 2).factorial : ℝ) * (2 * π * Z) ^ (-((a : ℝ) + 5 / 4)))
  unfold mnS RC
  rw [← tsum_mul_left]
  exact (summable_mn a 0 hZ).tsum_le_tsum (mnS_rpow_term a hZ) hS

/-- The constant of the uniform bound. -/
noncomputable def HC (j : ℕ) : ℝ := ((j + 2).factorial : ℝ) * (2 * π) ^ (-((j : ℝ) + 5 / 4)) * RC j

theorem HC_nonneg (j : ℕ) : 0 ≤ HC j := by
  unfold HC
  exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)) (RC_nonneg j)

/-- **`|H_{j+1}(x, Z)| ≤ HC j · Z^{-(j+5/4)}`**, uniformly in `x`. -/
theorem abs_Hq_le_rpow (j : ℕ) (x : ℝ) {Z : ℝ} (hZ : 0 < Z) :
    |Hq (j + 1) x Z| ≤ HC j * Z ^ (-((j : ℝ) + 5 / 4)) := by
  have h1 := abs_Hq_le (j + 1) x hZ
  rw [Nat.add_sub_cancel] at h1
  have h2 := mnS_le_rpow j hZ
  have e : ((j + 2).factorial : ℝ) * (2 * π * Z) ^ (-((j : ℝ) + 5 / 4)) * RC j
      = HC j * Z ^ (-((j : ℝ) + 5 / 4)) := by
    unfold HC
    rw [Real.mul_rpow (x := 2 * π) (y := Z) (by positivity) hZ.le]
    ring
  linarith

theorem abs_powHqHq_small (i j n : ℕ) (hn : i + j + 2 ≤ n) (x y : ℝ) {Z : ℝ} (hZ0 : 0 < Z) (hZ1 : Z ≤ 1) :
    |Z ^ n * (Hq (i + 1) x Z * Hq (j + 1) y Z)| ≤ HC i * HC j * Z ^ (-(1 / 2 : ℝ)) := by
  have hA := abs_Hq_le_rpow i x hZ0
  have hB := abs_Hq_le_rpow j y hZ0
  have hZn : 0 ≤ Z ^ n := pow_nonneg hZ0.le n
  rw [abs_mul, abs_mul, abs_of_nonneg hZn]
  have hprod : |Hq (i + 1) x Z| * |Hq (j + 1) y Z|
      ≤ (HC i * Z ^ (-((i : ℝ) + 5 / 4))) * (HC j * Z ^ (-((j : ℝ) + 5 / 4))) :=
    mul_le_mul hA hB (abs_nonneg _) (mul_nonneg (HC_nonneg i) (Real.rpow_nonneg hZ0.le _))
  have hexp : Z ^ n * (Z ^ (-((i : ℝ) + 5 / 4)) * Z ^ (-((j : ℝ) + 5 / 4))) = Z ^ ((n : ℝ) - i - j - 5 / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hZ0, ← Real.rpow_add hZ0]
    congr 1
    ring
  have hle : Z ^ ((n : ℝ) - i - j - 5 / 2) ≤ Z ^ (-(1 / 2 : ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_ge hZ0 hZ1
    have h : ((i + j + 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    push_cast at h
    linarith
  calc Z ^ n * (|Hq (i + 1) x Z| * |Hq (j + 1) y Z|)
      ≤ Z ^ n * ((HC i * Z ^ (-((i : ℝ) + 5 / 4))) * (HC j * Z ^ (-((j : ℝ) + 5 / 4)))) :=
        mul_le_mul_of_nonneg_left hprod hZn
    _ = HC i * HC j * (Z ^ n * (Z ^ (-((i : ℝ) + 5 / 4)) * Z ^ (-((j : ℝ) + 5 / 4)))) := by ring
    _ = HC i * HC j * Z ^ ((n : ℝ) - i - j - 5 / 2) := by rw [hexp]
    _ ≤ HC i * HC j * Z ^ (-(1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hle (mul_nonneg (HC_nonneg i) (HC_nonneg j))

theorem abs_powHqHq_large (i j n : ℕ) (x y : ℝ) {Z : ℝ} (hZ : 1 ≤ Z) :
    |Z ^ n * (Hq (i + 1) x Z * Hq (j + 1) y Z)|
      ≤ mnS i 0 (1 / 2) * mnS j 0 (1 / 2) * (Z ^ n * Real.exp (-(π * Z))) := by
  have hA := abs_Hq_large (i + 1) x hZ
  have hB := abs_Hq_large (j + 1) y hZ
  rw [Nat.add_sub_cancel] at hA hB
  have hZn : 0 ≤ Z ^ n := pow_nonneg (by linarith) n
  have he : Real.exp (-(π * Z)) ≤ 1 := Real.exp_le_one_iff.mpr (by have := Real.pi_pos; nlinarith)
  have hep : 0 ≤ Real.exp (-(π * Z)) := (Real.exp_pos _).le
  have hMi := mnS_nonneg i 0 (1 / 2)
  have hMj := mnS_nonneg j 0 (1 / 2)
  rw [abs_mul, abs_mul, abs_of_nonneg hZn]
  have hprod : |Hq (i + 1) x Z| * |Hq (j + 1) y Z|
      ≤ (mnS i 0 (1 / 2) * Real.exp (-(π * Z))) * (mnS j 0 (1 / 2) * Real.exp (-(π * Z))) :=
    mul_le_mul hA hB (abs_nonneg _) (mul_nonneg hMi hep)
  have h2 : (mnS i 0 (1 / 2) * Real.exp (-(π * Z))) * (mnS j 0 (1 / 2) * Real.exp (-(π * Z)))
      ≤ mnS i 0 (1 / 2) * mnS j 0 (1 / 2) * Real.exp (-(π * Z)) := by
    have e : (mnS i 0 (1 / 2) * Real.exp (-(π * Z))) * (mnS j 0 (1 / 2) * Real.exp (-(π * Z)))
        = mnS i 0 (1 / 2) * mnS j 0 (1 / 2) * Real.exp (-(π * Z)) * Real.exp (-(π * Z)) := by ring
    rw [e]
    exact mul_le_of_le_one_right (mul_nonneg (mul_nonneg hMi hMj) hep) he
  calc Z ^ n * (|Hq (i + 1) x Z| * |Hq (j + 1) y Z|)
      ≤ Z ^ n * (mnS i 0 (1 / 2) * mnS j 0 (1 / 2) * Real.exp (-(π * Z))) :=
        mul_le_mul_of_nonneg_left (hprod.trans h2) hZn
    _ = mnS i 0 (1 / 2) * mnS j 0 (1 / 2) * (Z ^ n * Real.exp (-(π * Z))) := by ring

/-- The dominating function: `C Z^{-1/2} e^{-πZ} + C' Z^n e^{-πZ}`. -/
noncomputable def gPq (i j n : ℕ) (Z : ℝ) : ℝ :=
  HC i * HC j * Real.exp π * (Z ^ (-(1 / 2 : ℝ)) * Real.exp (-π * Z ^ (1 : ℝ)))
    + mnS i 0 (1 / 2) * mnS j 0 (1 / 2) * (Z ^ n * Real.exp (-(π * Z)))

theorem integrableOn_gPq (i j n : ℕ) : IntegrableOn (gPq i j n) (Ioi 0) := by
  have h1 : IntegrableOn (fun Z : ℝ => Z ^ (-(1 / 2 : ℝ)) * Real.exp (-π * Z ^ (1 : ℝ))) (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num) one_pos Real.pi_pos
  have h2 := integrableOn_pow_mul_exp_neg_pi n
  have h3 : IntegrableOn (fun Z : ℝ => HC i * HC j * Real.exp π * (Z ^ (-(1 / 2 : ℝ)) * Real.exp (-π * Z ^ (1 : ℝ)))
      + mnS i 0 (1 / 2) * mnS j 0 (1 / 2) * (Z ^ n * Real.exp (-(π * Z)))) (Ioi 0) :=
    (h1.const_mul _).add (h2.const_mul _)
  exact h3

theorem abs_powHqHq_le_g (i j n : ℕ) (hn : i + j + 2 ≤ n) (x y : ℝ) {Z : ℝ} (hZ : 0 < Z) :
    ‖Z ^ n * (Hq (i + 1) x Z * Hq (j + 1) y Z)‖ ≤ gPq i j n Z := by
  rw [Real.norm_eq_abs]
  have hHC := mul_nonneg (HC_nonneg i) (HC_nonneg j)
  have hM := mul_nonneg (mnS_nonneg i 0 (1 / 2)) (mnS_nonneg j 0 (1 / 2))
  have hz : 0 ≤ Z ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hZ.le _
  have t1 : 0 ≤ HC i * HC j * Real.exp π * (Z ^ (-(1 / 2 : ℝ)) * Real.exp (-π * Z ^ (1 : ℝ))) :=
    mul_nonneg (mul_nonneg hHC (Real.exp_pos _).le) (mul_nonneg hz (Real.exp_pos _).le)
  have t2 : 0 ≤ mnS i 0 (1 / 2) * mnS j 0 (1 / 2) * (Z ^ n * Real.exp (-(π * Z))) :=
    mul_nonneg hM (mul_nonneg (pow_nonneg hZ.le n) (Real.exp_pos _).le)
  unfold gPq
  rcases le_total Z 1 with h1 | h1
  · have hs := abs_powHqHq_small i j n hn x y hZ h1
    have hexp : 1 ≤ Real.exp π * Real.exp (-π * Z ^ (1 : ℝ)) := by
      rw [Real.rpow_one, ← Real.exp_add]
      exact Real.one_le_exp (by have := Real.pi_pos; nlinarith)
    have h3 : HC i * HC j * Z ^ (-(1 / 2 : ℝ))
        ≤ HC i * HC j * Real.exp π * (Z ^ (-(1 / 2 : ℝ)) * Real.exp (-π * Z ^ (1 : ℝ))) := by
      have e : HC i * HC j * Real.exp π * (Z ^ (-(1 / 2 : ℝ)) * Real.exp (-π * Z ^ (1 : ℝ)))
          = HC i * HC j * Z ^ (-(1 / 2 : ℝ)) * (Real.exp π * Real.exp (-π * Z ^ (1 : ℝ))) := by ring
      rw [e]
      exact le_mul_of_one_le_right (mul_nonneg hHC hz) hexp
    linarith
  · have hl := abs_powHqHq_large i j n x y h1
    linarith

theorem aestronglyMeasurable_powHqHq (i j n : ℕ) (x y : ℝ) :
    AEStronglyMeasurable (fun Z => Z ^ n * (Hq (i + 1) x Z * Hq (j + 1) y Z)) (volume.restrict (Ioi 0)) := by
  have hc : ContinuousOn (fun Z => Z ^ n * (Hq (i + 1) x Z * Hq (j + 1) y Z)) (Ioi 0) :=
    (continuous_pow n).continuousOn.mul ((continuousOn_Hq (i + 1) x).mul (continuousOn_Hq (j + 1) y))
  exact hc.aestronglyMeasurable measurableSet_Ioi

/-- **The `Pq` integrand is integrable for all real `x, y`** (`i + j + 2 ≤ n`). -/
theorem integrableOn_Pq_all (i j n : ℕ) (hn : i + j + 2 ≤ n) (x y : ℝ) :
    IntegrableOn (fun Z => Z ^ n * (Hq (i + 1) x Z * Hq (j + 1) y Z)) (Ioi 0) := by
  refine Integrable.mono' (integrableOn_gPq i j n) (aestronglyMeasurable_powHqHq i j n x y) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall (fun Z hZ => ?_))
  exact abs_powHqHq_le_g i j n hn x y hZ

/-- **`(x, y) ↦ Pq (i+1) (j+1) x y n` is continuous on `ℝ × ℝ`** (`i + j + 2 ≤ n`). -/
theorem continuous_Pq (i j n : ℕ) (hn : i + j + 2 ≤ n) :
    Continuous (fun p : ℝ × ℝ => Pq (i + 1) (j + 1) p.1 p.2 n) := by
  unfold Pq
  refine continuous_of_dominated (F := fun (p : ℝ × ℝ) (Z : ℝ) => Z ^ n * (Hq (i + 1) p.1 Z * Hq (j + 1) p.2 Z))
    (bound := gPq i j n) (fun p => aestronglyMeasurable_powHqHq i j n p.1 p.2) (fun p => ?_) (integrableOn_gPq i j n) ?_
  · exact (ae_restrict_iff' measurableSet_Ioi).mpr
      (Eventually.of_forall (fun Z hZ => abs_powHqHq_le_g i j n hn p.1 p.2 hZ))
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall (fun Z hZ => ?_))
    have hA : Continuous (fun x => Hq (i + 1) x Z) :=
      continuous_iff_continuousAt.mpr (fun x => (hasDerivAt_Hq_x i hZ x).continuousAt)
    have hB : Continuous (fun y => Hq (j + 1) y Z) :=
      continuous_iff_continuousAt.mpr (fun y => (hasDerivAt_Hq_x j hZ y).continuousAt)
    exact continuous_const.mul ((hA.comp continuous_fst).mul (hB.comp continuous_snd))

end Tower.C6
