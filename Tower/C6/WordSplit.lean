import Mathlib
import Tower.C6.ProductPart

/-!
# The Gram rung, step 14 (part 1): the words of `fL2` split, and Theorem B′ in structural form

Written by `tools/gen_wordsplit.py`.  For each of the 37 words `e RI2(L_k(a t), L_l(b t))` of `fL2`, Lemma R′ (`lemmaR_lO_lE`,
`lemmaR_lE_lO`) and the split of its `Z`-integral (`perword_b0`, `perword_b1`, `perword_bge2`, `perword0_bge2`) give
`RI2 = (ε_k c_L)/(2π) Π̃(K, bt; L, at) + sw_i t` (`word_i`), where `sw_i` is the single-letter part (correction terms, `κ ∫ Z^n H_L`,
`M*` of single letters).  Summed: **`fL2_split`**: `fL2 t = Wprod t/(2π) + Single t`; with `product_part`:
**`fL_deriv_split`**: `f_L'(t) = Ψ̃_H'(t) + rhoT(t)`, `rhoT = Single + (165888/π) I₃ - (110592/π) I₅`, and
**`thmB_struct`**: `d/dt (f_L - Ψ̃_H) = rhoT` on `(0, 1/3)` — Theorem B′ with the remainder as an explicit combination of single-letter
integrals.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

theorem cL_two : cL 2 = -1 := by
  have h := cL_succ_succ 0
  norm_num [sK_one, cL_one] at h
  exact h

theorem cL_three : cL 3 = -1 := by
  have h := cL_succ_succ 1
  norm_num [sK_two, cL_two] at h
  exact h

theorem cL_four : cL 4 = 1 := by
  have h := cL_succ_succ 2
  norm_num [sK_three, cL_three] at h
  exact h

theorem cL_five : cL 5 = 1 := by
  have h := cL_succ_succ 3
  norm_num [sK_four, cL_four] at h
  exact h

theorem cL_six : cL 6 = -1 := by
  have h := cL_succ_succ 4
  norm_num [sK_five, cL_five] at h
  exact h

/-- Word 1: `-13824/5 · RI2 (lE 2 (3 * t)) (lO 3 (3 * t))`. -/
noncomputable def sw1 (t : ℝ) : ℝ :=
  (-1) ^ 1 / π * (-(1 / (2 * π)) * (∫ Z in Ioi (0 : ℝ), Z ^ 1 * Hq 1 (3 * t) Z) - (-1 : ℝ) * (kap 1 (3 * t) * ∫ Z in Ioi (0 : ℝ), Z ^ 2 * Hq 2 (3 * t) Z))
  + (-1) ^ 1 * (bernoulliFun 2 (3 * t) / ((2 : ℕ) : ℝ)) * (Mstar (lO 3 (3 * t)) (2 - ((2 : ℕ) : ℤ)) / (1 - ((2 : ℕ) : ℝ)))

theorem word_1 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    RI2 (lE 2 (3 * t)) (lO 3 (3 * t)) = (1 : ℝ) / (2 * π) * PiT 1 2 (3 * t) (3 * t) 2 + sw1 t := by
  have hα0 : (0 : ℝ) < 3 * t := by linarith
  have hα1 : 3 * t < (1 : ℝ) := by linarith
  have hβ0 : (0 : ℝ) < 3 * t := by linarith
  have hβ1 : 3 * t < (1 : ℝ) := by linarith
  have h : RI2 (lE 2 (3 * t)) (lO 3 (3 * t))
      = (-1) ^ 1 / π * (-(1 / (2 * π)) * (∫ Z in Ioi (0 : ℝ), Z ^ 1 * Hq 1 (3 * t) Z) + cL 2 * (1 / 2 * PiT 1 2 (3 * t) (3 * t) 2 - kap 1 (3 * t) * ∫ Z in Ioi (0 : ℝ), Z ^ 2 * Hq 2 (3 * t) Z))
        - 0 * Mstar (lE 2 (3 * t)) 2
        + (-1) ^ 1 * (bernoulliFun 2 (3 * t) / ((2 : ℕ) : ℝ)) * (Mstar (lO 3 (3 * t)) (2 - ((2 : ℕ) : ℤ)) / (1 - ((2 : ℕ) : ℝ))) := by
    have h0 := lemmaR_lE_lO 0 1 (by decide) (by decide) hα0 hα1 hβ0 hβ1
    rw [perword_b1 0 1 rfl hα0 hα1 hβ0 hβ1] at h0
    exact h0
  rw [h]
  unfold sw1
  simp only [cL_two]
  ring

/-- Word 2: `-13824/5 · RI2 (lO 3 (3 * t)) (lE 2 (3 * t))`. -/
noncomputable def sw2 (t : ℝ) : ℝ :=
  (-1) ^ 1 / π * (((3 * t) - 1 / 2) * (∫ Z in Ioi (0 : ℝ), Z ^ 1 * Hq 2 (3 * t) Z) - (1 : ℝ) * (kap 2 (3 * t) * ∫ Z in Ioi (0 : ℝ), Z ^ 2 * Hq 1 (3 * t) Z))
  - (bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ) * Mstar (lO 3 (3 * t)) 2
  + (-1) ^ 1 * (bernoulliFun 3 (3 * t) / ((3 : ℕ) : ℝ)) * (Mstar (lE 2 (3 * t)) (2 - ((3 : ℕ) : ℤ)) / (1 - ((3 : ℕ) : ℝ)))

theorem word_2 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    RI2 (lO 3 (3 * t)) (lE 2 (3 * t)) = (-1 : ℝ) / (2 * π) * PiT 2 1 (3 * t) (3 * t) 2 + sw2 t := by
  have hα0 : (0 : ℝ) < 3 * t := by linarith
  have hα1 : 3 * t < (1 : ℝ) := by linarith
  have hβ0 : (0 : ℝ) < 3 * t := by linarith
  have hβ1 : 3 * t < (1 : ℝ) := by linarith
  have h : RI2 (lO 3 (3 * t)) (lE 2 (3 * t))
      = (-1) ^ 1 / π * (((3 * t) - 1 / 2) * (∫ Z in Ioi (0 : ℝ), Z ^ 1 * Hq 2 (3 * t) Z) + cL 1 * (1 / 2 * PiT 2 1 (3 * t) (3 * t) 2 - kap 2 (3 * t) * ∫ Z in Ioi (0 : ℝ), Z ^ 2 * Hq 1 (3 * t) Z))
        - (bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ) * Mstar (lO 3 (3 * t)) 2
        + (-1) ^ 1 * (bernoulliFun 3 (3 * t) / ((3 : ℕ) : ℝ)) * (Mstar (lE 2 (3 * t)) (2 - ((3 : ℕ) : ℤ)) / (1 - ((3 : ℕ) : ℝ))) := by
    have hg := isPP_lE (k := 2) (by norm_num) (by decide) hβ0 hβ1
    have h0 := lemmaR_lO_lE 1 0 (by decide) (by decide) hα0 hα1 hg
    rw [perword_b0 1 0 rfl (by norm_num) hα0 hα1 hβ0 hβ1] at h0
    exact h0
  rw [h]
  unfold sw2
  simp only [cL_one]
  ring

/-- Word 3: `-55296 · RI2 (lE 2 t) (lO 5 t)`. -/
noncomputable def sw3 (t : ℝ) : ℝ :=
  (-1) ^ 1 / π * (-((1 : ℝ) * (kap 1 t * ∫ Z in Ioi (0 : ℝ), Z ^ 4 * Hq 4 t Z)))
  + (-1) ^ 1 * (bernoulliFun 2 t / ((2 : ℕ) : ℝ)) * (Mstar (lO 5 t) (2 - ((2 : ℕ) : ℤ)) / (1 - ((2 : ℕ) : ℝ)))

theorem word_3 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    RI2 (lE 2 t) (lO 5 t) = (-1 : ℝ) / (2 * π) * PiT 1 4 t t 4 + sw3 t := by
  have hα0 : (0 : ℝ) < t := by linarith
  have hα1 : t < (1 : ℝ) := by linarith
  have hβ0 : (0 : ℝ) < t := by linarith
  have hβ1 : t < (1 : ℝ) := by linarith
  have h : RI2 (lE 2 t) (lO 5 t)
      = (-1) ^ 1 / π * (cL 4 * (1 / 2 * PiT 1 4 t t 4 - kap 1 t * ∫ Z in Ioi (0 : ℝ), Z ^ 4 * Hq 4 t Z))
        - 0 * Mstar (lE 2 t) 2
        + (-1) ^ 1 * (bernoulliFun 2 t / ((2 : ℕ) : ℝ)) * (Mstar (lO 5 t) (2 - ((2 : ℕ) : ℤ)) / (1 - ((2 : ℕ) : ℝ))) := by
    have h0 := lemmaR_lE_lO 0 3 (by decide) (by decide) hα0 hα1 hβ0 hβ1
    rw [perword_bge2 0 3 (by norm_num) hα0 hα1 hβ0 hβ1] at h0
    exact h0
  rw [h]
  unfold sw3
  simp only [cL_four]
  ring

/-- Word 4: `55296 · RI2 (lE 2 t) (lO 5 (2 * t))`. -/
noncomputable def sw4 (t : ℝ) : ℝ :=
  (-1) ^ 1 / π * (-((1 : ℝ) * (kap 1 (2 * t) * ∫ Z in Ioi (0 : ℝ), Z ^ 4 * Hq 4 t Z)))
  + (-1) ^ 1 * (bernoulliFun 2 t / ((2 : ℕ) : ℝ)) * (Mstar (lO 5 (2 * t)) (2 - ((2 : ℕ) : ℤ)) / (1 - ((2 : ℕ) : ℝ)))

theorem word_4 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    RI2 (lE 2 t) (lO 5 (2 * t)) = (-1 : ℝ) / (2 * π) * PiT 1 4 (2 * t) t 4 + sw4 t := by
  have hα0 : (0 : ℝ) < t := by linarith
  have hα1 : t < (1 : ℝ) := by linarith
  have hβ0 : (0 : ℝ) < 2 * t := by linarith
  have hβ1 : 2 * t < (1 : ℝ) := by linarith
  have h : RI2 (lE 2 t) (lO 5 (2 * t))
      = (-1) ^ 1 / π * (cL 4 * (1 / 2 * PiT 1 4 (2 * t) t 4 - kap 1 (2 * t) * ∫ Z in Ioi (0 : ℝ), Z ^ 4 * Hq 4 t Z))
        - 0 * Mstar (lE 2 t) 2
        + (-1) ^ 1 * (bernoulliFun 2 t / ((2 : ℕ) : ℝ)) * (Mstar (lO 5 (2 * t)) (2 - ((2 : ℕ) : ℤ)) / (1 - ((2 : ℕ) : ℝ))) := by
    have h0 := lemmaR_lE_lO 0 3 (by decide) (by decide) hα0 hα1 hβ0 hβ1
    rw [perword_bge2 0 3 (by norm_num) hα0 hα1 hβ0 hβ1] at h0
    exact h0
  rw [h]
  unfold sw4
  simp only [cL_four]
  ring

/-- Word 5: `-18432 · RI2 (lE 2 t) (lO 5 (3 * t))`. -/
noncomputable def sw5 (t : ℝ) : ℝ :=
  (-1) ^ 1 / π * (-((1 : ℝ) * (kap 1 (3 * t) * ∫ Z in Ioi (0 : ℝ), Z ^ 4 * Hq 4 t Z)))
  + (-1) ^ 1 * (bernoulliFun 2 t / ((2 : ℕ) : ℝ)) * (Mstar (lO 5 (3 * t)) (2 - ((2 : ℕ) : ℤ)) / (1 - ((2 : ℕ) : ℝ)))

theorem word_5 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    RI2 (lE 2 t) (lO 5 (3 * t)) = (-1 : ℝ) / (2 * π) * PiT 1 4 (3 * t) t 4 + sw5 t := by
  have hα0 : (0 : ℝ) < t := by linarith
  have hα1 : t < (1 : ℝ) := by linarith
  have hβ0 : (0 : ℝ) < 3 * t := by linarith
  have hβ1 : 3 * t < (1 : ℝ) := by linarith
  have h : RI2 (lE 2 t) (lO 5 (3 * t))
      = (-1) ^ 1 / π * (cL 4 * (1 / 2 * PiT 1 4 (3 * t) t 4 - kap 1 (3 * t) * ∫ Z in Ioi (0 : ℝ), Z ^ 4 * Hq 4 t Z))
        - 0 * Mstar (lE 2 t) 2
        + (-1) ^ 1 * (bernoulliFun 2 t / ((2 : ℕ) : ℝ)) * (Mstar (lO 5 (3 * t)) (2 - ((2 : ℕ) : ℤ)) / (1 - ((2 : ℕ) : ℝ))) := by
    have h0 := lemmaR_lE_lO 0 3 (by decide) (by decide) hα0 hα1 hβ0 hβ1
    rw [perword_bge2 0 3 (by norm_num) hα0 hα1 hβ0 hβ1] at h0
    exact h0
  rw [h]
  unfold sw5
  simp only [cL_four]
  ring

/-- Word 6: `27648 · RI2 (lE 2 (3 * t)) (lO 5 t)`. -/
noncomputable def sw6 (t : ℝ) : ℝ :=
  (-1) ^ 1 / π * (-((1 : ℝ) * (kap 1 t * ∫ Z in Ioi (0 : ℝ), Z ^ 4 * Hq 4 (3 * t) Z)))
  + (-1) ^ 1 * (bernoulliFun 2 (3 * t) / ((2 : ℕ) : ℝ)) * (Mstar (lO 5 t) (2 - ((2 : ℕ) : ℤ)) / (1 - ((2 : ℕ) : ℝ)))

theorem word_6 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    RI2 (lE 2 (3 * t)) (lO 5 t) = (-1 : ℝ) / (2 * π) * PiT 1 4 t (3 * t) 4 + sw6 t := by
  have hα0 : (0 : ℝ) < 3 * t := by linarith
  have hα1 : 3 * t < (1 : ℝ) := by linarith
  have hβ0 : (0 : ℝ) < t := by linarith
  have hβ1 : t < (1 : ℝ) := by linarith
  have h : RI2 (lE 2 (3 * t)) (lO 5 t)
      = (-1) ^ 1 / π * (cL 4 * (1 / 2 * PiT 1 4 t (3 * t) 4 - kap 1 t * ∫ Z in Ioi (0 : ℝ), Z ^ 4 * Hq 4 (3 * t) Z))
        - 0 * Mstar (lE 2 (3 * t)) 2
        + (-1) ^ 1 * (bernoulliFun 2 (3 * t) / ((2 : ℕ) : ℝ)) * (Mstar (lO 5 t) (2 - ((2 : ℕ) : ℤ)) / (1 - ((2 : ℕ) : ℝ))) := by
    have h0 := lemmaR_lE_lO 0 3 (by decide) (by decide) hα0 hα1 hβ0 hβ1
    rw [perword_bge2 0 3 (by norm_num) hα0 hα1 hβ0 hβ1] at h0
    exact h0
  rw [h]
  unfold sw6
  simp only [cL_four]
  ring

/-- Word 7: `27648 · RI2 (lE 2 (3 * t)) (lO 5 (2 * t))`. -/
noncomputable def sw7 (t : ℝ) : ℝ :=
  (-1) ^ 1 / π * (-((1 : ℝ) * (kap 1 (2 * t) * ∫ Z in Ioi (0 : ℝ), Z ^ 4 * Hq 4 (3 * t) Z)))
  + (-1) ^ 1 * (bernoulliFun 2 (3 * t) / ((2 : ℕ) : ℝ)) * (Mstar (lO 5 (2 * t)) (2 - ((2 : ℕ) : ℤ)) / (1 - ((2 : ℕ) : ℝ)))

theorem word_7 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    RI2 (lE 2 (3 * t)) (lO 5 (2 * t)) = (-1 : ℝ) / (2 * π) * PiT 1 4 (2 * t) (3 * t) 4 + sw7 t := by
  have hα0 : (0 : ℝ) < 3 * t := by linarith
  have hα1 : 3 * t < (1 : ℝ) := by linarith
  have hβ0 : (0 : ℝ) < 2 * t := by linarith
  have hβ1 : 2 * t < (1 : ℝ) := by linarith
  have h : RI2 (lE 2 (3 * t)) (lO 5 (2 * t))
      = (-1) ^ 1 / π * (cL 4 * (1 / 2 * PiT 1 4 (2 * t) (3 * t) 4 - kap 1 (2 * t) * ∫ Z in Ioi (0 : ℝ), Z ^ 4 * Hq 4 (3 * t) Z))
        - 0 * Mstar (lE 2 (3 * t)) 2
        + (-1) ^ 1 * (bernoulliFun 2 (3 * t) / ((2 : ℕ) : ℝ)) * (Mstar (lO 5 (2 * t)) (2 - ((2 : ℕ) : ℤ)) / (1 - ((2 : ℕ) : ℝ))) := by
    have h0 := lemmaR_lE_lO 0 3 (by decide) (by decide) hα0 hα1 hβ0 hβ1
    rw [perword_bge2 0 3 (by norm_num) hα0 hα1 hβ0 hβ1] at h0
    exact h0
  rw [h]
  unfold sw7
  simp only [cL_four]
  ring

/-- Word 8: `147456 · RI2 (lO 3 t) (lE 4 0)`. -/
noncomputable def sw8 (t : ℝ) : ℝ :=
  (-1) ^ 1 / π * (-((-1 : ℝ) * (kap0 2 * ∫ Z in Ioi (0 : ℝ), Z ^ 4 * Hq 3 t Z)))
  - (bernoulli 4 : ℝ) / ((4 : ℕ) : ℝ) * Mstar (lO 3 t) 2
  + (-1) ^ 1 * (bernoulliFun 3 t / ((3 : ℕ) : ℝ)) * (Mstar (lE 4 0) (2 - ((3 : ℕ) : ℤ)) / (1 - ((3 : ℕ) : ℝ)))

theorem word_8 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    RI2 (lO 3 t) (lE 4 0) = (1 : ℝ) / (2 * π) * PiT0 2 3 t 4 + sw8 t := by
  have hα0 : (0 : ℝ) < t := by linarith
  have hα1 : t < (1 : ℝ) := by linarith
  have h : RI2 (lO 3 t) (lE 4 0)
      = (-1) ^ 1 / π * (cL 3 * (1 / 2 * PiT0 2 3 t 4 - kap0 2 * ∫ Z in Ioi (0 : ℝ), Z ^ 4 * Hq 3 t Z))
        - (bernoulli 4 : ℝ) / ((4 : ℕ) : ℝ) * Mstar (lO 3 t) 2
        + (-1) ^ 1 * (bernoulliFun 3 t / ((3 : ℕ) : ℝ)) * (Mstar (lE 4 0) (2 - ((3 : ℕ) : ℤ)) / (1 - ((3 : ℕ) : ℝ))) := by
    have hg : IsPP (lE 4 0) (Polynomial.C (-1 / 120) * Polynomial.X ^ 4)
        (Polynomial.C ((bernoulli 4 : ℝ) / ((4 : ℕ) : ℝ))) := by
      rw [bernoulli_four_div]
      exact isPP_lE_four_zero
    have h0 := lemmaR_lO_lE 1 2 (by decide) (by decide) hα0 hα1 hg
    rw [perword0_bge2 1 2 (by norm_num) hα0 hα1] at h0
    exact h0
  rw [h]
  unfold sw8
  simp only [cL_three]
  ring

/-- Word 9: `-129024 · RI2 (lO 3 t) (lE 4 t)`. -/
noncomputable def sw9 (t : ℝ) : ℝ :=
  (-1) ^ 1 / π * (-((-1 : ℝ) * (kap 2 t * ∫ Z in Ioi (0 : ℝ), Z ^ 4 * Hq 3 t Z)))
  - (bernoulli 4 : ℝ) / ((4 : ℕ) : ℝ) * Mstar (lO 3 t) 2
  + (-1) ^ 1 * (bernoulliFun 3 t / ((3 : ℕ) : ℝ)) * (Mstar (lE 4 t) (2 - ((3 : ℕ) : ℤ)) / (1 - ((3 : ℕ) : ℝ)))

theorem word_9 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    RI2 (lO 3 t) (lE 4 t) = (1 : ℝ) / (2 * π) * PiT 2 3 t t 4 + sw9 t := by
  have hα0 : (0 : ℝ) < t := by linarith
  have hα1 : t < (1 : ℝ) := by linarith
  have hβ0 : (0 : ℝ) < t := by linarith
  have hβ1 : t < (1 : ℝ) := by linarith
  have h : RI2 (lO 3 t) (lE 4 t)
      = (-1) ^ 1 / π * (cL 3 * (1 / 2 * PiT 2 3 t t 4 - kap 2 t * ∫ Z in Ioi (0 : ℝ), Z ^ 4 * Hq 3 t Z))
        - (bernoulli 4 : ℝ) / ((4 : ℕ) : ℝ) * Mstar (lO 3 t) 2
        + (-1) ^ 1 * (bernoulliFun 3 t / ((3 : ℕ) : ℝ)) * (Mstar (lE 4 t) (2 - ((3 : ℕ) : ℤ)) / (1 - ((3 : ℕ) : ℝ))) := by
    have hg := isPP_lE (k := 4) (by norm_num) (by decide) hβ0 hβ1
    have h0 := lemmaR_lO_lE 1 2 (by decide) (by decide) hα0 hα1 hg
    rw [perword_bge2 1 2 (by norm_num) hα0 hα1 hβ0 hβ1] at h0
    exact h0
  rw [h]
  unfold sw9
  simp only [cL_three]
  ring

/-- Word 10: `-36864 · RI2 (lO 3 t) (lE 4 (2 * t))`. -/
noncomputable def sw10 (t : ℝ) : ℝ :=
  (-1) ^ 1 / π * (-((-1 : ℝ) * (kap 2 (2 * t) * ∫ Z in Ioi (0 : ℝ), Z ^ 4 * Hq 3 t Z)))
  - (bernoulli 4 : ℝ) / ((4 : ℕ) : ℝ) * Mstar (lO 3 t) 2
  + (-1) ^ 1 * (bernoulliFun 3 t / ((3 : ℕ) : ℝ)) * (Mstar (lE 4 (2 * t)) (2 - ((3 : ℕ) : ℤ)) / (1 - ((3 : ℕ) : ℝ)))

theorem word_10 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    RI2 (lO 3 t) (lE 4 (2 * t)) = (1 : ℝ) / (2 * π) * PiT 2 3 (2 * t) t 4 + sw10 t := by
  have hα0 : (0 : ℝ) < t := by linarith
  have hα1 : t < (1 : ℝ) := by linarith
  have hβ0 : (0 : ℝ) < 2 * t := by linarith
  have hβ1 : 2 * t < (1 : ℝ) := by linarith
  have h : RI2 (lO 3 t) (lE 4 (2 * t))
      = (-1) ^ 1 / π * (cL 3 * (1 / 2 * PiT 2 3 (2 * t) t 4 - kap 2 (2 * t) * ∫ Z in Ioi (0 : ℝ), Z ^ 4 * Hq 3 t Z))
        - (bernoulli 4 : ℝ) / ((4 : ℕ) : ℝ) * Mstar (lO 3 t) 2
        + (-1) ^ 1 * (bernoulliFun 3 t / ((3 : ℕ) : ℝ)) * (Mstar (lE 4 (2 * t)) (2 - ((3 : ℕ) : ℤ)) / (1 - ((3 : ℕ) : ℝ))) := by
    have hg := isPP_lE (k := 4) (by norm_num) (by decide) hβ0 hβ1
    have h0 := lemmaR_lO_lE 1 2 (by decide) (by decide) hα0 hα1 hg
    rw [perword_bge2 1 2 (by norm_num) hα0 hα1 hβ0 hβ1] at h0
    exact h0
  rw [h]
  unfold sw10
  simp only [cL_three]
  ring

/-- Word 11: `18432 · RI2 (lO 3 t) (lE 4 (3 * t))`. -/
noncomputable def sw11 (t : ℝ) : ℝ :=
  (-1) ^ 1 / π * (-((-1 : ℝ) * (kap 2 (3 * t) * ∫ Z in Ioi (0 : ℝ), Z ^ 4 * Hq 3 t Z)))
  - (bernoulli 4 : ℝ) / ((4 : ℕ) : ℝ) * Mstar (lO 3 t) 2
  + (-1) ^ 1 * (bernoulliFun 3 t / ((3 : ℕ) : ℝ)) * (Mstar (lE 4 (3 * t)) (2 - ((3 : ℕ) : ℤ)) / (1 - ((3 : ℕ) : ℝ)))

theorem word_11 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    RI2 (lO 3 t) (lE 4 (3 * t)) = (1 : ℝ) / (2 * π) * PiT 2 3 (3 * t) t 4 + sw11 t := by
  have hα0 : (0 : ℝ) < t := by linarith
  have hα1 : t < (1 : ℝ) := by linarith
  have hβ0 : (0 : ℝ) < 3 * t := by linarith
  have hβ1 : 3 * t < (1 : ℝ) := by linarith
  have h : RI2 (lO 3 t) (lE 4 (3 * t))
      = (-1) ^ 1 / π * (cL 3 * (1 / 2 * PiT 2 3 (3 * t) t 4 - kap 2 (3 * t) * ∫ Z in Ioi (0 : ℝ), Z ^ 4 * Hq 3 t Z))
        - (bernoulli 4 : ℝ) / ((4 : ℕ) : ℝ) * Mstar (lO 3 t) 2
        + (-1) ^ 1 * (bernoulliFun 3 t / ((3 : ℕ) : ℝ)) * (Mstar (lE 4 (3 * t)) (2 - ((3 : ℕ) : ℤ)) / (1 - ((3 : ℕ) : ℝ))) := by
    have hg := isPP_lE (k := 4) (by norm_num) (by decide) hβ0 hβ1
    have h0 := lemmaR_lO_lE 1 2 (by decide) (by decide) hα0 hα1 hg
    rw [perword_bge2 1 2 (by norm_num) hα0 hα1 hβ0 hβ1] at h0
    exact h0
  rw [h]
  unfold sw11
  simp only [cL_three]
  ring

/-- Word 12: `-18432 · RI2 (lO 3 (2 * t)) (lE 4 0)`. -/
noncomputable def sw12 (t : ℝ) : ℝ :=
  (-1) ^ 1 / π * (-((-1 : ℝ) * (kap0 2 * ∫ Z in Ioi (0 : ℝ), Z ^ 4 * Hq 3 (2 * t) Z)))
  - (bernoulli 4 : ℝ) / ((4 : ℕ) : ℝ) * Mstar (lO 3 (2 * t)) 2
  + (-1) ^ 1 * (bernoulliFun 3 (2 * t) / ((3 : ℕ) : ℝ)) * (Mstar (lE 4 0) (2 - ((3 : ℕ) : ℤ)) / (1 - ((3 : ℕ) : ℝ)))

theorem word_12 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    RI2 (lO 3 (2 * t)) (lE 4 0) = (1 : ℝ) / (2 * π) * PiT0 2 3 (2 * t) 4 + sw12 t := by
  have hα0 : (0 : ℝ) < 2 * t := by linarith
  have hα1 : 2 * t < (1 : ℝ) := by linarith
  have h : RI2 (lO 3 (2 * t)) (lE 4 0)
      = (-1) ^ 1 / π * (cL 3 * (1 / 2 * PiT0 2 3 (2 * t) 4 - kap0 2 * ∫ Z in Ioi (0 : ℝ), Z ^ 4 * Hq 3 (2 * t) Z))
        - (bernoulli 4 : ℝ) / ((4 : ℕ) : ℝ) * Mstar (lO 3 (2 * t)) 2
        + (-1) ^ 1 * (bernoulliFun 3 (2 * t) / ((3 : ℕ) : ℝ)) * (Mstar (lE 4 0) (2 - ((3 : ℕ) : ℤ)) / (1 - ((3 : ℕ) : ℝ))) := by
    have hg : IsPP (lE 4 0) (Polynomial.C (-1 / 120) * Polynomial.X ^ 4)
        (Polynomial.C ((bernoulli 4 : ℝ) / ((4 : ℕ) : ℝ))) := by
      rw [bernoulli_four_div]
      exact isPP_lE_four_zero
    have h0 := lemmaR_lO_lE 1 2 (by decide) (by decide) hα0 hα1 hg
    rw [perword0_bge2 1 2 (by norm_num) hα0 hα1] at h0
    exact h0
  rw [h]
  unfold sw12
  simp only [cL_three]
  ring

/-- Word 13: `-18432 · RI2 (lO 3 (2 * t)) (lE 4 t)`. -/
noncomputable def sw13 (t : ℝ) : ℝ :=
  (-1) ^ 1 / π * (-((-1 : ℝ) * (kap 2 t * ∫ Z in Ioi (0 : ℝ), Z ^ 4 * Hq 3 (2 * t) Z)))
  - (bernoulli 4 : ℝ) / ((4 : ℕ) : ℝ) * Mstar (lO 3 (2 * t)) 2
  + (-1) ^ 1 * (bernoulliFun 3 (2 * t) / ((3 : ℕ) : ℝ)) * (Mstar (lE 4 t) (2 - ((3 : ℕ) : ℤ)) / (1 - ((3 : ℕ) : ℝ)))

theorem word_13 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    RI2 (lO 3 (2 * t)) (lE 4 t) = (1 : ℝ) / (2 * π) * PiT 2 3 t (2 * t) 4 + sw13 t := by
  have hα0 : (0 : ℝ) < 2 * t := by linarith
  have hα1 : 2 * t < (1 : ℝ) := by linarith
  have hβ0 : (0 : ℝ) < t := by linarith
  have hβ1 : t < (1 : ℝ) := by linarith
  have h : RI2 (lO 3 (2 * t)) (lE 4 t)
      = (-1) ^ 1 / π * (cL 3 * (1 / 2 * PiT 2 3 t (2 * t) 4 - kap 2 t * ∫ Z in Ioi (0 : ℝ), Z ^ 4 * Hq 3 (2 * t) Z))
        - (bernoulli 4 : ℝ) / ((4 : ℕ) : ℝ) * Mstar (lO 3 (2 * t)) 2
        + (-1) ^ 1 * (bernoulliFun 3 (2 * t) / ((3 : ℕ) : ℝ)) * (Mstar (lE 4 t) (2 - ((3 : ℕ) : ℤ)) / (1 - ((3 : ℕ) : ℝ))) := by
    have hg := isPP_lE (k := 4) (by norm_num) (by decide) hβ0 hβ1
    have h0 := lemmaR_lO_lE 1 2 (by decide) (by decide) hα0 hα1 hg
    rw [perword_bge2 1 2 (by norm_num) hα0 hα1 hβ0 hβ1] at h0
    exact h0
  rw [h]
  unfold sw13
  simp only [cL_three]
  ring

/-- Word 14: `18432 · RI2 (lO 3 (2 * t)) (lE 4 (2 * t))`. -/
noncomputable def sw14 (t : ℝ) : ℝ :=
  (-1) ^ 1 / π * (-((-1 : ℝ) * (kap 2 (2 * t) * ∫ Z in Ioi (0 : ℝ), Z ^ 4 * Hq 3 (2 * t) Z)))
  - (bernoulli 4 : ℝ) / ((4 : ℕ) : ℝ) * Mstar (lO 3 (2 * t)) 2
  + (-1) ^ 1 * (bernoulliFun 3 (2 * t) / ((3 : ℕ) : ℝ)) * (Mstar (lE 4 (2 * t)) (2 - ((3 : ℕ) : ℤ)) / (1 - ((3 : ℕ) : ℝ)))

theorem word_14 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    RI2 (lO 3 (2 * t)) (lE 4 (2 * t)) = (1 : ℝ) / (2 * π) * PiT 2 3 (2 * t) (2 * t) 4 + sw14 t := by
  have hα0 : (0 : ℝ) < 2 * t := by linarith
  have hα1 : 2 * t < (1 : ℝ) := by linarith
  have hβ0 : (0 : ℝ) < 2 * t := by linarith
  have hβ1 : 2 * t < (1 : ℝ) := by linarith
  have h : RI2 (lO 3 (2 * t)) (lE 4 (2 * t))
      = (-1) ^ 1 / π * (cL 3 * (1 / 2 * PiT 2 3 (2 * t) (2 * t) 4 - kap 2 (2 * t) * ∫ Z in Ioi (0 : ℝ), Z ^ 4 * Hq 3 (2 * t) Z))
        - (bernoulli 4 : ℝ) / ((4 : ℕ) : ℝ) * Mstar (lO 3 (2 * t)) 2
        + (-1) ^ 1 * (bernoulliFun 3 (2 * t) / ((3 : ℕ) : ℝ)) * (Mstar (lE 4 (2 * t)) (2 - ((3 : ℕ) : ℤ)) / (1 - ((3 : ℕ) : ℝ))) := by
    have hg := isPP_lE (k := 4) (by norm_num) (by decide) hβ0 hβ1
    have h0 := lemmaR_lO_lE 1 2 (by decide) (by decide) hα0 hα1 hg
    rw [perword_bge2 1 2 (by norm_num) hα0 hα1 hβ0 hβ1] at h0
    exact h0
  rw [h]
  unfold sw14
  simp only [cL_three]
  ring

/-- Word 15: `18432 · RI2 (lO 3 (2 * t)) (lE 4 (3 * t))`. -/
noncomputable def sw15 (t : ℝ) : ℝ :=
  (-1) ^ 1 / π * (-((-1 : ℝ) * (kap 2 (3 * t) * ∫ Z in Ioi (0 : ℝ), Z ^ 4 * Hq 3 (2 * t) Z)))
  - (bernoulli 4 : ℝ) / ((4 : ℕ) : ℝ) * Mstar (lO 3 (2 * t)) 2
  + (-1) ^ 1 * (bernoulliFun 3 (2 * t) / ((3 : ℕ) : ℝ)) * (Mstar (lE 4 (3 * t)) (2 - ((3 : ℕ) : ℤ)) / (1 - ((3 : ℕ) : ℝ)))

theorem word_15 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    RI2 (lO 3 (2 * t)) (lE 4 (3 * t)) = (1 : ℝ) / (2 * π) * PiT 2 3 (3 * t) (2 * t) 4 + sw15 t := by
  have hα0 : (0 : ℝ) < 2 * t := by linarith
  have hα1 : 2 * t < (1 : ℝ) := by linarith
  have hβ0 : (0 : ℝ) < 3 * t := by linarith
  have hβ1 : 3 * t < (1 : ℝ) := by linarith
  have h : RI2 (lO 3 (2 * t)) (lE 4 (3 * t))
      = (-1) ^ 1 / π * (cL 3 * (1 / 2 * PiT 2 3 (3 * t) (2 * t) 4 - kap 2 (3 * t) * ∫ Z in Ioi (0 : ℝ), Z ^ 4 * Hq 3 (2 * t) Z))
        - (bernoulli 4 : ℝ) / ((4 : ℕ) : ℝ) * Mstar (lO 3 (2 * t)) 2
        + (-1) ^ 1 * (bernoulliFun 3 (2 * t) / ((3 : ℕ) : ℝ)) * (Mstar (lE 4 (3 * t)) (2 - ((3 : ℕ) : ℤ)) / (1 - ((3 : ℕ) : ℝ))) := by
    have hg := isPP_lE (k := 4) (by norm_num) (by decide) hβ0 hβ1
    have h0 := lemmaR_lO_lE 1 2 (by decide) (by decide) hα0 hα1 hg
    rw [perword_bge2 1 2 (by norm_num) hα0 hα1 hβ0 hβ1] at h0
    exact h0
  rw [h]
  unfold sw15
  simp only [cL_three]
  ring

/-- Word 16: `27648 · RI2 (lO 5 t) (lE 2 (3 * t))`. -/
noncomputable def sw16 (t : ℝ) : ℝ :=
  (-1) ^ 2 / π * ((t - 1 / 2) * (∫ Z in Ioi (0 : ℝ), Z ^ 3 * Hq 4 (3 * t) Z) - (1 : ℝ) * (kap 4 (3 * t) * ∫ Z in Ioi (0 : ℝ), Z ^ 4 * Hq 1 t Z))
  - (bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ) * Mstar (lO 5 t) 2
  + (-1) ^ 2 * (bernoulliFun 5 t / ((5 : ℕ) : ℝ)) * (Mstar (lE 2 (3 * t)) (2 - ((5 : ℕ) : ℤ)) / (1 - ((5 : ℕ) : ℝ)))

theorem word_16 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    RI2 (lO 5 t) (lE 2 (3 * t)) = (1 : ℝ) / (2 * π) * PiT 4 1 (3 * t) t 4 + sw16 t := by
  have hα0 : (0 : ℝ) < t := by linarith
  have hα1 : t < (1 : ℝ) := by linarith
  have hβ0 : (0 : ℝ) < 3 * t := by linarith
  have hβ1 : 3 * t < (1 : ℝ) := by linarith
  have h : RI2 (lO 5 t) (lE 2 (3 * t))
      = (-1) ^ 2 / π * ((t - 1 / 2) * (∫ Z in Ioi (0 : ℝ), Z ^ 3 * Hq 4 (3 * t) Z) + cL 1 * (1 / 2 * PiT 4 1 (3 * t) t 4 - kap 4 (3 * t) * ∫ Z in Ioi (0 : ℝ), Z ^ 4 * Hq 1 t Z))
        - (bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ) * Mstar (lO 5 t) 2
        + (-1) ^ 2 * (bernoulliFun 5 t / ((5 : ℕ) : ℝ)) * (Mstar (lE 2 (3 * t)) (2 - ((5 : ℕ) : ℤ)) / (1 - ((5 : ℕ) : ℝ))) := by
    have hg := isPP_lE (k := 2) (by norm_num) (by decide) hβ0 hβ1
    have h0 := lemmaR_lO_lE 3 0 (by decide) (by decide) hα0 hα1 hg
    rw [perword_b0 3 0 rfl (by norm_num) hα0 hα1 hβ0 hβ1] at h0
    exact h0
  rw [h]
  unfold sw16
  simp only [cL_one]
  ring

/-- Word 17: `27648 · RI2 (lO 5 (2 * t)) (lE 2 (3 * t))`. -/
noncomputable def sw17 (t : ℝ) : ℝ :=
  (-1) ^ 2 / π * (((2 * t) - 1 / 2) * (∫ Z in Ioi (0 : ℝ), Z ^ 3 * Hq 4 (3 * t) Z) - (1 : ℝ) * (kap 4 (3 * t) * ∫ Z in Ioi (0 : ℝ), Z ^ 4 * Hq 1 (2 * t) Z))
  - (bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ) * Mstar (lO 5 (2 * t)) 2
  + (-1) ^ 2 * (bernoulliFun 5 (2 * t) / ((5 : ℕ) : ℝ)) * (Mstar (lE 2 (3 * t)) (2 - ((5 : ℕ) : ℤ)) / (1 - ((5 : ℕ) : ℝ)))

theorem word_17 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    RI2 (lO 5 (2 * t)) (lE 2 (3 * t)) = (1 : ℝ) / (2 * π) * PiT 4 1 (3 * t) (2 * t) 4 + sw17 t := by
  have hα0 : (0 : ℝ) < 2 * t := by linarith
  have hα1 : 2 * t < (1 : ℝ) := by linarith
  have hβ0 : (0 : ℝ) < 3 * t := by linarith
  have hβ1 : 3 * t < (1 : ℝ) := by linarith
  have h : RI2 (lO 5 (2 * t)) (lE 2 (3 * t))
      = (-1) ^ 2 / π * (((2 * t) - 1 / 2) * (∫ Z in Ioi (0 : ℝ), Z ^ 3 * Hq 4 (3 * t) Z) + cL 1 * (1 / 2 * PiT 4 1 (3 * t) (2 * t) 4 - kap 4 (3 * t) * ∫ Z in Ioi (0 : ℝ), Z ^ 4 * Hq 1 (2 * t) Z))
        - (bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ) * Mstar (lO 5 (2 * t)) 2
        + (-1) ^ 2 * (bernoulliFun 5 (2 * t) / ((5 : ℕ) : ℝ)) * (Mstar (lE 2 (3 * t)) (2 - ((5 : ℕ) : ℤ)) / (1 - ((5 : ℕ) : ℝ))) := by
    have hg := isPP_lE (k := 2) (by norm_num) (by decide) hβ0 hβ1
    have h0 := lemmaR_lO_lE 3 0 (by decide) (by decide) hα0 hα1 hg
    rw [perword_b0 3 0 rfl (by norm_num) hα0 hα1 hβ0 hβ1] at h0
    exact h0
  rw [h]
  unfold sw17
  simp only [cL_one]
  ring

/-- Word 18: `6144 · RI2 (lO 3 t) (lE 6 0)`. -/
noncomputable def sw18 (t : ℝ) : ℝ :=
  (-1) ^ 1 / π * (-((1 : ℝ) * (kap0 2 * ∫ Z in Ioi (0 : ℝ), Z ^ 6 * Hq 5 t Z)))
  - (bernoulli 6 : ℝ) / ((6 : ℕ) : ℝ) * Mstar (lO 3 t) 2
  + (-1) ^ 1 * (bernoulliFun 3 t / ((3 : ℕ) : ℝ)) * (Mstar (lE 6 0) (2 - ((3 : ℕ) : ℤ)) / (1 - ((3 : ℕ) : ℝ)))

theorem word_18 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    RI2 (lO 3 t) (lE 6 0) = (-1 : ℝ) / (2 * π) * PiT0 2 5 t 6 + sw18 t := by
  have hα0 : (0 : ℝ) < t := by linarith
  have hα1 : t < (1 : ℝ) := by linarith
  have h : RI2 (lO 3 t) (lE 6 0)
      = (-1) ^ 1 / π * (cL 5 * (1 / 2 * PiT0 2 5 t 6 - kap0 2 * ∫ Z in Ioi (0 : ℝ), Z ^ 6 * Hq 5 t Z))
        - (bernoulli 6 : ℝ) / ((6 : ℕ) : ℝ) * Mstar (lO 3 t) 2
        + (-1) ^ 1 * (bernoulliFun 3 t / ((3 : ℕ) : ℝ)) * (Mstar (lE 6 0) (2 - ((3 : ℕ) : ℤ)) / (1 - ((3 : ℕ) : ℝ))) := by
    have hg : IsPP (lE 6 0) (Polynomial.C (-1 / 252) * Polynomial.X ^ 6)
        (Polynomial.C ((bernoulli 6 : ℝ) / ((6 : ℕ) : ℝ))) := by
      rw [bernoulli_six_div]
      exact isPP_lE_six_zero
    have h0 := lemmaR_lO_lE 1 4 (by decide) (by decide) hα0 hα1 hg
    rw [perword0_bge2 1 4 (by norm_num) hα0 hα1] at h0
    exact h0
  rw [h]
  unfold sw18
  simp only [cL_five]
  ring

/-- Word 19: `-6144 · RI2 (lO 3 t) (lE 6 (3 * t))`. -/
noncomputable def sw19 (t : ℝ) : ℝ :=
  (-1) ^ 1 / π * (-((1 : ℝ) * (kap 2 (3 * t) * ∫ Z in Ioi (0 : ℝ), Z ^ 6 * Hq 5 t Z)))
  - (bernoulli 6 : ℝ) / ((6 : ℕ) : ℝ) * Mstar (lO 3 t) 2
  + (-1) ^ 1 * (bernoulliFun 3 t / ((3 : ℕ) : ℝ)) * (Mstar (lE 6 (3 * t)) (2 - ((3 : ℕ) : ℤ)) / (1 - ((3 : ℕ) : ℝ)))

theorem word_19 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    RI2 (lO 3 t) (lE 6 (3 * t)) = (-1 : ℝ) / (2 * π) * PiT 2 5 (3 * t) t 6 + sw19 t := by
  have hα0 : (0 : ℝ) < t := by linarith
  have hα1 : t < (1 : ℝ) := by linarith
  have hβ0 : (0 : ℝ) < 3 * t := by linarith
  have hβ1 : 3 * t < (1 : ℝ) := by linarith
  have h : RI2 (lO 3 t) (lE 6 (3 * t))
      = (-1) ^ 1 / π * (cL 5 * (1 / 2 * PiT 2 5 (3 * t) t 6 - kap 2 (3 * t) * ∫ Z in Ioi (0 : ℝ), Z ^ 6 * Hq 5 t Z))
        - (bernoulli 6 : ℝ) / ((6 : ℕ) : ℝ) * Mstar (lO 3 t) 2
        + (-1) ^ 1 * (bernoulliFun 3 t / ((3 : ℕ) : ℝ)) * (Mstar (lE 6 (3 * t)) (2 - ((3 : ℕ) : ℤ)) / (1 - ((3 : ℕ) : ℝ))) := by
    have hg := isPP_lE (k := 6) (by norm_num) (by decide) hβ0 hβ1
    have h0 := lemmaR_lO_lE 1 4 (by decide) (by decide) hα0 hα1 hg
    rw [perword_bge2 1 4 (by norm_num) hα0 hα1 hβ0 hβ1] at h0
    exact h0
  rw [h]
  unfold sw19
  simp only [cL_five]
  ring

/-- Word 20: `24576 · RI2 (lO 3 (2 * t)) (lE 6 0)`. -/
noncomputable def sw20 (t : ℝ) : ℝ :=
  (-1) ^ 1 / π * (-((1 : ℝ) * (kap0 2 * ∫ Z in Ioi (0 : ℝ), Z ^ 6 * Hq 5 (2 * t) Z)))
  - (bernoulli 6 : ℝ) / ((6 : ℕ) : ℝ) * Mstar (lO 3 (2 * t)) 2
  + (-1) ^ 1 * (bernoulliFun 3 (2 * t) / ((3 : ℕ) : ℝ)) * (Mstar (lE 6 0) (2 - ((3 : ℕ) : ℤ)) / (1 - ((3 : ℕ) : ℝ)))

theorem word_20 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    RI2 (lO 3 (2 * t)) (lE 6 0) = (-1 : ℝ) / (2 * π) * PiT0 2 5 (2 * t) 6 + sw20 t := by
  have hα0 : (0 : ℝ) < 2 * t := by linarith
  have hα1 : 2 * t < (1 : ℝ) := by linarith
  have h : RI2 (lO 3 (2 * t)) (lE 6 0)
      = (-1) ^ 1 / π * (cL 5 * (1 / 2 * PiT0 2 5 (2 * t) 6 - kap0 2 * ∫ Z in Ioi (0 : ℝ), Z ^ 6 * Hq 5 (2 * t) Z))
        - (bernoulli 6 : ℝ) / ((6 : ℕ) : ℝ) * Mstar (lO 3 (2 * t)) 2
        + (-1) ^ 1 * (bernoulliFun 3 (2 * t) / ((3 : ℕ) : ℝ)) * (Mstar (lE 6 0) (2 - ((3 : ℕ) : ℤ)) / (1 - ((3 : ℕ) : ℝ))) := by
    have hg : IsPP (lE 6 0) (Polynomial.C (-1 / 252) * Polynomial.X ^ 6)
        (Polynomial.C ((bernoulli 6 : ℝ) / ((6 : ℕ) : ℝ))) := by
      rw [bernoulli_six_div]
      exact isPP_lE_six_zero
    have h0 := lemmaR_lO_lE 1 4 (by decide) (by decide) hα0 hα1 hg
    rw [perword0_bge2 1 4 (by norm_num) hα0 hα1] at h0
    exact h0
  rw [h]
  unfold sw20
  simp only [cL_five]
  ring

/-- Word 21: `-24576 · RI2 (lO 3 (2 * t)) (lE 6 (3 * t))`. -/
noncomputable def sw21 (t : ℝ) : ℝ :=
  (-1) ^ 1 / π * (-((1 : ℝ) * (kap 2 (3 * t) * ∫ Z in Ioi (0 : ℝ), Z ^ 6 * Hq 5 (2 * t) Z)))
  - (bernoulli 6 : ℝ) / ((6 : ℕ) : ℝ) * Mstar (lO 3 (2 * t)) 2
  + (-1) ^ 1 * (bernoulliFun 3 (2 * t) / ((3 : ℕ) : ℝ)) * (Mstar (lE 6 (3 * t)) (2 - ((3 : ℕ) : ℤ)) / (1 - ((3 : ℕ) : ℝ)))

theorem word_21 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    RI2 (lO 3 (2 * t)) (lE 6 (3 * t)) = (-1 : ℝ) / (2 * π) * PiT 2 5 (3 * t) (2 * t) 6 + sw21 t := by
  have hα0 : (0 : ℝ) < 2 * t := by linarith
  have hα1 : 2 * t < (1 : ℝ) := by linarith
  have hβ0 : (0 : ℝ) < 3 * t := by linarith
  have hβ1 : 3 * t < (1 : ℝ) := by linarith
  have h : RI2 (lO 3 (2 * t)) (lE 6 (3 * t))
      = (-1) ^ 1 / π * (cL 5 * (1 / 2 * PiT 2 5 (3 * t) (2 * t) 6 - kap 2 (3 * t) * ∫ Z in Ioi (0 : ℝ), Z ^ 6 * Hq 5 (2 * t) Z))
        - (bernoulli 6 : ℝ) / ((6 : ℕ) : ℝ) * Mstar (lO 3 (2 * t)) 2
        + (-1) ^ 1 * (bernoulliFun 3 (2 * t) / ((3 : ℕ) : ℝ)) * (Mstar (lE 6 (3 * t)) (2 - ((3 : ℕ) : ℤ)) / (1 - ((3 : ℕ) : ℝ))) := by
    have hg := isPP_lE (k := 6) (by norm_num) (by decide) hβ0 hβ1
    have h0 := lemmaR_lO_lE 1 4 (by decide) (by decide) hα0 hα1 hg
    rw [perword_bge2 1 4 (by norm_num) hα0 hα1 hβ0 hβ1] at h0
    exact h0
  rw [h]
  unfold sw21
  simp only [cL_five]
  ring

/-- Word 22: `15360 · RI2 (lO 3 (3 * t)) (lE 6 0)`. -/
noncomputable def sw22 (t : ℝ) : ℝ :=
  (-1) ^ 1 / π * (-((1 : ℝ) * (kap0 2 * ∫ Z in Ioi (0 : ℝ), Z ^ 6 * Hq 5 (3 * t) Z)))
  - (bernoulli 6 : ℝ) / ((6 : ℕ) : ℝ) * Mstar (lO 3 (3 * t)) 2
  + (-1) ^ 1 * (bernoulliFun 3 (3 * t) / ((3 : ℕ) : ℝ)) * (Mstar (lE 6 0) (2 - ((3 : ℕ) : ℤ)) / (1 - ((3 : ℕ) : ℝ)))

theorem word_22 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    RI2 (lO 3 (3 * t)) (lE 6 0) = (-1 : ℝ) / (2 * π) * PiT0 2 5 (3 * t) 6 + sw22 t := by
  have hα0 : (0 : ℝ) < 3 * t := by linarith
  have hα1 : 3 * t < (1 : ℝ) := by linarith
  have h : RI2 (lO 3 (3 * t)) (lE 6 0)
      = (-1) ^ 1 / π * (cL 5 * (1 / 2 * PiT0 2 5 (3 * t) 6 - kap0 2 * ∫ Z in Ioi (0 : ℝ), Z ^ 6 * Hq 5 (3 * t) Z))
        - (bernoulli 6 : ℝ) / ((6 : ℕ) : ℝ) * Mstar (lO 3 (3 * t)) 2
        + (-1) ^ 1 * (bernoulliFun 3 (3 * t) / ((3 : ℕ) : ℝ)) * (Mstar (lE 6 0) (2 - ((3 : ℕ) : ℤ)) / (1 - ((3 : ℕ) : ℝ))) := by
    have hg : IsPP (lE 6 0) (Polynomial.C (-1 / 252) * Polynomial.X ^ 6)
        (Polynomial.C ((bernoulli 6 : ℝ) / ((6 : ℕ) : ℝ))) := by
      rw [bernoulli_six_div]
      exact isPP_lE_six_zero
    have h0 := lemmaR_lO_lE 1 4 (by decide) (by decide) hα0 hα1 hg
    rw [perword0_bge2 1 4 (by norm_num) hα0 hα1] at h0
    exact h0
  rw [h]
  unfold sw22
  simp only [cL_five]
  ring

/-- Word 23: `129024 · RI2 (lO 3 (3 * t)) (lE 6 t)`. -/
noncomputable def sw23 (t : ℝ) : ℝ :=
  (-1) ^ 1 / π * (-((1 : ℝ) * (kap 2 t * ∫ Z in Ioi (0 : ℝ), Z ^ 6 * Hq 5 (3 * t) Z)))
  - (bernoulli 6 : ℝ) / ((6 : ℕ) : ℝ) * Mstar (lO 3 (3 * t)) 2
  + (-1) ^ 1 * (bernoulliFun 3 (3 * t) / ((3 : ℕ) : ℝ)) * (Mstar (lE 6 t) (2 - ((3 : ℕ) : ℤ)) / (1 - ((3 : ℕ) : ℝ)))

theorem word_23 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    RI2 (lO 3 (3 * t)) (lE 6 t) = (-1 : ℝ) / (2 * π) * PiT 2 5 t (3 * t) 6 + sw23 t := by
  have hα0 : (0 : ℝ) < 3 * t := by linarith
  have hα1 : 3 * t < (1 : ℝ) := by linarith
  have hβ0 : (0 : ℝ) < t := by linarith
  have hβ1 : t < (1 : ℝ) := by linarith
  have h : RI2 (lO 3 (3 * t)) (lE 6 t)
      = (-1) ^ 1 / π * (cL 5 * (1 / 2 * PiT 2 5 t (3 * t) 6 - kap 2 t * ∫ Z in Ioi (0 : ℝ), Z ^ 6 * Hq 5 (3 * t) Z))
        - (bernoulli 6 : ℝ) / ((6 : ℕ) : ℝ) * Mstar (lO 3 (3 * t)) 2
        + (-1) ^ 1 * (bernoulliFun 3 (3 * t) / ((3 : ℕ) : ℝ)) * (Mstar (lE 6 t) (2 - ((3 : ℕ) : ℤ)) / (1 - ((3 : ℕ) : ℝ))) := by
    have hg := isPP_lE (k := 6) (by norm_num) (by decide) hβ0 hβ1
    have h0 := lemmaR_lO_lE 1 4 (by decide) (by decide) hα0 hα1 hg
    rw [perword_bge2 1 4 (by norm_num) hα0 hα1 hβ0 hβ1] at h0
    exact h0
  rw [h]
  unfold sw23
  simp only [cL_five]
  ring

/-- Word 24: `92160 · RI2 (lO 3 (3 * t)) (lE 6 (2 * t))`. -/
noncomputable def sw24 (t : ℝ) : ℝ :=
  (-1) ^ 1 / π * (-((1 : ℝ) * (kap 2 (2 * t) * ∫ Z in Ioi (0 : ℝ), Z ^ 6 * Hq 5 (3 * t) Z)))
  - (bernoulli 6 : ℝ) / ((6 : ℕ) : ℝ) * Mstar (lO 3 (3 * t)) 2
  + (-1) ^ 1 * (bernoulliFun 3 (3 * t) / ((3 : ℕ) : ℝ)) * (Mstar (lE 6 (2 * t)) (2 - ((3 : ℕ) : ℤ)) / (1 - ((3 : ℕ) : ℝ)))

theorem word_24 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    RI2 (lO 3 (3 * t)) (lE 6 (2 * t)) = (-1 : ℝ) / (2 * π) * PiT 2 5 (2 * t) (3 * t) 6 + sw24 t := by
  have hα0 : (0 : ℝ) < 3 * t := by linarith
  have hα1 : 3 * t < (1 : ℝ) := by linarith
  have hβ0 : (0 : ℝ) < 2 * t := by linarith
  have hβ1 : 2 * t < (1 : ℝ) := by linarith
  have h : RI2 (lO 3 (3 * t)) (lE 6 (2 * t))
      = (-1) ^ 1 / π * (cL 5 * (1 / 2 * PiT 2 5 (2 * t) (3 * t) 6 - kap 2 (2 * t) * ∫ Z in Ioi (0 : ℝ), Z ^ 6 * Hq 5 (3 * t) Z))
        - (bernoulli 6 : ℝ) / ((6 : ℕ) : ℝ) * Mstar (lO 3 (3 * t)) 2
        + (-1) ^ 1 * (bernoulliFun 3 (3 * t) / ((3 : ℕ) : ℝ)) * (Mstar (lE 6 (2 * t)) (2 - ((3 : ℕ) : ℤ)) / (1 - ((3 : ℕ) : ℝ))) := by
    have hg := isPP_lE (k := 6) (by norm_num) (by decide) hβ0 hβ1
    have h0 := lemmaR_lO_lE 1 4 (by decide) (by decide) hα0 hα1 hg
    rw [perword_bge2 1 4 (by norm_num) hα0 hα1 hβ0 hβ1] at h0
    exact h0
  rw [h]
  unfold sw24
  simp only [cL_five]
  ring

/-- Word 25: `-21504/5 · RI2 (lO 3 (3 * t)) (lE 6 (3 * t))`. -/
noncomputable def sw25 (t : ℝ) : ℝ :=
  (-1) ^ 1 / π * (-((1 : ℝ) * (kap 2 (3 * t) * ∫ Z in Ioi (0 : ℝ), Z ^ 6 * Hq 5 (3 * t) Z)))
  - (bernoulli 6 : ℝ) / ((6 : ℕ) : ℝ) * Mstar (lO 3 (3 * t)) 2
  + (-1) ^ 1 * (bernoulliFun 3 (3 * t) / ((3 : ℕ) : ℝ)) * (Mstar (lE 6 (3 * t)) (2 - ((3 : ℕ) : ℤ)) / (1 - ((3 : ℕ) : ℝ)))

theorem word_25 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    RI2 (lO 3 (3 * t)) (lE 6 (3 * t)) = (-1 : ℝ) / (2 * π) * PiT 2 5 (3 * t) (3 * t) 6 + sw25 t := by
  have hα0 : (0 : ℝ) < 3 * t := by linarith
  have hα1 : 3 * t < (1 : ℝ) := by linarith
  have hβ0 : (0 : ℝ) < 3 * t := by linarith
  have hβ1 : 3 * t < (1 : ℝ) := by linarith
  have h : RI2 (lO 3 (3 * t)) (lE 6 (3 * t))
      = (-1) ^ 1 / π * (cL 5 * (1 / 2 * PiT 2 5 (3 * t) (3 * t) 6 - kap 2 (3 * t) * ∫ Z in Ioi (0 : ℝ), Z ^ 6 * Hq 5 (3 * t) Z))
        - (bernoulli 6 : ℝ) / ((6 : ℕ) : ℝ) * Mstar (lO 3 (3 * t)) 2
        + (-1) ^ 1 * (bernoulliFun 3 (3 * t) / ((3 : ℕ) : ℝ)) * (Mstar (lE 6 (3 * t)) (2 - ((3 : ℕ) : ℤ)) / (1 - ((3 : ℕ) : ℝ))) := by
    have hg := isPP_lE (k := 6) (by norm_num) (by decide) hβ0 hβ1
    have h0 := lemmaR_lO_lE 1 4 (by decide) (by decide) hα0 hα1 hg
    rw [perword_bge2 1 4 (by norm_num) hα0 hα1 hβ0 hβ1] at h0
    exact h0
  rw [h]
  unfold sw25
  simp only [cL_five]
  ring

/-- Word 26: `147456 · RI2 (lO 5 t) (lE 4 0)`. -/
noncomputable def sw26 (t : ℝ) : ℝ :=
  (-1) ^ 2 / π * (-((-1 : ℝ) * (kap0 4 * ∫ Z in Ioi (0 : ℝ), Z ^ 6 * Hq 3 t Z)))
  - (bernoulli 4 : ℝ) / ((4 : ℕ) : ℝ) * Mstar (lO 5 t) 2
  + (-1) ^ 2 * (bernoulliFun 5 t / ((5 : ℕ) : ℝ)) * (Mstar (lE 4 0) (2 - ((5 : ℕ) : ℤ)) / (1 - ((5 : ℕ) : ℝ)))

theorem word_26 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    RI2 (lO 5 t) (lE 4 0) = (-1 : ℝ) / (2 * π) * PiT0 4 3 t 6 + sw26 t := by
  have hα0 : (0 : ℝ) < t := by linarith
  have hα1 : t < (1 : ℝ) := by linarith
  have h : RI2 (lO 5 t) (lE 4 0)
      = (-1) ^ 2 / π * (cL 3 * (1 / 2 * PiT0 4 3 t 6 - kap0 4 * ∫ Z in Ioi (0 : ℝ), Z ^ 6 * Hq 3 t Z))
        - (bernoulli 4 : ℝ) / ((4 : ℕ) : ℝ) * Mstar (lO 5 t) 2
        + (-1) ^ 2 * (bernoulliFun 5 t / ((5 : ℕ) : ℝ)) * (Mstar (lE 4 0) (2 - ((5 : ℕ) : ℤ)) / (1 - ((5 : ℕ) : ℝ))) := by
    have hg : IsPP (lE 4 0) (Polynomial.C (-1 / 120) * Polynomial.X ^ 4)
        (Polynomial.C ((bernoulli 4 : ℝ) / ((4 : ℕ) : ℝ))) := by
      rw [bernoulli_four_div]
      exact isPP_lE_four_zero
    have h0 := lemmaR_lO_lE 3 2 (by decide) (by decide) hα0 hα1 hg
    rw [perword0_bge2 3 2 (by norm_num) hα0 hα1] at h0
    exact h0
  rw [h]
  unfold sw26
  simp only [cL_three]
  ring

/-- Word 27: `55296 · RI2 (lO 5 t) (lE 4 t)`. -/
noncomputable def sw27 (t : ℝ) : ℝ :=
  (-1) ^ 2 / π * (-((-1 : ℝ) * (kap 4 t * ∫ Z in Ioi (0 : ℝ), Z ^ 6 * Hq 3 t Z)))
  - (bernoulli 4 : ℝ) / ((4 : ℕ) : ℝ) * Mstar (lO 5 t) 2
  + (-1) ^ 2 * (bernoulliFun 5 t / ((5 : ℕ) : ℝ)) * (Mstar (lE 4 t) (2 - ((5 : ℕ) : ℤ)) / (1 - ((5 : ℕ) : ℝ)))

theorem word_27 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    RI2 (lO 5 t) (lE 4 t) = (-1 : ℝ) / (2 * π) * PiT 4 3 t t 6 + sw27 t := by
  have hα0 : (0 : ℝ) < t := by linarith
  have hα1 : t < (1 : ℝ) := by linarith
  have hβ0 : (0 : ℝ) < t := by linarith
  have hβ1 : t < (1 : ℝ) := by linarith
  have h : RI2 (lO 5 t) (lE 4 t)
      = (-1) ^ 2 / π * (cL 3 * (1 / 2 * PiT 4 3 t t 6 - kap 4 t * ∫ Z in Ioi (0 : ℝ), Z ^ 6 * Hq 3 t Z))
        - (bernoulli 4 : ℝ) / ((4 : ℕ) : ℝ) * Mstar (lO 5 t) 2
        + (-1) ^ 2 * (bernoulliFun 5 t / ((5 : ℕ) : ℝ)) * (Mstar (lE 4 t) (2 - ((5 : ℕ) : ℤ)) / (1 - ((5 : ℕ) : ℝ))) := by
    have hg := isPP_lE (k := 4) (by norm_num) (by decide) hβ0 hβ1
    have h0 := lemmaR_lO_lE 3 2 (by decide) (by decide) hα0 hα1 hg
    rw [perword_bge2 3 2 (by norm_num) hα0 hα1 hβ0 hβ1] at h0
    exact h0
  rw [h]
  unfold sw27
  simp only [cL_three]
  ring

/-- Word 28: `-55296 · RI2 (lO 5 t) (lE 4 (2 * t))`. -/
noncomputable def sw28 (t : ℝ) : ℝ :=
  (-1) ^ 2 / π * (-((-1 : ℝ) * (kap 4 (2 * t) * ∫ Z in Ioi (0 : ℝ), Z ^ 6 * Hq 3 t Z)))
  - (bernoulli 4 : ℝ) / ((4 : ℕ) : ℝ) * Mstar (lO 5 t) 2
  + (-1) ^ 2 * (bernoulliFun 5 t / ((5 : ℕ) : ℝ)) * (Mstar (lE 4 (2 * t)) (2 - ((5 : ℕ) : ℤ)) / (1 - ((5 : ℕ) : ℝ)))

theorem word_28 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    RI2 (lO 5 t) (lE 4 (2 * t)) = (-1 : ℝ) / (2 * π) * PiT 4 3 (2 * t) t 6 + sw28 t := by
  have hα0 : (0 : ℝ) < t := by linarith
  have hα1 : t < (1 : ℝ) := by linarith
  have hβ0 : (0 : ℝ) < 2 * t := by linarith
  have hβ1 : 2 * t < (1 : ℝ) := by linarith
  have h : RI2 (lO 5 t) (lE 4 (2 * t))
      = (-1) ^ 2 / π * (cL 3 * (1 / 2 * PiT 4 3 (2 * t) t 6 - kap 4 (2 * t) * ∫ Z in Ioi (0 : ℝ), Z ^ 6 * Hq 3 t Z))
        - (bernoulli 4 : ℝ) / ((4 : ℕ) : ℝ) * Mstar (lO 5 t) 2
        + (-1) ^ 2 * (bernoulliFun 5 t / ((5 : ℕ) : ℝ)) * (Mstar (lE 4 (2 * t)) (2 - ((5 : ℕ) : ℤ)) / (1 - ((5 : ℕ) : ℝ))) := by
    have hg := isPP_lE (k := 4) (by norm_num) (by decide) hβ0 hβ1
    have h0 := lemmaR_lO_lE 3 2 (by decide) (by decide) hα0 hα1 hg
    rw [perword_bge2 3 2 (by norm_num) hα0 hα1 hβ0 hβ1] at h0
    exact h0
  rw [h]
  unfold sw28
  simp only [cL_three]
  ring

/-- Word 29: `129024 · RI2 (lO 5 t) (lE 4 (3 * t))`. -/
noncomputable def sw29 (t : ℝ) : ℝ :=
  (-1) ^ 2 / π * (-((-1 : ℝ) * (kap 4 (3 * t) * ∫ Z in Ioi (0 : ℝ), Z ^ 6 * Hq 3 t Z)))
  - (bernoulli 4 : ℝ) / ((4 : ℕ) : ℝ) * Mstar (lO 5 t) 2
  + (-1) ^ 2 * (bernoulliFun 5 t / ((5 : ℕ) : ℝ)) * (Mstar (lE 4 (3 * t)) (2 - ((5 : ℕ) : ℤ)) / (1 - ((5 : ℕ) : ℝ)))

theorem word_29 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    RI2 (lO 5 t) (lE 4 (3 * t)) = (-1 : ℝ) / (2 * π) * PiT 4 3 (3 * t) t 6 + sw29 t := by
  have hα0 : (0 : ℝ) < t := by linarith
  have hα1 : t < (1 : ℝ) := by linarith
  have hβ0 : (0 : ℝ) < 3 * t := by linarith
  have hβ1 : 3 * t < (1 : ℝ) := by linarith
  have h : RI2 (lO 5 t) (lE 4 (3 * t))
      = (-1) ^ 2 / π * (cL 3 * (1 / 2 * PiT 4 3 (3 * t) t 6 - kap 4 (3 * t) * ∫ Z in Ioi (0 : ℝ), Z ^ 6 * Hq 3 t Z))
        - (bernoulli 4 : ℝ) / ((4 : ℕ) : ℝ) * Mstar (lO 5 t) 2
        + (-1) ^ 2 * (bernoulliFun 5 t / ((5 : ℕ) : ℝ)) * (Mstar (lE 4 (3 * t)) (2 - ((5 : ℕ) : ℤ)) / (1 - ((5 : ℕ) : ℝ))) := by
    have hg := isPP_lE (k := 4) (by norm_num) (by decide) hβ0 hβ1
    have h0 := lemmaR_lO_lE 3 2 (by decide) (by decide) hα0 hα1 hg
    rw [perword_bge2 3 2 (by norm_num) hα0 hα1 hβ0 hβ1] at h0
    exact h0
  rw [h]
  unfold sw29
  simp only [cL_three]
  ring

/-- Word 30: `184320 · RI2 (lO 5 (2 * t)) (lE 4 0)`. -/
noncomputable def sw30 (t : ℝ) : ℝ :=
  (-1) ^ 2 / π * (-((-1 : ℝ) * (kap0 4 * ∫ Z in Ioi (0 : ℝ), Z ^ 6 * Hq 3 (2 * t) Z)))
  - (bernoulli 4 : ℝ) / ((4 : ℕ) : ℝ) * Mstar (lO 5 (2 * t)) 2
  + (-1) ^ 2 * (bernoulliFun 5 (2 * t) / ((5 : ℕ) : ℝ)) * (Mstar (lE 4 0) (2 - ((5 : ℕ) : ℤ)) / (1 - ((5 : ℕ) : ℝ)))

theorem word_30 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    RI2 (lO 5 (2 * t)) (lE 4 0) = (-1 : ℝ) / (2 * π) * PiT0 4 3 (2 * t) 6 + sw30 t := by
  have hα0 : (0 : ℝ) < 2 * t := by linarith
  have hα1 : 2 * t < (1 : ℝ) := by linarith
  have h : RI2 (lO 5 (2 * t)) (lE 4 0)
      = (-1) ^ 2 / π * (cL 3 * (1 / 2 * PiT0 4 3 (2 * t) 6 - kap0 4 * ∫ Z in Ioi (0 : ℝ), Z ^ 6 * Hq 3 (2 * t) Z))
        - (bernoulli 4 : ℝ) / ((4 : ℕ) : ℝ) * Mstar (lO 5 (2 * t)) 2
        + (-1) ^ 2 * (bernoulliFun 5 (2 * t) / ((5 : ℕ) : ℝ)) * (Mstar (lE 4 0) (2 - ((5 : ℕ) : ℤ)) / (1 - ((5 : ℕ) : ℝ))) := by
    have hg : IsPP (lE 4 0) (Polynomial.C (-1 / 120) * Polynomial.X ^ 4)
        (Polynomial.C ((bernoulli 4 : ℝ) / ((4 : ℕ) : ℝ))) := by
      rw [bernoulli_four_div]
      exact isPP_lE_four_zero
    have h0 := lemmaR_lO_lE 3 2 (by decide) (by decide) hα0 hα1 hg
    rw [perword0_bge2 3 2 (by norm_num) hα0 hα1] at h0
    exact h0
  rw [h]
  unfold sw30
  simp only [cL_three]
  ring

/-- Word 31: `-55296 · RI2 (lO 5 (2 * t)) (lE 4 t)`. -/
noncomputable def sw31 (t : ℝ) : ℝ :=
  (-1) ^ 2 / π * (-((-1 : ℝ) * (kap 4 t * ∫ Z in Ioi (0 : ℝ), Z ^ 6 * Hq 3 (2 * t) Z)))
  - (bernoulli 4 : ℝ) / ((4 : ℕ) : ℝ) * Mstar (lO 5 (2 * t)) 2
  + (-1) ^ 2 * (bernoulliFun 5 (2 * t) / ((5 : ℕ) : ℝ)) * (Mstar (lE 4 t) (2 - ((5 : ℕ) : ℤ)) / (1 - ((5 : ℕ) : ℝ)))

theorem word_31 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    RI2 (lO 5 (2 * t)) (lE 4 t) = (-1 : ℝ) / (2 * π) * PiT 4 3 t (2 * t) 6 + sw31 t := by
  have hα0 : (0 : ℝ) < 2 * t := by linarith
  have hα1 : 2 * t < (1 : ℝ) := by linarith
  have hβ0 : (0 : ℝ) < t := by linarith
  have hβ1 : t < (1 : ℝ) := by linarith
  have h : RI2 (lO 5 (2 * t)) (lE 4 t)
      = (-1) ^ 2 / π * (cL 3 * (1 / 2 * PiT 4 3 t (2 * t) 6 - kap 4 t * ∫ Z in Ioi (0 : ℝ), Z ^ 6 * Hq 3 (2 * t) Z))
        - (bernoulli 4 : ℝ) / ((4 : ℕ) : ℝ) * Mstar (lO 5 (2 * t)) 2
        + (-1) ^ 2 * (bernoulliFun 5 (2 * t) / ((5 : ℕ) : ℝ)) * (Mstar (lE 4 t) (2 - ((5 : ℕ) : ℤ)) / (1 - ((5 : ℕ) : ℝ))) := by
    have hg := isPP_lE (k := 4) (by norm_num) (by decide) hβ0 hβ1
    have h0 := lemmaR_lO_lE 3 2 (by decide) (by decide) hα0 hα1 hg
    rw [perword_bge2 3 2 (by norm_num) hα0 hα1 hβ0 hβ1] at h0
    exact h0
  rw [h]
  unfold sw31
  simp only [cL_three]
  ring

/-- Word 32: `55296 · RI2 (lO 5 (2 * t)) (lE 4 (2 * t))`. -/
noncomputable def sw32 (t : ℝ) : ℝ :=
  (-1) ^ 2 / π * (-((-1 : ℝ) * (kap 4 (2 * t) * ∫ Z in Ioi (0 : ℝ), Z ^ 6 * Hq 3 (2 * t) Z)))
  - (bernoulli 4 : ℝ) / ((4 : ℕ) : ℝ) * Mstar (lO 5 (2 * t)) 2
  + (-1) ^ 2 * (bernoulliFun 5 (2 * t) / ((5 : ℕ) : ℝ)) * (Mstar (lE 4 (2 * t)) (2 - ((5 : ℕ) : ℤ)) / (1 - ((5 : ℕ) : ℝ)))

theorem word_32 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    RI2 (lO 5 (2 * t)) (lE 4 (2 * t)) = (-1 : ℝ) / (2 * π) * PiT 4 3 (2 * t) (2 * t) 6 + sw32 t := by
  have hα0 : (0 : ℝ) < 2 * t := by linarith
  have hα1 : 2 * t < (1 : ℝ) := by linarith
  have hβ0 : (0 : ℝ) < 2 * t := by linarith
  have hβ1 : 2 * t < (1 : ℝ) := by linarith
  have h : RI2 (lO 5 (2 * t)) (lE 4 (2 * t))
      = (-1) ^ 2 / π * (cL 3 * (1 / 2 * PiT 4 3 (2 * t) (2 * t) 6 - kap 4 (2 * t) * ∫ Z in Ioi (0 : ℝ), Z ^ 6 * Hq 3 (2 * t) Z))
        - (bernoulli 4 : ℝ) / ((4 : ℕ) : ℝ) * Mstar (lO 5 (2 * t)) 2
        + (-1) ^ 2 * (bernoulliFun 5 (2 * t) / ((5 : ℕ) : ℝ)) * (Mstar (lE 4 (2 * t)) (2 - ((5 : ℕ) : ℤ)) / (1 - ((5 : ℕ) : ℝ))) := by
    have hg := isPP_lE (k := 4) (by norm_num) (by decide) hβ0 hβ1
    have h0 := lemmaR_lO_lE 3 2 (by decide) (by decide) hα0 hα1 hg
    rw [perword_bge2 3 2 (by norm_num) hα0 hα1 hβ0 hβ1] at h0
    exact h0
  rw [h]
  unfold sw32
  simp only [cL_three]
  ring

/-- Word 33: `92160 · RI2 (lO 5 (2 * t)) (lE 4 (3 * t))`. -/
noncomputable def sw33 (t : ℝ) : ℝ :=
  (-1) ^ 2 / π * (-((-1 : ℝ) * (kap 4 (3 * t) * ∫ Z in Ioi (0 : ℝ), Z ^ 6 * Hq 3 (2 * t) Z)))
  - (bernoulli 4 : ℝ) / ((4 : ℕ) : ℝ) * Mstar (lO 5 (2 * t)) 2
  + (-1) ^ 2 * (bernoulliFun 5 (2 * t) / ((5 : ℕ) : ℝ)) * (Mstar (lE 4 (3 * t)) (2 - ((5 : ℕ) : ℤ)) / (1 - ((5 : ℕ) : ℝ)))

theorem word_33 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    RI2 (lO 5 (2 * t)) (lE 4 (3 * t)) = (-1 : ℝ) / (2 * π) * PiT 4 3 (3 * t) (2 * t) 6 + sw33 t := by
  have hα0 : (0 : ℝ) < 2 * t := by linarith
  have hα1 : 2 * t < (1 : ℝ) := by linarith
  have hβ0 : (0 : ℝ) < 3 * t := by linarith
  have hβ1 : 3 * t < (1 : ℝ) := by linarith
  have h : RI2 (lO 5 (2 * t)) (lE 4 (3 * t))
      = (-1) ^ 2 / π * (cL 3 * (1 / 2 * PiT 4 3 (3 * t) (2 * t) 6 - kap 4 (3 * t) * ∫ Z in Ioi (0 : ℝ), Z ^ 6 * Hq 3 (2 * t) Z))
        - (bernoulli 4 : ℝ) / ((4 : ℕ) : ℝ) * Mstar (lO 5 (2 * t)) 2
        + (-1) ^ 2 * (bernoulliFun 5 (2 * t) / ((5 : ℕ) : ℝ)) * (Mstar (lE 4 (3 * t)) (2 - ((5 : ℕ) : ℤ)) / (1 - ((5 : ℕ) : ℝ))) := by
    have hg := isPP_lE (k := 4) (by norm_num) (by decide) hβ0 hβ1
    have h0 := lemmaR_lO_lE 3 2 (by decide) (by decide) hα0 hα1 hg
    rw [perword_bge2 3 2 (by norm_num) hα0 hα1 hβ0 hβ1] at h0
    exact h0
  rw [h]
  unfold sw33
  simp only [cL_three]
  ring

/-- Word 34: `-6144 · RI2 (lO 5 (3 * t)) (lE 4 0)`. -/
noncomputable def sw34 (t : ℝ) : ℝ :=
  (-1) ^ 2 / π * (-((-1 : ℝ) * (kap0 4 * ∫ Z in Ioi (0 : ℝ), Z ^ 6 * Hq 3 (3 * t) Z)))
  - (bernoulli 4 : ℝ) / ((4 : ℕ) : ℝ) * Mstar (lO 5 (3 * t)) 2
  + (-1) ^ 2 * (bernoulliFun 5 (3 * t) / ((5 : ℕ) : ℝ)) * (Mstar (lE 4 0) (2 - ((5 : ℕ) : ℤ)) / (1 - ((5 : ℕ) : ℝ)))

theorem word_34 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    RI2 (lO 5 (3 * t)) (lE 4 0) = (-1 : ℝ) / (2 * π) * PiT0 4 3 (3 * t) 6 + sw34 t := by
  have hα0 : (0 : ℝ) < 3 * t := by linarith
  have hα1 : 3 * t < (1 : ℝ) := by linarith
  have h : RI2 (lO 5 (3 * t)) (lE 4 0)
      = (-1) ^ 2 / π * (cL 3 * (1 / 2 * PiT0 4 3 (3 * t) 6 - kap0 4 * ∫ Z in Ioi (0 : ℝ), Z ^ 6 * Hq 3 (3 * t) Z))
        - (bernoulli 4 : ℝ) / ((4 : ℕ) : ℝ) * Mstar (lO 5 (3 * t)) 2
        + (-1) ^ 2 * (bernoulliFun 5 (3 * t) / ((5 : ℕ) : ℝ)) * (Mstar (lE 4 0) (2 - ((5 : ℕ) : ℤ)) / (1 - ((5 : ℕ) : ℝ))) := by
    have hg : IsPP (lE 4 0) (Polynomial.C (-1 / 120) * Polynomial.X ^ 4)
        (Polynomial.C ((bernoulli 4 : ℝ) / ((4 : ℕ) : ℝ))) := by
      rw [bernoulli_four_div]
      exact isPP_lE_four_zero
    have h0 := lemmaR_lO_lE 3 2 (by decide) (by decide) hα0 hα1 hg
    rw [perword0_bge2 3 2 (by norm_num) hα0 hα1] at h0
    exact h0
  rw [h]
  unfold sw34
  simp only [cL_three]
  ring

/-- Word 35: `18432 · RI2 (lO 5 (3 * t)) (lE 4 t)`. -/
noncomputable def sw35 (t : ℝ) : ℝ :=
  (-1) ^ 2 / π * (-((-1 : ℝ) * (kap 4 t * ∫ Z in Ioi (0 : ℝ), Z ^ 6 * Hq 3 (3 * t) Z)))
  - (bernoulli 4 : ℝ) / ((4 : ℕ) : ℝ) * Mstar (lO 5 (3 * t)) 2
  + (-1) ^ 2 * (bernoulliFun 5 (3 * t) / ((5 : ℕ) : ℝ)) * (Mstar (lE 4 t) (2 - ((5 : ℕ) : ℤ)) / (1 - ((5 : ℕ) : ℝ)))

theorem word_35 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    RI2 (lO 5 (3 * t)) (lE 4 t) = (-1 : ℝ) / (2 * π) * PiT 4 3 t (3 * t) 6 + sw35 t := by
  have hα0 : (0 : ℝ) < 3 * t := by linarith
  have hα1 : 3 * t < (1 : ℝ) := by linarith
  have hβ0 : (0 : ℝ) < t := by linarith
  have hβ1 : t < (1 : ℝ) := by linarith
  have h : RI2 (lO 5 (3 * t)) (lE 4 t)
      = (-1) ^ 2 / π * (cL 3 * (1 / 2 * PiT 4 3 t (3 * t) 6 - kap 4 t * ∫ Z in Ioi (0 : ℝ), Z ^ 6 * Hq 3 (3 * t) Z))
        - (bernoulli 4 : ℝ) / ((4 : ℕ) : ℝ) * Mstar (lO 5 (3 * t)) 2
        + (-1) ^ 2 * (bernoulliFun 5 (3 * t) / ((5 : ℕ) : ℝ)) * (Mstar (lE 4 t) (2 - ((5 : ℕ) : ℤ)) / (1 - ((5 : ℕ) : ℝ))) := by
    have hg := isPP_lE (k := 4) (by norm_num) (by decide) hβ0 hβ1
    have h0 := lemmaR_lO_lE 3 2 (by decide) (by decide) hα0 hα1 hg
    rw [perword_bge2 3 2 (by norm_num) hα0 hα1 hβ0 hβ1] at h0
    exact h0
  rw [h]
  unfold sw35
  simp only [cL_three]
  ring

/-- Word 36: `-18432 · RI2 (lO 5 (3 * t)) (lE 4 (2 * t))`. -/
noncomputable def sw36 (t : ℝ) : ℝ :=
  (-1) ^ 2 / π * (-((-1 : ℝ) * (kap 4 (2 * t) * ∫ Z in Ioi (0 : ℝ), Z ^ 6 * Hq 3 (3 * t) Z)))
  - (bernoulli 4 : ℝ) / ((4 : ℕ) : ℝ) * Mstar (lO 5 (3 * t)) 2
  + (-1) ^ 2 * (bernoulliFun 5 (3 * t) / ((5 : ℕ) : ℝ)) * (Mstar (lE 4 (2 * t)) (2 - ((5 : ℕ) : ℤ)) / (1 - ((5 : ℕ) : ℝ)))

theorem word_36 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    RI2 (lO 5 (3 * t)) (lE 4 (2 * t)) = (-1 : ℝ) / (2 * π) * PiT 4 3 (2 * t) (3 * t) 6 + sw36 t := by
  have hα0 : (0 : ℝ) < 3 * t := by linarith
  have hα1 : 3 * t < (1 : ℝ) := by linarith
  have hβ0 : (0 : ℝ) < 2 * t := by linarith
  have hβ1 : 2 * t < (1 : ℝ) := by linarith
  have h : RI2 (lO 5 (3 * t)) (lE 4 (2 * t))
      = (-1) ^ 2 / π * (cL 3 * (1 / 2 * PiT 4 3 (2 * t) (3 * t) 6 - kap 4 (2 * t) * ∫ Z in Ioi (0 : ℝ), Z ^ 6 * Hq 3 (3 * t) Z))
        - (bernoulli 4 : ℝ) / ((4 : ℕ) : ℝ) * Mstar (lO 5 (3 * t)) 2
        + (-1) ^ 2 * (bernoulliFun 5 (3 * t) / ((5 : ℕ) : ℝ)) * (Mstar (lE 4 (2 * t)) (2 - ((5 : ℕ) : ℤ)) / (1 - ((5 : ℕ) : ℝ))) := by
    have hg := isPP_lE (k := 4) (by norm_num) (by decide) hβ0 hβ1
    have h0 := lemmaR_lO_lE 3 2 (by decide) (by decide) hα0 hα1 hg
    rw [perword_bge2 3 2 (by norm_num) hα0 hα1 hβ0 hβ1] at h0
    exact h0
  rw [h]
  unfold sw36
  simp only [cL_three]
  ring

/-- Word 37: `6144 · RI2 (lO 5 (3 * t)) (lE 4 (3 * t))`. -/
noncomputable def sw37 (t : ℝ) : ℝ :=
  (-1) ^ 2 / π * (-((-1 : ℝ) * (kap 4 (3 * t) * ∫ Z in Ioi (0 : ℝ), Z ^ 6 * Hq 3 (3 * t) Z)))
  - (bernoulli 4 : ℝ) / ((4 : ℕ) : ℝ) * Mstar (lO 5 (3 * t)) 2
  + (-1) ^ 2 * (bernoulliFun 5 (3 * t) / ((5 : ℕ) : ℝ)) * (Mstar (lE 4 (3 * t)) (2 - ((5 : ℕ) : ℤ)) / (1 - ((5 : ℕ) : ℝ)))

theorem word_37 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    RI2 (lO 5 (3 * t)) (lE 4 (3 * t)) = (-1 : ℝ) / (2 * π) * PiT 4 3 (3 * t) (3 * t) 6 + sw37 t := by
  have hα0 : (0 : ℝ) < 3 * t := by linarith
  have hα1 : 3 * t < (1 : ℝ) := by linarith
  have hβ0 : (0 : ℝ) < 3 * t := by linarith
  have hβ1 : 3 * t < (1 : ℝ) := by linarith
  have h : RI2 (lO 5 (3 * t)) (lE 4 (3 * t))
      = (-1) ^ 2 / π * (cL 3 * (1 / 2 * PiT 4 3 (3 * t) (3 * t) 6 - kap 4 (3 * t) * ∫ Z in Ioi (0 : ℝ), Z ^ 6 * Hq 3 (3 * t) Z))
        - (bernoulli 4 : ℝ) / ((4 : ℕ) : ℝ) * Mstar (lO 5 (3 * t)) 2
        + (-1) ^ 2 * (bernoulliFun 5 (3 * t) / ((5 : ℕ) : ℝ)) * (Mstar (lE 4 (3 * t)) (2 - ((5 : ℕ) : ℤ)) / (1 - ((5 : ℕ) : ℝ))) := by
    have hg := isPP_lE (k := 4) (by norm_num) (by decide) hβ0 hβ1
    have h0 := lemmaR_lO_lE 3 2 (by decide) (by decide) hα0 hα1 hg
    rw [perword_bge2 3 2 (by norm_num) hα0 hα1 hβ0 hβ1] at h0
    exact h0
  rw [h]
  unfold sw37
  simp only [cL_three]
  ring

/-- The single-letter part of `fL2`. -/
noncomputable def Single (t : ℝ) : ℝ :=
  ((-13824 : ℝ) / 5) * sw1 t
  + ((-13824 : ℝ) / 5) * sw2 t
  + (-55296 : ℝ) * sw3 t
  + (55296 : ℝ) * sw4 t
  + (-18432 : ℝ) * sw5 t
  + (27648 : ℝ) * sw6 t
  + (27648 : ℝ) * sw7 t
  + (147456 : ℝ) * sw8 t
  + (-129024 : ℝ) * sw9 t
  + (-36864 : ℝ) * sw10 t
  + (18432 : ℝ) * sw11 t
  + (-18432 : ℝ) * sw12 t
  + (-18432 : ℝ) * sw13 t
  + (18432 : ℝ) * sw14 t
  + (18432 : ℝ) * sw15 t
  + (27648 : ℝ) * sw16 t
  + (27648 : ℝ) * sw17 t
  + (6144 : ℝ) * sw18 t
  + (-6144 : ℝ) * sw19 t
  + (24576 : ℝ) * sw20 t
  + (-24576 : ℝ) * sw21 t
  + (15360 : ℝ) * sw22 t
  + (129024 : ℝ) * sw23 t
  + (92160 : ℝ) * sw24 t
  + ((-21504 : ℝ) / 5) * sw25 t
  + (147456 : ℝ) * sw26 t
  + (55296 : ℝ) * sw27 t
  + (-55296 : ℝ) * sw28 t
  + (129024 : ℝ) * sw29 t
  + (184320 : ℝ) * sw30 t
  + (-55296 : ℝ) * sw31 t
  + (55296 : ℝ) * sw32 t
  + (92160 : ℝ) * sw33 t
  + (-6144 : ℝ) * sw34 t
  + (18432 : ℝ) * sw35 t
  + (-18432 : ℝ) * sw36 t
  + (6144 : ℝ) * sw37 t

set_option maxHeartbeats 1600000 in
/-- **`fL2 = Wprod/(2π) + Single`** on `(0, 1/3)`. -/
theorem fL2_split {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) : fL2 t = Wprod t / (2 * π) + Single t := by
  unfold fL2
  rw [word_1 ht0 ht1, word_2 ht0 ht1, word_3 ht0 ht1, word_4 ht0 ht1, word_5 ht0 ht1, word_6 ht0 ht1, word_7 ht0 ht1, word_8 ht0 ht1, word_9 ht0 ht1, word_10 ht0 ht1, word_11 ht0 ht1, word_12 ht0 ht1, word_13 ht0 ht1, word_14 ht0 ht1, word_15 ht0 ht1, word_16 ht0 ht1, word_17 ht0 ht1, word_18 ht0 ht1, word_19 ht0 ht1, word_20 ht0 ht1, word_21 ht0 ht1, word_22 ht0 ht1, word_23 ht0 ht1, word_24 ht0 ht1, word_25 ht0 ht1, word_26 ht0 ht1, word_27 ht0 ht1, word_28 ht0 ht1, word_29 ht0 ht1, word_30 ht0 ht1, word_31 ht0 ht1, word_32 ht0 ht1, word_33 ht0 ht1, word_34 ht0 ht1, word_35 ht0 ht1, word_36 ht0 ht1, word_37 ht0 ht1]
  unfold Wprod Single
  ring

/-- The remainder of Theorem B′: `ρ̃ = Single + (165888/π) I₃ - (110592/π) I₅`. -/
noncomputable def rhoT (t : ℝ) : ℝ := Single t - (-165888 : ℝ) / π * Ifay3 t - (110592 : ℝ) / π * Ifay5 t

/-- `f_L' = Ψ̃_H' + ρ̃` on `(0, 1/3)`. -/
theorem fL_deriv_split {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) : HasDerivAt fL (PsiSD t / (4 * π) + rhoT t) t := by
  have h := hasDerivAt_fL2 ht0 ht1
  refine h.congr_deriv ?_
  rw [fL2_split ht0 ht1, product_part ht0 ht1]
  unfold rhoT
  ring

/-- **Theorem B′ (structural form)**: `d/dt (f_L - Ψ̃_H) = ρ̃` on `(0, 1/3)`. -/
theorem thmB_struct {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) : HasDerivAt (fun t => fL t - PsiH t) (rhoT t) t := by
  have h := (fL_deriv_split ht0 ht1).sub (hasDerivAt_PsiH ht0 ht1)
  refine h.congr_deriv ?_
  ring

end Tower.C6
