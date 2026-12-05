import Mathlib
import Tower.C6.BoseConv

/-!
# Bose chains III: monomial expansion, finiteness and passage to real numbers

* **`beta_int`**: `∫₀^v uᵃ (v-u)ᵏ du = a! k!/(a+k+1)! v^{a+k+1}`, hence the closed forms **`Pphi_eq`**, **`Ppsi_eq`** of the two
  polynomials of `int_rel`;
* the monomial chain integrals `BC3m i j k = BC3(xⁱ yʲ zᵏ)`, `BC2m i j = BC2(xⁱ yʲ)`, and the expansion of a chain integral of a
  nonnegative combination of monomials, **`BC3_m3L`**, **`BC2_m2L`** (lists of (coefficient, exponents));
* finiteness: `BC3m i j k < ∞` for `i ≥ 1` and (`k ≥ 1` or `i + j ≥ 2`) (**`BC3m_fin`**), `BC2m i j < ∞` for `i ≥ 1`
  (**`BC2m_fin`**), via `x S(x) ≤ 1/(2π)`, the substitution `w = x + y` (**`lint_sum_sub`**) and the moments of `S`;
* **`rel7`**: a relation between seven expanded chain integrals holds between their real values.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory
open scoped ENNReal

/-! ### The Beta integral -/

theorem beta_int (a k : ℕ) (v : ℝ) :
    ∫ u in (0 : ℝ)..v, u ^ a * (v - u) ^ k
      = (a.factorial * k.factorial : ℝ) / ((a + k + 1).factorial : ℝ) * v ^ (a + k + 1) := by
  induction k generalizing a with
  | zero =>
    have h1 : (a.factorial : ℝ) ≠ 0 := by positivity
    have h2 : (a : ℝ) + 1 ≠ 0 := by positivity
    have e : ∫ u in (0 : ℝ)..v, u ^ a * (v - u) ^ 0 = v ^ (a + 1) / ((a : ℝ) + 1) := by
      simp only [pow_zero, mul_one, integral_pow]
      rw [zero_pow (by omega : a + 1 ≠ 0), sub_zero]
    rw [e, show a + 0 + 1 = a + 1 by omega, Nat.factorial_succ, Nat.factorial_zero]
    push_cast
    first | (field_simp; done) | (field_simp; ring)
  | succ k ih =>
    have e : (fun u : ℝ => u ^ a * (v - u) ^ (k + 1))
        = fun u => v * (u ^ a * (v - u) ^ k) - u ^ (a + 1) * (v - u) ^ k := by
      funext u
      ring
    have i1 : IntervalIntegrable (fun u : ℝ => v * (u ^ a * (v - u) ^ k)) volume 0 v :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have i2 : IntervalIntegrable (fun u : ℝ => u ^ (a + 1) * (v - u) ^ k) volume 0 v :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [e, intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul, ih a, ih (a + 1)]
    rw [show a + 1 + k + 1 = a + k + 1 + 1 by ring, show a + (k + 1) + 1 = a + k + 1 + 1 by ring,
      Nat.factorial_succ (a + k + 1), Nat.factorial_succ a, Nat.factorial_succ k]
    have h1 : ((a + k + 1).factorial : ℝ) ≠ 0 := by positivity
    have h2 : (a : ℝ) + k + 1 + 1 ≠ 0 := by positivity
    push_cast
    first | (field_simp; done) | (field_simp; ring)

/-- **`Pphi` in closed form.** -/
theorem Pphi_eq (a b c : ℕ) (v y : ℝ) : Pphi a b c v y = ∑ j ∈ Finset.range (c + 1),
    (c.choose j : ℝ) * y ^ (c - j) * ((a.factorial * (b + j).factorial : ℝ) / ((a + (b + j) + 1).factorial : ℝ)
      * v ^ (a + (b + j) + 1)) := by
  unfold Pphi gw
  have e : ∀ u : ℝ, u ^ a * ((v - u) ^ b * (v - u + y) ^ c)
      = ∑ j ∈ Finset.range (c + 1), (c.choose j : ℝ) * y ^ (c - j) * (u ^ a * (v - u) ^ (b + j)) := by
    intro u
    simp only [add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  simp_rw [e]
  rw [intervalIntegral.integral_finset_sum]
  · refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [intervalIntegral.integral_const_mul, beta_int]
  · intro j _
    exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- **`Ppsi` in closed form.** -/
theorem Ppsi_eq (a b c : ℕ) (x v : ℝ) : Ppsi a b c x v = ∑ j ∈ Finset.range (c + 1),
    (c.choose j : ℝ) * (x ^ b * x ^ (c - j)) * ((a.factorial * j.factorial : ℝ) / ((a + j + 1).factorial : ℝ)
      * v ^ (a + j + 1)) := by
  unfold Ppsi gw
  have e : ∀ u : ℝ, u ^ a * (x ^ b * (x + (v - u)) ^ c)
      = ∑ j ∈ Finset.range (c + 1), (c.choose j : ℝ) * (x ^ b * x ^ (c - j)) * (u ^ a * (v - u) ^ j) := by
    intro u
    rw [add_comm x (v - u)]
    simp only [add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  simp_rw [e]
  rw [intervalIntegral.integral_finset_sum]
  · refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [intervalIntegral.integral_const_mul, beta_int]
  · intro j _
    exact Continuous.intervalIntegrable (by fun_prop) _ _

/-! ### Monomial chain integrals and expansion -/

noncomputable def BC3m (i j k : ℕ) : ℝ≥0∞ := BC3 (fun x y z => x ^ i * y ^ j * z ^ k)

noncomputable def BC2m (i j : ℕ) : ℝ≥0∞ := BC2 (fun x y => x ^ i * y ^ j)

/-- A combination of monomials, given as a list of (coefficient, exponents). -/
noncomputable def m3L (l : List (ℝ × ℕ × ℕ × ℕ)) (x y z : ℝ) : ℝ :=
  (l.map fun q => q.1 * (x ^ q.2.1 * y ^ q.2.2.1 * z ^ q.2.2.2)).sum

noncomputable def m2L (l : List (ℝ × ℕ × ℕ)) (x y : ℝ) : ℝ := (l.map fun q => q.1 * (x ^ q.2.1 * y ^ q.2.2)).sum

noncomputable def S3L (l : List (ℝ × ℕ × ℕ × ℕ)) : ℝ≥0∞ :=
  (l.map fun q => ENNReal.ofReal q.1 * BC3m q.2.1 q.2.2.1 q.2.2.2).sum

noncomputable def S2L (l : List (ℝ × ℕ × ℕ)) : ℝ≥0∞ := (l.map fun q => ENNReal.ofReal q.1 * BC2m q.2.1 q.2.2).sum

noncomputable def R3L (l : List (ℝ × ℕ × ℕ × ℕ)) : ℝ :=
  (l.map fun q => q.1 * (BC3m q.2.1 q.2.2.1 q.2.2.2).toReal).sum

noncomputable def R2L (l : List (ℝ × ℕ × ℕ)) : ℝ := (l.map fun q => q.1 * (BC2m q.2.1 q.2.2).toReal).sum

theorem m3L_nonneg (l : List (ℝ × ℕ × ℕ × ℕ)) (hl : ∀ q ∈ l, 0 ≤ q.1) {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) : 0 ≤ m3L l x y z := by
  unfold m3L
  refine List.sum_nonneg (fun r hr => ?_)
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
  have := hl q hq
  positivity

theorem m2L_nonneg (l : List (ℝ × ℕ × ℕ)) (hl : ∀ q ∈ l, 0 ≤ q.1) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ m2L l x y := by
  unfold m2L
  refine List.sum_nonneg (fun r hr => ?_)
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
  have := hl q hq
  positivity

theorem tl_add (F G : ℝ → ℝ → ℝ → ℝ≥0∞) (hF : Measurable fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2) :
    ∫⁻ x in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), ∫⁻ z in Ioi (0 : ℝ), (F x y z + G x y z)
      = (∫⁻ x in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), ∫⁻ z in Ioi (0 : ℝ), F x y z)
        + ∫⁻ x in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), ∫⁻ z in Ioi (0 : ℝ), G x y z := by
  have h1 : ∀ x y, ∫⁻ z in Ioi (0 : ℝ), (F x y z + G x y z)
      = (∫⁻ z in Ioi (0 : ℝ), F x y z) + ∫⁻ z in Ioi (0 : ℝ), G x y z := by
    intro x y
    have hp : Measurable fun z : ℝ => ((x, y, z) : ℝ × ℝ × ℝ) := by fun_prop
    exact lintegral_add_left (hF.comp hp) _
  have h2 : ∀ x, ∫⁻ y in Ioi (0 : ℝ), ((∫⁻ z in Ioi (0 : ℝ), F x y z) + ∫⁻ z in Ioi (0 : ℝ), G x y z)
      = (∫⁻ y in Ioi (0 : ℝ), ∫⁻ z in Ioi (0 : ℝ), F x y z)
        + ∫⁻ y in Ioi (0 : ℝ), ∫⁻ z in Ioi (0 : ℝ), G x y z := by
    intro x
    have hp : Measurable fun q : ℝ × ℝ => ((x, q.1, q.2) : ℝ × ℝ × ℝ) := by fun_prop
    exact lintegral_add_left (hF.comp hp).lintegral_prod_right' _
  calc ∫⁻ x in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), ∫⁻ z in Ioi (0 : ℝ), (F x y z + G x y z)
      = ∫⁻ x in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ),
          ((∫⁻ z in Ioi (0 : ℝ), F x y z) + ∫⁻ z in Ioi (0 : ℝ), G x y z) :=
        lintegral_congr (fun x => lintegral_congr (fun y => h1 x y))
    _ = ∫⁻ x in Ioi (0 : ℝ), ((∫⁻ y in Ioi (0 : ℝ), ∫⁻ z in Ioi (0 : ℝ), F x y z)
          + ∫⁻ y in Ioi (0 : ℝ), ∫⁻ z in Ioi (0 : ℝ), G x y z) := lintegral_congr h2
    _ = _ := lintegral_add_left (meas_dl hF) _

theorem tl_const_mul (r : ℝ≥0∞) (hr : r ≠ ∞) (F : ℝ → ℝ → ℝ → ℝ≥0∞) :
    ∫⁻ x in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), ∫⁻ z in Ioi (0 : ℝ), r * F x y z
      = r * ∫⁻ x in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), ∫⁻ z in Ioi (0 : ℝ), F x y z := by
  rw [← lintegral_const_mul' r _ hr]
  refine lintegral_congr (fun x => ?_)
  exact dl_const_mul r hr (F x)

theorem BC3_add (f g : ℝ → ℝ → ℝ → ℝ) (hf : Continuous fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2)
    (hf0 : ∀ x y z, 0 < x → 0 < y → 0 < z → 0 ≤ f x y z) (hg0 : ∀ x y z, 0 < x → 0 < y → 0 < z → 0 ≤ g x y z) :
    BC3 (fun x y z => f x y z + g x y z) = BC3 f + BC3 g := by
  have hS := measurable_Sb
  unfold BC3
  have hpt : ∫⁻ x in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), ∫⁻ z in Ioi (0 : ℝ),
        ENNReal.ofReal ((f x y z + g x y z) * (Sb x * Sb (x + y) * Sb (x + y + z)))
      = ∫⁻ x in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), ∫⁻ z in Ioi (0 : ℝ),
        (ENNReal.ofReal (f x y z * (Sb x * Sb (x + y) * Sb (x + y + z)))
          + ENNReal.ofReal (g x y z * (Sb x * Sb (x + y) * Sb (x + y + z)))) := by
    refine setLIntegral_congr_fun measurableSet_Ioi (fun x hx => setLIntegral_congr_fun measurableSet_Ioi
      (fun y hy => setLIntegral_congr_fun measurableSet_Ioi (fun z hz => ?_)))
    have hx' : 0 < x := hx
    have hy' : 0 < y := hy
    have hz' : 0 < z := hz
    have s1 := (Sb_pos hx').le
    have s2 := (Sb_pos (add_pos hx' hy')).le
    have s3 := (Sb_pos (add_pos (add_pos hx' hy') hz')).le
    have hK : 0 ≤ Sb x * Sb (x + y) * Sb (x + y + z) := by positivity
    show ENNReal.ofReal ((f x y z + g x y z) * (Sb x * Sb (x + y) * Sb (x + y + z)))
      = ENNReal.ofReal (f x y z * (Sb x * Sb (x + y) * Sb (x + y + z)))
        + ENNReal.ofReal (g x y z * (Sb x * Sb (x + y) * Sb (x + y + z)))
    rw [add_mul, ENNReal.ofReal_add (mul_nonneg (hf0 x y z hx' hy' hz') hK) (mul_nonneg (hg0 x y z hx' hy' hz') hK)]
  rw [hpt]
  have hK : Measurable fun p : ℝ × ℝ × ℝ => Sb p.1 * Sb (p.1 + p.2.1) * Sb (p.1 + p.2.1 + p.2.2) := by fun_prop
  exact tl_add (fun x y z => ENNReal.ofReal (f x y z * (Sb x * Sb (x + y) * Sb (x + y + z))))
    (fun x y z => ENNReal.ofReal (g x y z * (Sb x * Sb (x + y) * Sb (x + y + z))))
    (ENNReal.measurable_ofReal.comp (hf.measurable.mul hK))

theorem BC3_const_mono (r : ℝ) (i j k : ℕ) (hr : 0 ≤ r) :
    BC3 (fun x y z => r * (x ^ i * y ^ j * z ^ k)) = ENNReal.ofReal r * BC3m i j k := by
  unfold BC3m BC3
  rw [← tl_const_mul _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi (fun x _ => setLIntegral_congr_fun measurableSet_Ioi
    (fun y _ => setLIntegral_congr_fun measurableSet_Ioi (fun z _ => ?_)))
  show ENNReal.ofReal (r * (x ^ i * y ^ j * z ^ k) * (Sb x * Sb (x + y) * Sb (x + y + z)))
    = ENNReal.ofReal r * ENNReal.ofReal (x ^ i * y ^ j * z ^ k * (Sb x * Sb (x + y) * Sb (x + y + z)))
  rw [← ENNReal.ofReal_mul hr]
  congr 1
  ring

/-- **Expansion of a chain integral of a nonnegative combination of monomials.** -/
theorem BC3_m3L (l : List (ℝ × ℕ × ℕ × ℕ)) (hl : ∀ q ∈ l, 0 ≤ q.1) : BC3 (m3L l) = S3L l := by
  induction l with
  | nil => simp [BC3, m3L, S3L]
  | cons q l ih =>
    have hq : 0 ≤ q.1 := hl q (by simp)
    have hl' : ∀ r ∈ l, 0 ≤ r.1 := fun r hr => hl r (by simp [hr])
    have e : m3L (q :: l) = fun x y z => q.1 * (x ^ q.2.1 * y ^ q.2.2.1 * z ^ q.2.2.2) + m3L l x y z := by
      funext x y z
      simp [m3L]
    have e2 : S3L (q :: l) = ENNReal.ofReal q.1 * BC3m q.2.1 q.2.2.1 q.2.2.2 + S3L l := by simp [S3L]
    have hc : Continuous fun p : ℝ × ℝ × ℝ => q.1 * (p.1 ^ q.2.1 * p.2.1 ^ q.2.2.1 * p.2.2 ^ q.2.2.2) := by fun_prop
    rw [e, e2, BC3_add (fun x y z => q.1 * (x ^ q.2.1 * y ^ q.2.2.1 * z ^ q.2.2.2)) (m3L l) hc
      (fun x y z hx hy hz => mul_nonneg hq (by positivity))
      (fun x y z hx hy hz => m3L_nonneg l hl' hx.le hy.le hz.le),
      BC3_const_mono _ _ _ _ hq, ih hl']

theorem BC2_add (f g : ℝ → ℝ → ℝ) (hf : Continuous fun p : ℝ × ℝ => f p.1 p.2)
    (hf0 : ∀ x y, 0 < x → 0 < y → 0 ≤ f x y) (hg0 : ∀ x y, 0 < x → 0 < y → 0 ≤ g x y) :
    BC2 (fun x y => f x y + g x y) = BC2 f + BC2 g := by
  have hS := measurable_Sb
  unfold BC2
  have hK : Measurable fun p : ℝ × ℝ => Sb p.1 * Sb (p.1 + p.2) := by fun_prop
  rw [← dl_add (fun x y => ENNReal.ofReal (f x y * (Sb x * Sb (x + y))))
    (fun x y => ENNReal.ofReal (g x y * (Sb x * Sb (x + y))))
    (ENNReal.measurable_ofReal.comp (hf.measurable.mul hK))]
  refine setLIntegral_congr_fun measurableSet_Ioi (fun x hx => setLIntegral_congr_fun measurableSet_Ioi
    (fun y hy => ?_))
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  have s1 := (Sb_pos hx').le
  have s2 := (Sb_pos (add_pos hx' hy')).le
  have hK : 0 ≤ Sb x * Sb (x + y) := by positivity
  show ENNReal.ofReal ((f x y + g x y) * (Sb x * Sb (x + y)))
    = ENNReal.ofReal (f x y * (Sb x * Sb (x + y))) + ENNReal.ofReal (g x y * (Sb x * Sb (x + y)))
  rw [add_mul, ENNReal.ofReal_add (mul_nonneg (hf0 x y hx' hy') hK) (mul_nonneg (hg0 x y hx' hy') hK)]

theorem BC2_const_mono (r : ℝ) (i j : ℕ) (hr : 0 ≤ r) :
    BC2 (fun x y => r * (x ^ i * y ^ j)) = ENNReal.ofReal r * BC2m i j := by
  unfold BC2m BC2
  rw [← dl_const_mul _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi (fun x _ => setLIntegral_congr_fun measurableSet_Ioi
    (fun y _ => ?_))
  show ENNReal.ofReal (r * (x ^ i * y ^ j) * (Sb x * Sb (x + y)))
    = ENNReal.ofReal r * ENNReal.ofReal (x ^ i * y ^ j * (Sb x * Sb (x + y)))
  rw [← ENNReal.ofReal_mul hr]
  congr 1
  ring

theorem BC2_m2L (l : List (ℝ × ℕ × ℕ)) (hl : ∀ q ∈ l, 0 ≤ q.1) : BC2 (m2L l) = S2L l := by
  induction l with
  | nil => simp [BC2, m2L, S2L]
  | cons q l ih =>
    have hq : 0 ≤ q.1 := hl q (by simp)
    have hl' : ∀ r ∈ l, 0 ≤ r.1 := fun r hr => hl r (by simp [hr])
    have e : m2L (q :: l) = fun x y => q.1 * (x ^ q.2.1 * y ^ q.2.2) + m2L l x y := by
      funext x y
      simp [m2L]
    have e2 : S2L (q :: l) = ENNReal.ofReal q.1 * BC2m q.2.1 q.2.2 + S2L l := by simp [S2L]
    have hc : Continuous fun p : ℝ × ℝ => q.1 * (p.1 ^ q.2.1 * p.2 ^ q.2.2) := by fun_prop
    rw [e, e2, BC2_add (fun x y => q.1 * (x ^ q.2.1 * y ^ q.2.2)) (m2L l) hc
      (fun x y hx hy => mul_nonneg hq (by positivity)) (fun x y hx hy => m2L_nonneg l hl' hx.le hy.le),
      BC2_const_mono _ _ _ hq, ih hl']

/-! ### Finiteness -/

theorem xSb_le {x : ℝ} (hx : 0 < x) : x * Sb x ≤ 1 / (2 * π) := by
  have hpi := Real.pi_pos
  have hx' : x ≠ 0 := hx.ne'
  have h := Sb_le hx
  calc x * Sb x ≤ x * (1 / (2 * π * x)) := mul_le_mul_of_nonneg_left h hx.le
    _ = 1 / (2 * π) := by first | (field_simp; done) | (field_simp; ring)

/-- **The substitution `w = x + y`**: `∫∫ F(x+y) = ∫ w F(w)`. -/
theorem lint_sum_sub (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ x in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), F (x + y) = ∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal w * F w := by
  have hm : Measurable fun p : ℝ × ℝ => F p.1 := hF.comp measurable_fst
  calc ∫⁻ x in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), F (x + y)
      = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ), F (s + t) := by
        refine lintegral_congr (fun x => lintegral_congr (fun y => ?_))
        rw [add_comm]
    _ = ∫⁻ u in Ioi (0 : ℝ), ∫⁻ _ in Ioo (0 : ℝ) u, F u := (tri_swap (fun w _ => F w) hm).symm
    _ = ∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal w * F w := by
        refine setLIntegral_congr_fun measurableSet_Ioi (fun w _ => ?_)
        show ∫⁻ _ in Ioo (0 : ℝ) w, F w = ENNReal.ofReal w * F w
        rw [setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm]

theorem lint_fin_of_le {G : ℝ → ℝ≥0∞} {K : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (h : ∀ w, 0 < w → G w ≤ ENNReal.ofReal (K * (w ^ m * Sb w))) : ∫⁻ w in Ioi (0 : ℝ), G w ≠ ∞ := by
  have hI : IntegrableOn (fun w => K * (w ^ m * Sb w)) (Ioi 0) := (integrableOn_pow_mul_Sb m hm).const_mul K
  refine ne_top_of_le_ne_top hI.lintegral_lt_top.ne ?_
  exact setLIntegral_mono' measurableSet_Ioi (fun w hw => h w hw)

theorem ofReal_Fbt_zero (k : ℕ) (hk : 1 ≤ k) :
    ENNReal.ofReal (Fbt k 0) = ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (v ^ k * Sb v) := by
  unfold Fbt
  rw [ofReal_integral_eq_lintegral_ofReal (integrableOn_pow_mul_Sb k hk)]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  have hv' : 0 < v := hv
  exact mul_nonneg (pow_nonneg hv'.le k) (Sb_pos hv').le

theorem lint_tail (k : ℕ) {w : ℝ} (hw : 0 < w) :
    ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (z ^ k * Sb (w + z)) = ENNReal.ofReal (Gb k w) := by
  unfold Gb
  rw [ofReal_integral_eq_lintegral_ofReal (integrableOn_Gb_integrand k hw)]
  · refine setLIntegral_congr_fun measurableSet_Ioi (fun z _ => ?_)
    show ENNReal.ofReal (z ^ k * Sb (w + z)) = ENNReal.ofReal (z ^ k * Sb (z + w))
    rw [add_comm w z]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv' : 0 < v := hv
    exact mul_nonneg (pow_nonneg hv'.le k) (Sb_pos (add_pos hv' hw)).le

/-- The inner integral of the finiteness bound. -/
noncomputable def PsiB (n k : ℕ) (w : ℝ) : ℝ≥0∞ :=
  ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (1 / (2 * π) * w ^ n * (z ^ k * Sb w * Sb (w + z)))

theorem measurable_PsiB (n k : ℕ) : Measurable (PsiB n k) := by
  have hS := measurable_Sb
  have h : Measurable fun p : ℝ × ℝ =>
      ENNReal.ofReal (1 / (2 * π) * p.1 ^ n * (p.2 ^ k * Sb p.1 * Sb (p.1 + p.2))) := by
    fun_prop
  exact h.lintegral_prod_right'

theorem BC3m_le (i j k : ℕ) :
    BC3m (i + 1) j k ≤ ∫⁻ x in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), PsiB (i + j) k (x + y) := by
  unfold BC3m BC3 PsiB
  refine setLIntegral_mono' measurableSet_Ioi (fun x hx => setLIntegral_mono' measurableSet_Ioi (fun y hy =>
    setLIntegral_mono' measurableSet_Ioi (fun z hz => ?_)))
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  have hz' : 0 < z := hz
  refine ENNReal.ofReal_le_ofReal ?_
  have hpi := Real.pi_pos
  have s1 := (Sb_pos hx').le
  have s2 := (Sb_pos (add_pos hx' hy')).le
  have s3 := (Sb_pos (add_pos (add_pos hx' hy') hz')).le
  have hxS := xSb_le hx'
  have hp : x ^ i * y ^ j ≤ (x + y) ^ (i + j) := by
    rw [pow_add]
    exact mul_le_mul (pow_le_pow_left₀ hx'.le (by linarith) i) (pow_le_pow_left₀ hy'.le (by linarith) j)
      (by positivity) (by positivity)
  have hA : 0 ≤ z ^ k * Sb (x + y) * Sb (x + y + z) := by positivity
  have hxS0 : 0 ≤ x * Sb x := by positivity
  have hxy : 0 ≤ (x + y) ^ (i + j) := by positivity
  calc x ^ (i + 1) * y ^ j * z ^ k * (Sb x * Sb (x + y) * Sb (x + y + z))
      = (x ^ i * y ^ j) * (x * Sb x) * (z ^ k * Sb (x + y) * Sb (x + y + z)) := by ring
    _ ≤ (x + y) ^ (i + j) * (1 / (2 * π)) * (z ^ k * Sb (x + y) * Sb (x + y + z)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hp hxS hxS0 hxy) hA
    _ = 1 / (2 * π) * (x + y) ^ (i + j) * (z ^ k * Sb (x + y) * Sb (x + y + z)) := by ring

theorem PsiB_eq (n k : ℕ) {w : ℝ} (hw : 0 < w) :
    PsiB n k w = ENNReal.ofReal (1 / (2 * π) * w ^ n * Sb w) * ENNReal.ofReal (Gb k w) := by
  have hpi := Real.pi_pos
  have hS0 := (Sb_pos hw).le
  have h0 : 0 ≤ 1 / (2 * π) * w ^ n * Sb w := by positivity
  unfold PsiB
  rw [← lint_tail k hw, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi (fun z _ => ?_)
  show ENNReal.ofReal (1 / (2 * π) * w ^ n * (z ^ k * Sb w * Sb (w + z)))
    = ENNReal.ofReal (1 / (2 * π) * w ^ n * Sb w) * ENNReal.ofReal (z ^ k * Sb (w + z))
  rw [← ENNReal.ofReal_mul h0]
  congr 1
  ring

theorem Gb_le_Fbt (k : ℕ) (hk : 1 ≤ k) {w : ℝ} (hw : 0 < w) : Gb k w ≤ Fbt k 0 := Gb_le k hk hw

theorem BC3m_ne_top_k (i j k : ℕ) (hk : 1 ≤ k) : BC3m (i + 1) j k ≠ ∞ := by
  have hpi := Real.pi_pos
  refine ne_top_of_le_ne_top ?_ (BC3m_le i j k)
  rw [lint_sum_sub (PsiB (i + j) k) (measurable_PsiB _ _)]
  have hF := Fbt_nonneg k (le_refl (0 : ℝ))
  refine lint_fin_of_le (K := 1 / (2 * π) * Fbt k 0) (m := i + j + 1) (by omega) (fun w hw => ?_)
  have hS0 := (Sb_pos hw).le
  have h0 : 0 ≤ 1 / (2 * π) * w ^ (i + j) * Sb w := by positivity
  have hG := Gb_le_Fbt k hk hw
  rw [PsiB_eq _ _ hw]
  calc ENNReal.ofReal w * (ENNReal.ofReal (1 / (2 * π) * w ^ (i + j) * Sb w) * ENNReal.ofReal (Gb k w))
      ≤ ENNReal.ofReal w * (ENNReal.ofReal (1 / (2 * π) * w ^ (i + j) * Sb w) * ENNReal.ofReal (Fbt k 0)) :=
        mul_le_mul_right (mul_le_mul_right (ENNReal.ofReal_le_ofReal hG) _) _
    _ = ENNReal.ofReal (1 / (2 * π) * Fbt k 0 * (w ^ (i + j + 1) * Sb w)) := by
        rw [← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_mul hw.le]
        congr 1
        ring

theorem BC3m_ne_top_0 (i j : ℕ) (hij : 1 ≤ i + j) : BC3m (i + 1) j 0 ≠ ∞ := by
  have hpi := Real.pi_pos
  refine ne_top_of_le_ne_top ?_ (BC3m_le i j 0)
  rw [lint_sum_sub (PsiB (i + j) 0) (measurable_PsiB _ _)]
  refine lint_fin_of_le (K := (1 / (2 * π)) ^ 3) (m := i + j) hij (fun w hw => ?_)
  have hS0 := (Sb_pos hw).le
  have h0 : 0 ≤ 1 / (2 * π) * w ^ (i + j) * Sb w := by positivity
  have hG : Gb 0 w ≤ 1 / (2 * π) * Sb w := by
    have h := Gb_le_Sb 0 hw
    simpa using h
  have hxS := xSb_le hw
  rw [PsiB_eq _ _ hw]
  calc ENNReal.ofReal w * (ENNReal.ofReal (1 / (2 * π) * w ^ (i + j) * Sb w) * ENNReal.ofReal (Gb 0 w))
      ≤ ENNReal.ofReal w * (ENNReal.ofReal (1 / (2 * π) * w ^ (i + j) * Sb w) * ENNReal.ofReal (1 / (2 * π) * Sb w)) :=
        mul_le_mul_right (mul_le_mul_right (ENNReal.ofReal_le_ofReal hG) _) _
    _ = ENNReal.ofReal ((1 / (2 * π)) ^ 2 * (w ^ (i + j) * Sb w) * (w * Sb w)) := by
        rw [← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_mul hw.le]
        congr 1
        ring
    _ ≤ ENNReal.ofReal ((1 / (2 * π)) ^ 3 * (w ^ (i + j) * Sb w)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hA : 0 ≤ (1 / (2 * π)) ^ 2 * (w ^ (i + j) * Sb w) := by positivity
        calc (1 / (2 * π)) ^ 2 * (w ^ (i + j) * Sb w) * (w * Sb w)
            ≤ (1 / (2 * π)) ^ 2 * (w ^ (i + j) * Sb w) * (1 / (2 * π)) := mul_le_mul_of_nonneg_left hxS hA
          _ = (1 / (2 * π)) ^ 3 * (w ^ (i + j) * Sb w) := by ring

/-- **Finiteness of the monomial depth-three chain integrals.** -/
theorem BC3m_fin {i j k : ℕ} (hi : 1 ≤ i) (h : 1 ≤ k ∨ 2 ≤ i + j) : BC3m i j k ≠ ∞ := by
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  by_cases hk : 1 ≤ k
  · exact BC3m_ne_top_k i' j k hk
  · have hk0 : k = 0 := by omega
    subst hk0
    exact BC3m_ne_top_0 i' j (by omega)

theorem BC2m_le (i j : ℕ) :
    BC2m (i + 1) j ≤ ∫⁻ x in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ),
      ENNReal.ofReal (1 / (2 * π) * (x + y) ^ (i + j) * Sb (x + y)) := by
  unfold BC2m BC2
  refine setLIntegral_mono' measurableSet_Ioi (fun x hx => setLIntegral_mono' measurableSet_Ioi (fun y hy => ?_))
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  refine ENNReal.ofReal_le_ofReal ?_
  have hpi := Real.pi_pos
  have s1 := (Sb_pos hx').le
  have s2 := (Sb_pos (add_pos hx' hy')).le
  have hxS := xSb_le hx'
  have hp : x ^ i * y ^ j ≤ (x + y) ^ (i + j) := by
    rw [pow_add]
    exact mul_le_mul (pow_le_pow_left₀ hx'.le (by linarith) i) (pow_le_pow_left₀ hy'.le (by linarith) j)
      (by positivity) (by positivity)
  have hxS0 : 0 ≤ x * Sb x := by positivity
  have hxy : 0 ≤ (x + y) ^ (i + j) := by positivity
  calc x ^ (i + 1) * y ^ j * (Sb x * Sb (x + y)) = (x ^ i * y ^ j) * (x * Sb x) * Sb (x + y) := by ring
    _ ≤ (x + y) ^ (i + j) * (1 / (2 * π)) * Sb (x + y) := mul_le_mul_of_nonneg_right (mul_le_mul hp hxS hxS0 hxy) s2
    _ = 1 / (2 * π) * (x + y) ^ (i + j) * Sb (x + y) := by ring

/-- **Finiteness of the monomial depth-two chain integrals.** -/
theorem BC2m_fin {i j : ℕ} (hi : 1 ≤ i) : BC2m i j ≠ ∞ := by
  have hpi := Real.pi_pos
  have hS := measurable_Sb
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  refine ne_top_of_le_ne_top ?_ (BC2m_le i' j)
  have hm : Measurable fun w : ℝ => ENNReal.ofReal (1 / (2 * π) * w ^ (i' + j) * Sb w) := by fun_prop
  rw [lint_sum_sub _ hm]
  refine lint_fin_of_le (K := 1 / (2 * π)) (m := i' + j + 1) (by omega) (fun w hw => ?_)
  have hS0 := (Sb_pos hw).le
  have h0 : 0 ≤ 1 / (2 * π) * w ^ (i' + j) * Sb w := by positivity
  rw [← ENNReal.ofReal_mul hw.le]
  refine le_of_eq ?_
  congr 1
  ring

/-! ### Passage to real numbers -/

/-- Admissible depth-three lists: nonnegative coefficients and finite monomials. -/
def OK3 (l : List (ℝ × ℕ × ℕ × ℕ)) : Prop :=
  ∀ q ∈ l, 0 ≤ q.1 ∧ 1 ≤ q.2.1 ∧ (1 ≤ q.2.2.2 ∨ 2 ≤ q.2.1 + q.2.2.1)

def OK2 (l : List (ℝ × ℕ × ℕ)) : Prop := ∀ q ∈ l, 0 ≤ q.1 ∧ 1 ≤ q.2.1

theorem S3L_ok (l : List (ℝ × ℕ × ℕ × ℕ)) (hl : OK3 l) : S3L l ≠ ∞ ∧ (S3L l).toReal = R3L l := by
  induction l with
  | nil => simp [S3L, R3L]
  | cons q l ih =>
    have hq := hl q (by simp)
    have hl' : OK3 l := fun r hr => hl r (by simp [hr])
    have e1 : S3L (q :: l) = ENNReal.ofReal q.1 * BC3m q.2.1 q.2.2.1 q.2.2.2 + S3L l := by simp [S3L]
    have e2 : R3L (q :: l) = q.1 * (BC3m q.2.1 q.2.2.1 q.2.2.2).toReal + R3L l := by simp [R3L]
    have hf : BC3m q.2.1 q.2.2.1 q.2.2.2 ≠ ∞ := BC3m_fin hq.2.1 hq.2.2
    have hm : ENNReal.ofReal q.1 * BC3m q.2.1 q.2.2.1 q.2.2.2 ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf
    obtain ⟨h1, h2⟩ := ih hl'
    refine ⟨?_, ?_⟩
    · rw [e1]
      exact ENNReal.add_ne_top.mpr ⟨hm, h1⟩
    · rw [e1, e2, ENNReal.toReal_add hm h1, ENNReal.toReal_mul, ENNReal.toReal_ofReal hq.1, h2]

theorem S2L_ok (l : List (ℝ × ℕ × ℕ)) (hl : OK2 l) : S2L l ≠ ∞ ∧ (S2L l).toReal = R2L l := by
  induction l with
  | nil => simp [S2L, R2L]
  | cons q l ih =>
    have hq := hl q (by simp)
    have hl' : OK2 l := fun r hr => hl r (by simp [hr])
    have e1 : S2L (q :: l) = ENNReal.ofReal q.1 * BC2m q.2.1 q.2.2 + S2L l := by simp [S2L]
    have e2 : R2L (q :: l) = q.1 * (BC2m q.2.1 q.2.2).toReal + R2L l := by simp [R2L]
    have hf : BC2m q.2.1 q.2.2 ≠ ∞ := BC2m_fin hq.2
    have hm : ENNReal.ofReal q.1 * BC2m q.2.1 q.2.2 ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf
    obtain ⟨h1, h2⟩ := ih hl'
    refine ⟨?_, ?_⟩
    · rw [e1]
      exact ENNReal.add_ne_top.mpr ⟨hm, h1⟩
    · rw [e1, e2, ENNReal.toReal_add hm h1, ENNReal.toReal_mul, ENNReal.toReal_ofReal hq.1, h2]

/-- **A relation between seven expanded chain integrals holds between their real values.** -/
theorem rel7 {l1 l2 l3 l4 l5 : List (ℝ × ℕ × ℕ × ℕ)} {p1 p2 : List (ℝ × ℕ × ℕ)}
    (h : S3L l1 + S3L l2 + S3L l3 = S2L p1 + S3L l4 + S2L p2 + S3L l5)
    (h1 : OK3 l1) (h2 : OK3 l2) (h3 : OK3 l3) (h4 : OK3 l4) (h5 : OK3 l5) (k1 : OK2 p1) (k2 : OK2 p2) :
    R3L l1 + R3L l2 + R3L l3 = R2L p1 + R3L l4 + R2L p2 + R3L l5 := by
  obtain ⟨a1, b1⟩ := S3L_ok l1 h1
  obtain ⟨a2, b2⟩ := S3L_ok l2 h2
  obtain ⟨a3, b3⟩ := S3L_ok l3 h3
  obtain ⟨a4, b4⟩ := S3L_ok l4 h4
  obtain ⟨a5, b5⟩ := S3L_ok l5 h5
  obtain ⟨c1, d1⟩ := S2L_ok p1 k1
  obtain ⟨c2, d2⟩ := S2L_ok p2 k2
  have h' := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨a1, a2⟩) a3, ENNReal.toReal_add a1 a2,
    ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨c1, a4⟩, c2⟩) a5,
    ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨c1, a4⟩) c2, ENNReal.toReal_add c1 a4] at h'
  simp only [b1, b2, b3, b4, b5, d1, d2] at h'
  exact h'

end Tower.C6
