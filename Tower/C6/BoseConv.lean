import Mathlib
import Tower.C6.BoseChain

/-!
# Bose chains II: the integrated per-`u` relation as a relation between chain integrals

The per-`u` relation of `BoseChain` is integrated against `uᵃ` and each of its six terms is rewritten as a chain integral
`BC3 f = ∫∫∫ f(x,y,z) S(x) S(x+y) S(x+y+z)` or `BC2 f = ∫∫ f(x,y) S(x) S(x+y)` over the positive octant / quadrant, in `ℝ≥0∞`
(Tonelli, so no integrability conditions arise).  The changes of variables are: interchange of two integrations
(**`swap_outer`**, **`swap_inner`**), the triangle interchange `∫_u ∫_{t<u} = ∫_t ∫_{u>t}` (**`tri_swap`**), the shift and the
split of the half-line (`BoseChain`).  With `g = gw b c`:

* `∫ uᵃ S(u) A(u) = BC3((x+y+z)ᵃ g(x,y)) + BC3((x+y)ᵃ g(x,y+z))` (**`conv_SA`**),
* `∫ uᵃ S(u) D(u) = BC3(xᵃ (g(x+y,z) - g(y,z)))` (**`conv_SD`**),
* `∫ uᵃ Φ(u) = BC2(Pphi)` with `Pphi(v,y) = ∫₀^v uᵃ g(v-u,y) du` (**`conv_Phi`**),
* `∫ uᵃ Ψ₃(u) = BC3(yᵃ g(x,z))`, `∫ uᵃ Ψ₄(u) = BC2(Ppsi)` with `Ppsi(x,v) = ∫₀^v uᵃ g(x,v-u) du`,
  `∫ uᵃ Ψ₅(u) = BC3(zᵃ g(x,y))` (**`conv_Psi3`**, **`conv_Psi4`**, **`conv_Psi5`**),

and **`int_rel`** is the resulting identity between seven chain integrals.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory
open scoped ENNReal

/-! ### Chain integrals -/

/-- The depth-three chain integral over the positive octant. -/
noncomputable def BC3 (f : ℝ → ℝ → ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), ∫⁻ z in Ioi (0 : ℝ),
    ENNReal.ofReal (f x y z * (Sb x * Sb (x + y) * Sb (x + y + z)))

/-- The depth-two chain integral over the positive quadrant. -/
noncomputable def BC2 (f : ℝ → ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (f x y * (Sb x * Sb (x + y)))

/-- `Φ`-polynomial `∫₀^v uᵃ g(v-u, y) du`. -/
noncomputable def Pphi (a b c : ℕ) (v y : ℝ) : ℝ := ∫ u in (0 : ℝ)..v, u ^ a * gw b c (v - u) y

/-- `Ψ₄`-polynomial `∫₀^v uᵃ g(x, v-u) du`. -/
noncomputable def Ppsi (a b c : ℕ) (x v : ℝ) : ℝ := ∫ u in (0 : ℝ)..v, u ^ a * gw b c x (v - u)

/-! ### Measurability and the order of integration -/

theorem meas_dl {F : ℝ → ℝ → ℝ → ℝ≥0∞} (hF : Measurable fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2) :
    Measurable fun u => ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), F u t y := by
  have h1 : Measurable fun r : (ℝ × ℝ) × ℝ => F r.1.1 r.1.2 r.2 :=
    hF.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have h2 : Measurable fun q : ℝ × ℝ => ∫⁻ y in Ioi (0 : ℝ), F q.1 q.2 y := h1.lintegral_prod_right'
  exact h2.lintegral_prod_right'

theorem swap_outer (H : ℝ → ℝ → ℝ → ℝ≥0∞) (hH : Measurable fun r : (ℝ × ℝ) × ℝ => H r.1.1 r.1.2 r.2) :
    ∫⁻ u in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), H u t y
      = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ u in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), H u t y :=
  lintegral_lintegral_swap (hH.lintegral_prod_right').aemeasurable

theorem swap_inner (H : ℝ → ℝ → ℝ → ℝ≥0∞) (hH : Measurable fun r : ℝ × ℝ × ℝ => H r.1 r.2.1 r.2.2) :
    ∫⁻ t in Ioi (0 : ℝ), ∫⁻ u in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), H t u y
      = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), ∫⁻ u in Ioi (0 : ℝ), H t u y := by
  refine lintegral_congr (fun t => ?_)
  have h : Measurable fun p : ℝ × ℝ => H t p.1 p.2 := hH.comp (measurable_const.prodMk measurable_id)
  exact lintegral_lintegral_swap h.aemeasurable

theorem lint_Ioo_ind (G : ℝ → ℝ≥0∞) (u : ℝ) :
    ∫⁻ t in Ioo (0 : ℝ) u, G t = ∫⁻ t in Ioi (0 : ℝ), (Iio u).indicator G t := by
  rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio, Set.inter_comm,
    Ioi_inter_Iio]

/-- **The triangle interchange** `∫_{u>0} ∫_{0<t<u} G(u,t) = ∫_{t>0} ∫_{s>0} G(s+t, t)`. -/
theorem tri_swap (G : ℝ → ℝ → ℝ≥0∞) (hG : Measurable fun p : ℝ × ℝ => G p.1 p.2) :
    ∫⁻ u in Ioi (0 : ℝ), ∫⁻ t in Ioo (0 : ℝ) u, G u t = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ), G (s + t) t := by
  have h1 : (fun u => ∫⁻ t in Ioo (0 : ℝ) u, G u t)
      = fun u => ∫⁻ t in Ioi (0 : ℝ), (Iio u).indicator (G u) t := by
    funext u
    exact lint_Ioo_ind (G u) u
  have hm : Measurable (Function.uncurry fun u t => (Iio u).indicator (G u) t) := by
    have e : (Function.uncurry fun u t => (Iio u).indicator (G u) t)
        = fun p : ℝ × ℝ => if p.2 < p.1 then G p.1 p.2 else 0 := by
      funext p
      by_cases h : p.2 < p.1 <;> simp [Function.uncurry, Set.indicator, h]
    rw [e]
    exact Measurable.ite (measurableSet_lt measurable_snd measurable_fst) hG measurable_const
  rw [h1, lintegral_lintegral_swap hm.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
  have ht' : 0 < t := ht
  show ∫⁻ u in Ioi (0 : ℝ), (Iio u).indicator (G u) t = ∫⁻ s in Ioi (0 : ℝ), G (s + t) t
  have h2 : (fun u => (Iio u).indicator (G u) t) = (Ioi t).indicator (fun u => G u t) := by
    funext u
    by_cases h : t < u <;> simp [Set.indicator, h]
  rw [h2, lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    Set.inter_eq_left.mpr (Ioi_subset_Ioi ht'.le)]
  exact (lint_shift (fun u => G u t) t).symm

theorem push_const (r : ℝ → ℝ≥0∞) (hr : ∀ u, r u ≠ ∞) (F : ℝ → ℝ → ℝ → ℝ≥0∞) :
    ∫⁻ u in Ioi (0 : ℝ), r u * ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), F u t y
      = ∫⁻ u in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), r u * F u t y :=
  lintegral_congr (fun u => (dl_const_mul (r u) (hr u) (F u)).symm)

/-! ### The six conversions -/

theorem conv_Psi3 (a b c : ℕ) :
    ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ a) * BPsi3 b c u = BC3 (fun x y z => y ^ a * gw b c x z) := by
  have hS := measurable_Sb
  have hm1 : Measurable fun r : (ℝ × ℝ) × ℝ => ENNReal.ofReal (r.1.1 ^ a)
      * ENNReal.ofReal (gw b c r.1.2 r.2 * (Sb r.1.2 * Sb (r.1.2 + r.1.1) * Sb (r.1.2 + r.1.1 + r.2))) := by
    unfold gw
    fun_prop
  calc ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ a) * BPsi3 b c u
      = ∫⁻ u in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (u ^ a)
          * ENNReal.ofReal (gw b c t y * (Sb t * Sb (t + u) * Sb (t + u + y))) :=
        push_const (fun u => ENNReal.ofReal (u ^ a)) (fun _ => ENNReal.ofReal_ne_top)
          (fun u t y => ENNReal.ofReal (gw b c t y * (Sb t * Sb (t + u) * Sb (t + u + y))))
    _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ u in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (u ^ a)
          * ENNReal.ofReal (gw b c t y * (Sb t * Sb (t + u) * Sb (t + u + y))) :=
        swap_outer (fun u t y => ENNReal.ofReal (u ^ a)
          * ENNReal.ofReal (gw b c t y * (Sb t * Sb (t + u) * Sb (t + u + y)))) hm1
    _ = BC3 (fun x y z => y ^ a * gw b c x z) := by
        unfold BC3
        refine setLIntegral_congr_fun measurableSet_Ioi (fun x hx => setLIntegral_congr_fun measurableSet_Ioi
          (fun y hy => setLIntegral_congr_fun measurableSet_Ioi (fun z hz => ?_)))
        have hy' : 0 < y := hy
        have hya : 0 ≤ y ^ a := pow_nonneg hy'.le a
        show ENNReal.ofReal (y ^ a) * ENNReal.ofReal (gw b c x z * (Sb x * Sb (x + y) * Sb (x + y + z)))
          = ENNReal.ofReal (y ^ a * gw b c x z * (Sb x * Sb (x + y) * Sb (x + y + z)))
        rw [← ENNReal.ofReal_mul hya]
        congr 1
        ring

theorem conv_Psi5 (a b c : ℕ) :
    ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ a) * BPsi5 b c u = BC3 (fun x y z => z ^ a * gw b c x y) := by
  have hS := measurable_Sb
  have hm1 : Measurable fun r : (ℝ × ℝ) × ℝ => ENNReal.ofReal (r.1.1 ^ a)
      * ENNReal.ofReal (gw b c r.1.2 r.2 * (Sb r.1.2 * Sb (r.1.2 + r.2) * Sb (r.1.2 + r.2 + r.1.1))) := by
    unfold gw
    fun_prop
  have hm2 : Measurable fun r : ℝ × ℝ × ℝ => ENNReal.ofReal (r.2.1 ^ a)
      * ENNReal.ofReal (gw b c r.1 r.2.2 * (Sb r.1 * Sb (r.1 + r.2.2) * Sb (r.1 + r.2.2 + r.2.1))) := by
    unfold gw
    fun_prop
  calc ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ a) * BPsi5 b c u
      = ∫⁻ u in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (u ^ a)
          * ENNReal.ofReal (gw b c t y * (Sb t * Sb (t + y) * Sb (t + y + u))) :=
        push_const (fun u => ENNReal.ofReal (u ^ a)) (fun _ => ENNReal.ofReal_ne_top)
          (fun u t y => ENNReal.ofReal (gw b c t y * (Sb t * Sb (t + y) * Sb (t + y + u))))
    _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ u in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (u ^ a)
          * ENNReal.ofReal (gw b c t y * (Sb t * Sb (t + y) * Sb (t + y + u))) :=
        swap_outer (fun u t y => ENNReal.ofReal (u ^ a)
          * ENNReal.ofReal (gw b c t y * (Sb t * Sb (t + y) * Sb (t + y + u)))) hm1
    _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ a)
          * ENNReal.ofReal (gw b c t y * (Sb t * Sb (t + y) * Sb (t + y + u))) :=
        swap_inner (fun t u y => ENNReal.ofReal (u ^ a)
          * ENNReal.ofReal (gw b c t y * (Sb t * Sb (t + y) * Sb (t + y + u)))) hm2
    _ = BC3 (fun x y z => z ^ a * gw b c x y) := by
        unfold BC3
        refine setLIntegral_congr_fun measurableSet_Ioi (fun x hx => setLIntegral_congr_fun measurableSet_Ioi
          (fun y hy => setLIntegral_congr_fun measurableSet_Ioi (fun z hz => ?_)))
        have hz' : 0 < z := hz
        have hza : 0 ≤ z ^ a := pow_nonneg hz'.le a
        show ENNReal.ofReal (z ^ a) * ENNReal.ofReal (gw b c x y * (Sb x * Sb (x + y) * Sb (x + y + z)))
          = ENNReal.ofReal (z ^ a * gw b c x y * (Sb x * Sb (x + y) * Sb (x + y + z)))
        rw [← ENNReal.ofReal_mul hza]
        congr 1
        ring

theorem conv_SD (a b c : ℕ) :
    ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ a) * (ENNReal.ofReal (Sb u) * BD b c u)
      = BC3 (fun x y z => x ^ a * (gw b c (x + y) z - gw b c y z)) := by
  calc ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ a) * (ENNReal.ofReal (Sb u) * BD b c u)
      = ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ a * Sb u) * BD b c u := by
        refine setLIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
        have hu' : 0 < u := hu
        have hua : 0 ≤ u ^ a := pow_nonneg hu'.le a
        show ENNReal.ofReal (u ^ a) * (ENNReal.ofReal (Sb u) * BD b c u) = ENNReal.ofReal (u ^ a * Sb u) * BD b c u
        rw [ENNReal.ofReal_mul hua, mul_assoc]
    _ = ∫⁻ u in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (u ^ a * Sb u)
          * ENNReal.ofReal ((gw b c (t + u) y - gw b c t y) * (Sb (t + u) * Sb (t + u + y))) :=
        push_const (fun u => ENNReal.ofReal (u ^ a * Sb u)) (fun _ => ENNReal.ofReal_ne_top)
          (fun u t y => ENNReal.ofReal ((gw b c (t + u) y - gw b c t y) * (Sb (t + u) * Sb (t + u + y))))
    _ = BC3 (fun x y z => x ^ a * (gw b c (x + y) z - gw b c y z)) := by
        unfold BC3
        refine setLIntegral_congr_fun measurableSet_Ioi (fun x hx => setLIntegral_congr_fun measurableSet_Ioi
          (fun y hy => setLIntegral_congr_fun measurableSet_Ioi (fun z hz => ?_)))
        have hx' : 0 < x := hx
        have h0 : 0 ≤ x ^ a * Sb x := mul_nonneg (pow_nonneg hx'.le a) (Sb_pos hx').le
        show ENNReal.ofReal (x ^ a * Sb x)
            * ENNReal.ofReal ((gw b c (y + x) z - gw b c y z) * (Sb (y + x) * Sb (y + x + z)))
          = ENNReal.ofReal (x ^ a * (gw b c (x + y) z - gw b c y z) * (Sb x * Sb (x + y) * Sb (x + y + z)))
        rw [← ENNReal.ofReal_mul h0, add_comm y x]
        congr 1
        ring

/-- The integrand of the `A`-term after the triangle interchange. -/
noncomputable def kSA (a b c : ℕ) (t s y : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((s + t) ^ a * Sb (s + t)) * ENNReal.ofReal (gw b c t y * (Sb t * Sb (t + y)))

set_option maxHeartbeats 1000000 in
theorem conv_SA (a b c : ℕ) :
    ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ a) * (ENNReal.ofReal (Sb u) * BA b c u)
      = BC3 (fun x y z => (x + y + z) ^ a * gw b c x y) + BC3 (fun x y z => (x + y) ^ a * gw b c x (y + z)) := by
  have hS := measurable_Sb
  have s1 : ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ a) * (ENNReal.ofReal (Sb u) * BA b c u)
      = ∫⁻ u in Ioi (0 : ℝ), ∫⁻ t in Ioo (0 : ℝ) u, ∫⁻ y in Ioi (0 : ℝ),
          ENNReal.ofReal (u ^ a * Sb u) * ENNReal.ofReal (gw b c t y * (Sb t * Sb (t + y))) := by
    refine setLIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
    have hu' : 0 < u := hu
    have hua : 0 ≤ u ^ a := pow_nonneg hu'.le a
    show ENNReal.ofReal (u ^ a) * (ENNReal.ofReal (Sb u) * BA b c u) = ∫⁻ t in Ioo (0 : ℝ) u, ∫⁻ y in Ioi (0 : ℝ),
          ENNReal.ofReal (u ^ a * Sb u) * ENNReal.ofReal (gw b c t y * (Sb t * Sb (t + y)))
    rw [← mul_assoc, ← ENNReal.ofReal_mul hua]
    unfold BA
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr (fun t => ?_)
    exact (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
  have hG : Measurable fun p : ℝ × ℝ => ∫⁻ y in Ioi (0 : ℝ),
      ENNReal.ofReal (p.1 ^ a * Sb p.1) * ENNReal.ofReal (gw b c p.2 y * (Sb p.2 * Sb (p.2 + y))) := by
    have h3 : Measurable fun r : (ℝ × ℝ) × ℝ => ENNReal.ofReal (r.1.1 ^ a * Sb r.1.1)
        * ENNReal.ofReal (gw b c r.1.2 r.2 * (Sb r.1.2 * Sb (r.1.2 + r.2))) := by
      unfold gw
      fun_prop
    exact h3.lintegral_prod_right'
  have hQ : ∀ t, Measurable fun s => ∫⁻ z in Ioi (0 : ℝ), kSA a b c t s (z + s) := by
    intro t
    have h : Measurable fun p : ℝ × ℝ => kSA a b c t p.1 (p.2 + p.1) := by
      unfold kSA gw
      fun_prop
    exact h.lintegral_prod_right'
  have hQQ : Measurable fun t => ∫⁻ s in Ioi (0 : ℝ), ∫⁻ z in Ioi (0 : ℝ), kSA a b c t s (z + s) := by
    have h : Measurable fun p : ℝ × ℝ × ℝ => kSA a b c p.1 p.2.1 (p.2.2 + p.2.1) := by
      unfold kSA gw
      fun_prop
    exact meas_dl (F := fun t s z => kSA a b c t s (z + s)) h
  calc ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ a) * (ENNReal.ofReal (Sb u) * BA b c u)
      = ∫⁻ u in Ioi (0 : ℝ), ∫⁻ t in Ioo (0 : ℝ) u, ∫⁻ y in Ioi (0 : ℝ),
          ENNReal.ofReal (u ^ a * Sb u) * ENNReal.ofReal (gw b c t y * (Sb t * Sb (t + y))) := s1
    _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), kSA a b c t s y :=
        tri_swap (fun u t => ∫⁻ y in Ioi (0 : ℝ),
          ENNReal.ofReal (u ^ a * Sb u) * ENNReal.ofReal (gw b c t y * (Sb t * Sb (t + y)))) hG
    _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ),
          ((∫⁻ y in Ioo (0 : ℝ) s, kSA a b c t s y) + ∫⁻ z in Ioi (0 : ℝ), kSA a b c t s (z + s)) := by
        refine setLIntegral_congr_fun measurableSet_Ioi (fun t _ => setLIntegral_congr_fun measurableSet_Ioi
          (fun s hs => ?_))
        exact lint_split (fun y => kSA a b c t s y) hs
    _ = (∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ), ∫⁻ y in Ioo (0 : ℝ) s, kSA a b c t s y)
        + ∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ), ∫⁻ z in Ioi (0 : ℝ), kSA a b c t s (z + s) := by
        rw [← lintegral_add_right _ hQQ]
        refine lintegral_congr (fun t => ?_)
        exact lintegral_add_right _ (hQ t)
    _ = BC3 (fun x y z => (x + y + z) ^ a * gw b c x y) + BC3 (fun x y z => (x + y) ^ a * gw b c x (y + z)) := by
        congr 1
        · unfold BC3
          refine setLIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
          have ht' : 0 < t := ht
          have hm : Measurable fun p : ℝ × ℝ => kSA a b c t p.1 p.2 := by
            unfold kSA gw
            fun_prop
          refine (tri_swap (fun s y => kSA a b c t s y) hm).trans ?_
          refine setLIntegral_congr_fun measurableSet_Ioi (fun y hy => setLIntegral_congr_fun measurableSet_Ioi
            (fun z hz => ?_))
          have hy' : 0 < y := hy
          have hz' : 0 < z := hz
          show kSA a b c t (z + y) y
            = ENNReal.ofReal ((t + y + z) ^ a * gw b c t y * (Sb t * Sb (t + y) * Sb (t + y + z)))
          unfold kSA
          have e : z + y + t = t + y + z := by ring
          rw [e]
          have h0 : 0 ≤ (t + y + z) ^ a * Sb (t + y + z) :=
            mul_nonneg (pow_nonneg (by linarith) a) (Sb_pos (by linarith)).le
          rw [← ENNReal.ofReal_mul h0]
          congr 1
          ring
        · unfold BC3
          refine setLIntegral_congr_fun measurableSet_Ioi (fun t ht => setLIntegral_congr_fun measurableSet_Ioi
            (fun s hs => setLIntegral_congr_fun measurableSet_Ioi (fun z hz => ?_)))
          have ht' : 0 < t := ht
          have hs' : 0 < s := hs
          show kSA a b c t s (z + s)
            = ENNReal.ofReal ((t + s) ^ a * gw b c t (s + z) * (Sb t * Sb (t + s) * Sb (t + s + z)))
          unfold kSA
          have e1 : s + t = t + s := add_comm s t
          have e2 : z + s = s + z := add_comm z s
          have e3 : t + (s + z) = t + s + z := (add_assoc t s z).symm
          rw [e1, e2, e3]
          have h0 : 0 ≤ (t + s) ^ a * Sb (t + s) :=
            mul_nonneg (pow_nonneg (by linarith) a) (Sb_pos (by linarith)).le
          rw [← ENNReal.ofReal_mul h0]
          congr 1
          ring

/-- The integrand of the `Φ`-term after the shift `v = t + u`. -/
noncomputable def kPhi (a b c : ℕ) (u v : ℝ) : ℝ≥0∞ :=
  ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (u ^ a) * ENNReal.ofReal (gw b c (v - u) y * (Sb v * Sb (v + y)))

theorem lint_Ioo_eq_ofReal {h : ℝ → ℝ} (hc : Continuous h) {v : ℝ} (hv : 0 ≤ v)
    (hnn : ∀ u ∈ Ioo (0 : ℝ) v, 0 ≤ h u) :
    ∫⁻ u in Ioo (0 : ℝ) v, ENNReal.ofReal (h u) = ENNReal.ofReal (∫ u in (0 : ℝ)..v, h u) := by
  rw [intervalIntegral.integral_of_le hv, integral_Ioc_eq_integral_Ioo, ofReal_integral_eq_lintegral_ofReal]
  · exact (hc.integrableOn_Icc : IntegrableOn h (Icc 0 v)).mono_set Ioo_subset_Icc_self
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact hnn u hu

theorem Pphi_nonneg (a b c : ℕ) {v y : ℝ} (hv : 0 ≤ v) (hy : 0 ≤ y) : 0 ≤ Pphi a b c v y := by
  unfold Pphi
  refine intervalIntegral.integral_nonneg hv (fun u hu => ?_)
  exact mul_nonneg (pow_nonneg hu.1 a) (gw_nonneg b c (by linarith [hu.2]) hy)

theorem Ppsi_nonneg (a b c : ℕ) {x v : ℝ} (hx : 0 ≤ x) (hv : 0 ≤ v) : 0 ≤ Ppsi a b c x v := by
  unfold Ppsi
  refine intervalIntegral.integral_nonneg hv (fun u hu => ?_)
  exact mul_nonneg (pow_nonneg hu.1 a) (gw_nonneg b c hx (by linarith [hu.2]))

set_option maxHeartbeats 1000000 in
theorem conv_Phi (a b c : ℕ) :
    ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ a) * BPhi b c u = BC2 (Pphi a b c) := by
  have hS := measurable_Sb
  have hm : Measurable fun p : ℝ × ℝ => kPhi a b c p.2 p.1 := by
    have h3 : Measurable fun r : (ℝ × ℝ) × ℝ => ENNReal.ofReal (r.1.2 ^ a)
        * ENNReal.ofReal (gw b c (r.1.1 - r.1.2) r.2 * (Sb r.1.1 * Sb (r.1.1 + r.2))) := by
      unfold gw
      fun_prop
    unfold kPhi
    exact h3.lintegral_prod_right'
  calc ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ a) * BPhi b c u
      = ∫⁻ u in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (u ^ a)
          * ENNReal.ofReal (gw b c t y * (Sb (t + u) * Sb (t + u + y))) :=
        push_const (fun u => ENNReal.ofReal (u ^ a)) (fun _ => ENNReal.ofReal_ne_top)
          (fun u t y => ENNReal.ofReal (gw b c t y * (Sb (t + u) * Sb (t + u + y))))
    _ = ∫⁻ u in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), kPhi a b c u (t + u) := by
        refine setLIntegral_congr_fun measurableSet_Ioi (fun u _ => setLIntegral_congr_fun measurableSet_Ioi
          (fun t _ => ?_))
        show ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (u ^ a)
            * ENNReal.ofReal (gw b c t y * (Sb (t + u) * Sb (t + u + y))) = kPhi a b c u (t + u)
        unfold kPhi
        rw [add_sub_cancel_right]
    _ = ∫⁻ v in Ioi (0 : ℝ), ∫⁻ u in Ioo (0 : ℝ) v, kPhi a b c u v :=
        (tri_swap (fun v u => kPhi a b c u v) hm).symm
    _ = ∫⁻ v in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (Pphi a b c v y * (Sb v * Sb (v + y))) := by
        refine setLIntegral_congr_fun measurableSet_Ioi (fun v hv => ?_)
        have hv' : 0 < v := hv
        show ∫⁻ u in Ioo (0 : ℝ) v, kPhi a b c u v
          = ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (Pphi a b c v y * (Sb v * Sb (v + y)))
        unfold kPhi
        have hm2 : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (p.1 ^ a)
            * ENNReal.ofReal (gw b c (v - p.1) p.2 * (Sb v * Sb (v + p.2))) := by
          unfold gw
          fun_prop
        rw [lintegral_lintegral_swap (f := fun u y => ENNReal.ofReal (u ^ a)
            * ENNReal.ofReal (gw b c (v - u) y * (Sb v * Sb (v + y)))) hm2.aemeasurable]
        refine setLIntegral_congr_fun measurableSet_Ioi (fun y hy => ?_)
        have hy' : 0 < y := hy
        show ∫⁻ u in Ioo (0 : ℝ) v, ENNReal.ofReal (u ^ a) * ENNReal.ofReal (gw b c (v - u) y * (Sb v * Sb (v + y)))
          = ENNReal.ofReal (Pphi a b c v y * (Sb v * Sb (v + y)))
        have hpt : ∀ u ∈ Ioo (0 : ℝ) v, ENNReal.ofReal (u ^ a) * ENNReal.ofReal (gw b c (v - u) y * (Sb v * Sb (v + y)))
            = ENNReal.ofReal (u ^ a * gw b c (v - u) y) * ENNReal.ofReal (Sb v * Sb (v + y)) := by
          intro u hu
          have h1 : 0 ≤ u ^ a := pow_nonneg hu.1.le a
          have h2 : 0 ≤ gw b c (v - u) y := gw_nonneg b c (by linarith [hu.2]) hy'.le
          rw [← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_mul (mul_nonneg h1 h2)]
          congr 1
          ring
        rw [setLIntegral_congr_fun measurableSet_Ioo hpt, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
        have hc : Continuous fun u : ℝ => u ^ a * gw b c (v - u) y := by
          unfold gw
          fun_prop
        rw [lint_Ioo_eq_ofReal hc hv'.le (fun u hu => mul_nonneg (pow_nonneg hu.1.le a)
          (gw_nonneg b c (by linarith [hu.2]) hy'.le))]
        rw [show (∫ u in (0 : ℝ)..v, u ^ a * gw b c (v - u) y) = Pphi a b c v y from rfl,
          ← ENNReal.ofReal_mul (Pphi_nonneg a b c hv'.le hy'.le)]
    _ = BC2 (Pphi a b c) := rfl

/-- The integrand of the `Ψ₄`-term after the shift `v = y + u`. -/
noncomputable def kPsi4 (a b c : ℕ) (t u v : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (u ^ a) * ENNReal.ofReal (gw b c t (v - u) * (Sb t * Sb (t + v)))

set_option maxHeartbeats 1000000 in
theorem conv_Psi4 (a b c : ℕ) :
    ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ a) * BPsi4 b c u = BC2 (Ppsi a b c) := by
  have hS := measurable_Sb
  have hm1 : Measurable fun r : (ℝ × ℝ) × ℝ => ENNReal.ofReal (r.1.1 ^ a)
      * ENNReal.ofReal (gw b c r.1.2 r.2 * (Sb r.1.2 * Sb (r.1.2 + (r.2 + r.1.1)))) := by
    unfold gw
    fun_prop
  calc ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ a) * BPsi4 b c u
      = ∫⁻ u in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (u ^ a)
          * ENNReal.ofReal (gw b c t y * (Sb t * Sb (t + (y + u)))) :=
        push_const (fun u => ENNReal.ofReal (u ^ a)) (fun _ => ENNReal.ofReal_ne_top)
          (fun u t y => ENNReal.ofReal (gw b c t y * (Sb t * Sb (t + (y + u)))))
    _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ u in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (u ^ a)
          * ENNReal.ofReal (gw b c t y * (Sb t * Sb (t + (y + u)))) :=
        swap_outer (fun u t y => ENNReal.ofReal (u ^ a)
          * ENNReal.ofReal (gw b c t y * (Sb t * Sb (t + (y + u))))) hm1
    _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (Ppsi a b c t v * (Sb t * Sb (t + v))) := by
        refine setLIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
        have ht' : 0 < t := ht
        have hm : Measurable fun p : ℝ × ℝ => kPsi4 a b c t p.2 p.1 := by
          unfold kPsi4 gw
          fun_prop
        show ∫⁻ u in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (u ^ a)
            * ENNReal.ofReal (gw b c t y * (Sb t * Sb (t + (y + u))))
          = ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (Ppsi a b c t v * (Sb t * Sb (t + v)))
        calc ∫⁻ u in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (u ^ a)
              * ENNReal.ofReal (gw b c t y * (Sb t * Sb (t + (y + u))))
            = ∫⁻ u in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), kPsi4 a b c t u (y + u) := by
              refine setLIntegral_congr_fun measurableSet_Ioi (fun u _ => setLIntegral_congr_fun measurableSet_Ioi
                (fun y _ => ?_))
              show ENNReal.ofReal (u ^ a) * ENNReal.ofReal (gw b c t y * (Sb t * Sb (t + (y + u))))
                = kPsi4 a b c t u (y + u)
              unfold kPsi4
              rw [add_sub_cancel_right]
          _ = ∫⁻ v in Ioi (0 : ℝ), ∫⁻ u in Ioo (0 : ℝ) v, kPsi4 a b c t u v :=
              (tri_swap (fun v u => kPsi4 a b c t u v) hm).symm
          _ = ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (Ppsi a b c t v * (Sb t * Sb (t + v))) := by
              refine setLIntegral_congr_fun measurableSet_Ioi (fun v hv => ?_)
              have hv' : 0 < v := hv
              show ∫⁻ u in Ioo (0 : ℝ) v, kPsi4 a b c t u v = ENNReal.ofReal (Ppsi a b c t v * (Sb t * Sb (t + v)))
              have hpt : ∀ u ∈ Ioo (0 : ℝ) v, kPsi4 a b c t u v
                  = ENNReal.ofReal (u ^ a * gw b c t (v - u)) * ENNReal.ofReal (Sb t * Sb (t + v)) := by
                intro u hu
                have h1 : 0 ≤ u ^ a := pow_nonneg hu.1.le a
                have h2 : 0 ≤ gw b c t (v - u) := gw_nonneg b c ht'.le (by linarith [hu.2])
                unfold kPsi4
                rw [← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_mul (mul_nonneg h1 h2)]
                congr 1
                ring
              rw [setLIntegral_congr_fun measurableSet_Ioo hpt, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
              have hc : Continuous fun u : ℝ => u ^ a * gw b c t (v - u) := by
                unfold gw
                fun_prop
              rw [lint_Ioo_eq_ofReal hc hv'.le (fun u hu => mul_nonneg (pow_nonneg hu.1.le a)
                (gw_nonneg b c ht'.le (by linarith [hu.2])))]
              rw [show (∫ u in (0 : ℝ)..v, u ^ a * gw b c t (v - u)) = Ppsi a b c t v from rfl,
                ← ENNReal.ofReal_mul (Ppsi_nonneg a b c ht'.le hv'.le)]
    _ = BC2 (Ppsi a b c) := rfl

/-! ### The integrated relation -/

theorem measurable_BD (b c : ℕ) : Measurable (BD b c) := by
  have hS := measurable_Sb
  unfold BD
  exact meas_dl (F := fun u t y => ENNReal.ofReal ((gw b c (t + u) y - gw b c t y) * (Sb (t + u) * Sb (t + u + y))))
    (by beta_reduce; unfold gw; fun_prop)

theorem measurable_BPsi3 (b c : ℕ) : Measurable (BPsi3 b c) := by
  have hS := measurable_Sb
  unfold BPsi3
  exact meas_dl (F := fun u t y => ENNReal.ofReal (gw b c t y * (Sb t * Sb (t + u) * Sb (t + u + y))))
    (by beta_reduce; unfold gw; fun_prop)

theorem measurable_BPsi4 (b c : ℕ) : Measurable (BPsi4 b c) := by
  have hS := measurable_Sb
  unfold BPsi4
  exact meas_dl (F := fun u t y => ENNReal.ofReal (gw b c t y * (Sb t * Sb (t + (y + u)))))
    (by beta_reduce; unfold gw; fun_prop)

theorem measurable_BPsi5 (b c : ℕ) : Measurable (BPsi5 b c) := by
  have hS := measurable_Sb
  unfold BPsi5
  exact meas_dl (F := fun u t y => ENNReal.ofReal (gw b c t y * (Sb t * Sb (t + y) * Sb (t + y + u))))
    (by beta_reduce; unfold gw; fun_prop)

/-- **The integrated per-`u` relation** between seven chain integrals. -/
theorem int_rel (a b c : ℕ) :
    BC3 (fun x y z => (x + y + z) ^ a * gw b c x y) + BC3 (fun x y z => (x + y) ^ a * gw b c x (y + z))
      + BC3 (fun x y z => x ^ a * (gw b c (x + y) z - gw b c y z))
      = BC2 (Pphi a b c) + BC3 (fun x y z => y ^ a * gw b c x z) + BC2 (Ppsi a b c)
        + BC3 (fun x y z => z ^ a * gw b c x y) := by
  have hS := measurable_Sb
  have mD := measurable_BD b c
  have m3 := measurable_BPsi3 b c
  have m4 := measurable_BPsi4 b c
  have m5 := measurable_BPsi5 b c
  have mD' : Measurable fun u : ℝ => ENNReal.ofReal (u ^ a) * (ENNReal.ofReal (Sb u) * BD b c u) := by fun_prop
  have m3' : Measurable fun u : ℝ => ENNReal.ofReal (u ^ a) * BPsi3 b c u := by fun_prop
  have m4' : Measurable fun u : ℝ => ENNReal.ofReal (u ^ a) * BPsi4 b c u := by fun_prop
  have m5' : Measurable fun u : ℝ => ENNReal.ofReal (u ^ a) * BPsi5 b c u := by fun_prop
  have key : ∫⁻ u in Ioi (0 : ℝ), (ENNReal.ofReal (u ^ a) * (ENNReal.ofReal (Sb u) * BA b c u)
        + ENNReal.ofReal (u ^ a) * (ENNReal.ofReal (Sb u) * BD b c u))
      = ∫⁻ u in Ioi (0 : ℝ), (ENNReal.ofReal (u ^ a) * BPhi b c u + ENNReal.ofReal (u ^ a) * BPsi3 b c u
        + ENNReal.ofReal (u ^ a) * BPsi4 b c u + ENNReal.ofReal (u ^ a) * BPsi5 b c u) := by
    refine setLIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
    have h := perU_rel b c (show (0 : ℝ) < u from hu)
    show ENNReal.ofReal (u ^ a) * (ENNReal.ofReal (Sb u) * BA b c u)
        + ENNReal.ofReal (u ^ a) * (ENNReal.ofReal (Sb u) * BD b c u)
      = ENNReal.ofReal (u ^ a) * BPhi b c u + ENNReal.ofReal (u ^ a) * BPsi3 b c u
        + ENNReal.ofReal (u ^ a) * BPsi4 b c u + ENNReal.ofReal (u ^ a) * BPsi5 b c u
    calc ENNReal.ofReal (u ^ a) * (ENNReal.ofReal (Sb u) * BA b c u)
          + ENNReal.ofReal (u ^ a) * (ENNReal.ofReal (Sb u) * BD b c u)
        = ENNReal.ofReal (u ^ a) * (ENNReal.ofReal (Sb u) * BA b c u + ENNReal.ofReal (Sb u) * BD b c u) := by
          ring
      _ = ENNReal.ofReal (u ^ a) * (BPhi b c u + BPsi3 b c u + BPsi4 b c u + BPsi5 b c u) := by rw [h]
      _ = _ := by ring
  rw [lintegral_add_right _ mD', lintegral_add_right _ m5', lintegral_add_right _ m4',
    lintegral_add_right _ m3'] at key
  rw [← conv_SA a b c, ← conv_SD a b c, ← conv_Phi a b c, ← conv_Psi3 a b c, ← conv_Psi4 a b c,
    ← conv_Psi5 a b c]
  exact key

end Tower.C6
