"""Generator of Tower/C6/C3Letters.lean (wave C6-L93): the even letters at 0, 1/6, 1/3, 1/2 as Eisenstein q-series.

Generated: degK0..degK4 (the limits Z -> oo of deg0..deg4), kap_solved, and the values of kap_2, kap_4, kap_6 at 1/6, 1/3, 1/2
(certificates by sympy: P_K(c) - v = Q(c) (c^2 - s), c = kap_1, s = kap_1^2).  The head (kap_1 values, the distribution relation of qc,
qc a 0 0 = qa sigma_a) is written by hand.
"""
import os, sys
from fractions import Fraction as Fr
import sympy as sp

sys.path.insert(0, os.path.dirname(__file__))
import gen_degfay as GDF

OUT = os.path.join(os.path.dirname(__file__), '..', 'Tower', 'C6', 'C3Letters.lean')


def fnum(c):
    c = Fr(c)
    if c.denominator == 1:
        return '(%d : ℝ)' % c.numerator
    return '((%d : ℝ) / %d)' % (c.numerator, c.denominator)


def ffac(f, var, lim):
    k, c = f
    if k == 'H':
        return ('kap %d %s' % (c, var)) if lim else ('Ht %d %s Z' % (c, var))
    if k == 'qc':
        return 'qc %d 1 %s Z' % (c, var)
    if k == 'qs':
        return 'qs %d 1 %s Z' % (c, var)
    if k == 'qc0':
        return 'qc %d 1 0 Z' % c


def mono(c, fs, var):
    if not fs:
        return fnum(c)
    if len(fs) == 1:
        return '%s * %s' % (fnum(c), ffac(fs[0], var, False))
    return '%s * (%s * %s)' % (fnum(c), ffac(fs[0], var, False), ffac(fs[1], var, False))


def mono_lim(c, fs, var):
    if any(f[0] != 'H' for f in fs):
        return None
    if not fs:
        return fnum(c)
    if len(fs) == 1:
        return '%s * %s' % (fnum(c), ffac(fs[0], var, True))
    return '%s * (%s * %s)' % (fnum(c), ffac(fs[0], var, True), ffac(fs[1], var, True))


def tname(f):
    return 't%s%d' % f


def thave(f):
    k, c = f
    if k == 'H':
        return 'have %s : Tendsto (fun Z => Ht %d a Z) atTop (𝓝 (kap %d a)) := tendsto_Ht %d a' % (tname(f), c, c, c - 1)
    if k == 'qc':
        return 'have %s : Tendsto (fun Z => qc %d 1 a Z) atTop (𝓝 0) := tendsto_qc %d 1 a' % (tname(f), c, c)
    if k == 'qs':
        return 'have %s : Tendsto (fun Z => qs %d 1 a Z) atTop (𝓝 0) := tendsto_qs %d 1 a' % (tname(f), c, c)
    if k == 'qc0':
        return 'have %s : Tendsto (fun Z => qc %d 1 0 Z) atTop (𝓝 0) := tendsto_qc %d 1 0' % (tname(f), c, c)


def tmono(c, fs):
    if not fs:
        return '(tendsto_const_nhds : Tendsto (fun _ : ℝ => %s) atTop (𝓝 %s))' % (fnum(c), fnum(c))
    if len(fs) == 1:
        return '(%s.const_mul %s)' % (tname(fs[0]), fnum(c))
    return '((%s.mul %s).const_mul %s)' % (tname(fs[0]), tname(fs[1]), fnum(c))


def degK(r, F):
    mons = F[r]
    stmt = ' + '.join(m for m in (mono_lim(c, fs, 'a') for c, fs in mons) if m is not None)
    s = '/-- **degK%d**: the limit `Z → ∞` of `deg%d`. -/\n' % (r, r)
    s += 'theorem degK%d {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :\n    %s = 0 := by\n' % (r, stmt)
    facs = sorted({f for _, fs in mons for f in fs})
    for f in facs:
        s += '  %s\n' % thave(f)
    chain = tmono(*mons[0])
    for c, fs in mons[1:]:
        chain = '(%s.add %s)' % (chain, tmono(c, fs))
    s += '  have hT := %s\n' % chain
    fun = ' + '.join(mono(c, fs, 'a') for c, fs in mons)
    s += '  have hev : (fun Z => %s) =ᶠ[atTop] (fun _ => (0 : ℝ)) := by\n' % fun
    s += '    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Z hZ\n'
    s += '    linear_combination deg%d ha0 ha1 hZ\n' % r
    s += '  have hlim := tendsto_nhds_unique (hT.congr\' hev) tendsto_const_nhds\n'
    s += '  linear_combination hlim\n\n'
    return s


PTS = [('sixth', '(1 / 6)', Fr(3, 4)), ('third', '(1 / 3)', Fr(1, 12)), ('half', '(1 / 2)', Fr(0))]


def kap_polys():
    c = sp.Symbol('c')
    k = {1: c}
    k[2] = sp.Rational(-1, 4) - c * c
    k[3] = 2 * c * k[2]
    k[4] = 2 * k[2] * k[2] - 2 * c * k[3]
    k[5] = 6 * k[2] * k[3] + 2 * c * k[4]
    k[6] = -6 * k[3] * k[3] + 8 * k[2] * k[4] - 2 * c * k[5]
    return c, k


def poly_text(Q, c, var):
    Q = sp.Poly(sp.expand(Q), c)
    terms = []
    for (e,), co in Q.terms():
        co = Fr(str(co))
        if e == 0:
            terms.append(fnum(co))
        else:
            terms.append('%s * kap 1 %s ^ %d' % (fnum(co), var, e))
    return ' + '.join(terms) if terms else '(0 : ℝ)'


def kap_values():
    c, k = kap_polys()
    s = ''
    names = []
    for nm, pt, sv in PTS:
        for K in (2, 4, 6):
            P = sp.expand(k[K])
            s_ = sp.Rational(sv.numerator, sv.denominator)
            v = sp.expand(P.subs(c * c, s_))
            v = sp.nsimplify(sp.expand(sp.Poly(P, c).as_expr().subs(c, sp.sqrt(s_))))
            Q, R = sp.div(sp.expand(P - v), c ** 2 - s_, c)
            assert sp.simplify(R) == 0, (nm, K, R)
            vv = Fr(str(v))
            lname = 'kap%d_%s' % (K, nm)
            s += 'theorem %s : kap %d %s = %s := by\n' % (lname, K, pt, fnum(vv))
            s += '  obtain ⟨h2, h3, h4, h5, h6⟩ := kap_solved (a := %s) (by norm_num) (by norm_num)\n' % pt
            s += '  have hs := kap1_%s_sq\n' % nm
            chain = {2: 'h2', 4: 'h4, h3, h2', 6: 'h6, h5, h4, h3, h2'}[K]
            s += '  rw [%s]\n' % chain
            s += '  linear_combination (%s) * hs\n\n' % poly_text(Q, c, pt)
            names.append(lname)
    return s, names


HEAD = r'''import Mathlib
import Tower.C6.C3Reduce

/-!
# The Gram rung, C3 step 3: the even letters at `0, 1/6, 1/3, 1/2` as Eisenstein `q`-series

Written by `tools/gen_c3letters.py` (the head by hand).

* `degK0` … `degK4`: the limits `Z → ∞` of `deg0` … `deg4`; `kap_solved`: `κ₂ = -1/4 - κ₁²`, `κ₃ = 2κ₁κ₂`, `κ₄ = 2κ₂² - 2κ₁κ₃`,
  `κ₅ = 6κ₂κ₃ + 2κ₁κ₄`, `κ₆ = -6κ₃² + 8κ₂κ₄ - 2κ₁κ₅`; with `κ₁ = cot(πx)/2`: `(κ₂, κ₄, κ₆) = (-1, 5, -91)` at `1/6`, `(-1/3, 1/3, -13/9)`
  at `1/3`, `(-1/4, 1/8, -1/4)` at `1/2`.
* **`qc_distribution`**: `Σ_{j<d} qc_{a,b}(j/d, Z) = d^{a+1} qc_{a,b}(0, dZ)`, hence `qc_half`, `qc_third`, `qc_sixth`.
* `qc_zero_sig`: `qc_{a,0}(0, Z) = Σ σ_a(n) e^{-2πnZ}`.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

/-! ### `κ₁` at `1/6`, `1/3`, `1/2` -/

theorem kap1_sixth_sq : kap 1 (1 / 6) ^ 2 = 3 / 4 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have e : Real.sqrt 3 / 2 / (1 / 2) / 2 = Real.sqrt 3 / 2 := by ring
  rw [kap_one, show π * (1 / 6) = π / 6 by ring, Real.cot_eq_cos_div_sin, Real.cos_pi_div_six, Real.sin_pi_div_six,
    e, div_pow, h3]
  norm_num

theorem kap1_third_sq : kap 1 (1 / 3) ^ 2 = 1 / 12 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  have e : (1 : ℝ) / 2 / (Real.sqrt 3 / 2) / 2 = 1 / (2 * Real.sqrt 3) := by
    first | (field_simp; done) | (field_simp; ring)
  rw [kap_one, show π * (1 / 3) = π / 3 by ring, Real.cot_eq_cos_div_sin, Real.cos_pi_div_three, Real.sin_pi_div_three,
    e, div_pow, mul_pow, h3]
  norm_num

theorem kap1_half_sq : kap 1 (1 / 2) ^ 2 = 0 := by
  rw [kap_one, show π * (1 / 2) = π / 2 by ring, Real.cot_eq_cos_div_sin, Real.cos_pi_div_two]
  simp

/-! ### The distribution relation of `qc` -/

/-- **The distribution relation**: `Σ_{j<d} qc_{a,b}(j/d, Z) = d^{a+1} qc_{a,b}(0, d Z)`. -/
theorem qc_distribution (a b : ℕ) {d : ℕ} (hd : 0 < d) {Z : ℝ} (hZ : 0 < Z) :
    ∑ j ∈ Finset.range d, qc a b ((j : ℝ) / d) Z = (d : ℝ) ^ (a + 1) * qc a b 0 (d * Z) := by
  have hsw : ∑ j ∈ Finset.range d, qc a b ((j : ℝ) / d) Z
      = ∑' p : ℕ × ℕ, ((p.1 : ℝ) + 1) ^ a * ((p.2 : ℝ) + 1) ^ b * ew Z p
          * ∑ j ∈ Finset.range d, Real.cos (2 * π * ((p.1 : ℝ) + 1) * ((j : ℝ) / d)) := by
    unfold qc
    rw [← Summable.tsum_finsetSum (s := Finset.range d)
      (fun (j : ℕ) _ => summable_qc_term a b hZ ((j : ℝ) / d))]
    refine tsum_congr (fun p => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  rw [hsw]
  simp only [sum_cos_div hd]
  have hinj : Function.Injective (fun c : ℕ × ℕ => (d * c.1 + (d - 1), c.2)) := by
    intro x y h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hd (Nat.add_right_cancel h1)) h2
  have hsupp : Function.support
      (fun p : ℕ × ℕ => ((p.1 : ℝ) + 1) ^ a * ((p.2 : ℝ) + 1) ^ b * ew Z p * (if d ∣ p.1 + 1 then (d : ℝ) else 0))
      ⊆ Set.range (fun c : ℕ × ℕ => (d * c.1 + (d - 1), c.2)) := by
    intro p hp
    rw [Function.mem_support] at hp
    by_cases h : d ∣ p.1 + 1
    · obtain ⟨c, hc⟩ := h
      have hc1 : 1 ≤ c := by
        rcases Nat.eq_zero_or_pos c with h0 | h0
        · rw [h0, mul_zero] at hc
          omega
        · exact h0
      refine ⟨(c - 1, p.2), Prod.ext ?_ rfl⟩
      show d * (c - 1) + (d - 1) = p.1
      have h4 : d * (c - 1) + d = d * c := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hc1]
      omega
    · exfalso
      exact hp (by simp [h])
  rw [← hinj.tsum_eq hsupp]
  unfold qc
  rw [← tsum_mul_left]
  refine tsum_congr (fun c => ?_)
  have hdiv : d ∣ d * c.1 + (d - 1) + 1 := ⟨c.1 + 1, by
    have := Nat.sub_add_cancel (show 1 ≤ d by omega)
    rw [Nat.mul_add, mul_one]
    omega⟩
  have h1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_one]
  have hcast : ((d * c.1 + (d - 1) : ℕ) : ℝ) + 1 = (d : ℝ) * ((c.1 : ℝ) + 1) := by
    push_cast [h1]
    ring
  unfold ew
  dsimp only
  rw [if_pos hdiv, hcast, mul_zero, Real.cos_zero, mul_pow,
    show 2 * π * ((d : ℝ) * ((c.1 : ℝ) + 1)) * ((c.2 : ℝ) + 1) * Z
      = 2 * π * ((c.1 : ℝ) + 1) * ((c.2 : ℝ) + 1) * ((d : ℝ) * Z) by ring]
  ring

theorem qc_half (a b : ℕ) {Z : ℝ} (hZ : 0 < Z) :
    qc a b (1 / 2) Z = 2 ^ (a + 1) * qc a b 0 (2 * Z) - qc a b 0 Z := by
  have h := qc_distribution a b (d := 2) (by norm_num) hZ
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_div,
    zero_add] at h
  linarith

theorem qc_third (a b : ℕ) {Z : ℝ} (hZ : 0 < Z) :
    qc a b (1 / 3) Z = (3 ^ (a + 1) * qc a b 0 (3 * Z) - qc a b 0 Z) / 2 := by
  have h := qc_distribution a b (d := 3) (by norm_num) hZ
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_div,
    zero_add] at h
  have hp := qc_one_sub a b (1 / 3) Z
  rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num] at hp
  linarith

theorem qc_sixth (a b : ℕ) {Z : ℝ} (hZ : 0 < Z) :
    qc a b (1 / 6) Z = (6 ^ (a + 1) * qc a b 0 (6 * Z) - 3 ^ (a + 1) * qc a b 0 (3 * Z)
      - 2 ^ (a + 1) * qc a b 0 (2 * Z) + qc a b 0 Z) / 2 := by
  have h := qc_distribution a b (d := 6) (by norm_num) hZ
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_div,
    zero_add] at h
  rw [show (2 : ℝ) / 6 = 1 / 3 by norm_num, show (3 : ℝ) / 6 = 1 / 2 by norm_num,
    show (4 : ℝ) / 6 = 1 - 1 / 3 by norm_num, show (5 : ℝ) / 6 = 1 - 1 / 6 by norm_num,
    qc_one_sub, qc_one_sub] at h
  have h2 := qc_half a b hZ
  have h3 := qc_third a b hZ
  linarith

/-- `qc_{a,0}(0, Z) = Σ_n σ_a(n) e^{-2πnZ}`. -/
theorem qc_zero_sig (a : ℕ) {Z : ℝ} (hZ : 0 < Z) : qc a 0 0 Z = RV6.qa (RV6.sig a) Z := by
  have hsw : qc a 0 0 Z = lc (a + 1) 0 Z := by
    unfold qc lc
    rw [← (Equiv.prodComm ℕ ℕ).tsum_eq]
    refine tsum_congr (fun p => ?_)
    have he : ew Z ((Equiv.prodComm ℕ ℕ) p) = ew Z p := by
      unfold ew
      simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
      congr 1
      ring
    rw [he]
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, mul_zero, Real.cos_zero, pow_zero,
      Nat.add_sub_cancel]
    ring
  rw [hsw, ← tsum_sig_eq_lc a hZ, RV6.qa_eq_shift (RV6.sig_zero a) (RV6.summable_qa (RV6.sig_abs_le a) hZ)]

/-! ### The limits of the degenerate Fay identities, and the values of `κ` -/

'''


def main():
    F = GDF.family()
    out = HEAD
    names = ['kap1_sixth_sq', 'kap1_third_sq', 'kap1_half_sq', 'qc_distribution', 'qc_half', 'qc_third', 'qc_sixth',
             'qc_zero_sig']
    for r in range(len(F)):
        out += degK(r, F)
        names.append('degK%d' % r)
    out += '''/-- The `κ`'s in terms of `κ₁`. -/
theorem kap_solved {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    kap 2 a = -1 / 4 - kap 1 a * kap 1 a ∧ kap 3 a = 2 * kap 1 a * kap 2 a
      ∧ kap 4 a = 2 * kap 2 a * kap 2 a - 2 * kap 1 a * kap 3 a
      ∧ kap 5 a = 6 * kap 2 a * kap 3 a + 2 * kap 1 a * kap 4 a
      ∧ kap 6 a = -6 * kap 3 a * kap 3 a + 8 * kap 2 a * kap 4 a - 2 * kap 1 a * kap 5 a := by
  have e0 := degK0 ha0 ha1
  have e1 := degK1 ha0 ha1
  have e2 := degK2 ha0 ha1
  have e3 := degK3 ha0 ha1
  have e4 := degK4 ha0 ha1
  refine ⟨by linear_combination e0, by linear_combination -e1, by linear_combination -e2, by linear_combination e3,
    by linear_combination e4⟩

'''
    names.append('kap_solved')
    kv, kn = kap_values()
    out += kv
    names += kn
    out += 'end Tower.C6\n'
    with open(OUT, 'w') as fh:
        fh.write(out)
    print('\n'.join(names))


if __name__ == '__main__':
    main()
