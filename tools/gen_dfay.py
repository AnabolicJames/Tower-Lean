#!/usr/bin/env python3
"""Writes Tower/C6/DFay.lean (step 13, part 1 of the Gram rung): FAY_(0,0) and its x2-derivatives dFAY_(0,j) in the H-frame.

With x12 = x1 + x2, 0 < x1, 0 < x2, x12 < 1, Z > 0, Ht_K = Ht K . Z, the completed weight-one identity (FAY_(0,0) for the limits
LamC, LamC 1 = i Ht 1, LamC 2 = -lE 2, lE 2 = 1/12 - 2 qc 0 1) reads

    stage 0:  Ht1(x1) Ht1(x2) - 1 * (Ht1(x12) Ht1(x2)) - Ht1(x12) Ht1(x1) = 1/4 - 2 (qc01(x12) + qc01(x2) + qc01(x1)),

and (1/(2 pi)) d/dx2 of stage j - 1 is, up to the sign mu_j, stage j (j = 1..5):

    Ht1(x1) Ht_(j+1)(x2) - sum_b c_(j,b) Ht_(j-b+1)(x12) Ht_(b+1)(x2) - Ht_(j+1)(x12) Ht1(x1) = r_j (q_j(x12) + q_j(x2)),

c_(j,b) = C(j,b) sigma_j sigma_(j-b) sigma_b, sigma_n = (-1)^floor(n/2), r_j = 2 sigma_j tau_j, tau_j = (-1)^floor((j-1)/2),
q_j = qs j 1 (j odd), qc j 1 (j even).  Rules: d/dx Ht_K = sK K 2 pi Ht_(K+1), d/dx qc a b = -2 pi qs (a+1) b,
d/dx qs a b = 2 pi qc (a+1) b.  The script checks every step symbolically (sympy) before writing.  The kappa identities
(Z -> inf) have the same coefficients with right-hand side 1/4 (j = 0) and 0 (j >= 1).

The pointwise identity fayPt_0_0 and the identity fayL_0_0 are written with tools/gen_fay_point.py and tools/gen_fay_lam.py.

usage: python3 tools/gen_dfay.py  (from the repository root; needs sympy)
"""
import os
import sys
from math import comb

import sympy as sp

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen_fay_point  # noqa: E402
import gen_fay_lam  # noqa: E402

OUT = 'Tower/C6/DFay.lean'
JMAX = 5


def sigma(n):
    return (-1) ** (n // 2)


def sK(K):
    return -1 if K % 2 == 0 else 1


def stage(j):
    """(coefficients c_(j,b) for b = 0..j, r_j, kind of q_j); stage 0: ([1], None, None)"""
    if j == 0:
        return [1], None, None
    cs = [comb(j, b) * sigma(j) * sigma(j - b) * sigma(b) for b in range(j + 1)]
    tau = (-1) ** ((j - 1) // 2)
    return cs, 2 * sigma(j) * tau, ('s' if j % 2 == 1 else 'c')


# ---------- symbolic check of the stage algebra ----------
_H = {}
_Q = {}


def Hs(K, p):
    if (K, p) not in _H:
        _H[(K, p)] = sp.Symbol('H_%d_%s' % (K, p))
    return _H[(K, p)]


def Qs(kind, a, p):
    if (kind, a, p) not in _Q:
        _Q[(kind, a, p)] = sp.Symbol('Q%s_%d_%s' % (kind, a, p))
    return _Q[(kind, a, p)]


def E_sym(j):
    cs, r, kind = stage(j)
    e = Hs(1, '1') * Hs(j + 1, '2') - sum(c * Hs(j - b + 1, '12') * Hs(b + 1, '2') for b, c in enumerate(cs)) \
        - Hs(j + 1, '12') * Hs(1, '1')
    if j == 0:
        e -= sp.Rational(1, 4) - 2 * (Qs('c', 0, '12') + Qs('c', 0, '2') + Qs('c', 0, '1'))
    else:
        e -= r * (Qs(kind, j, '12') + Qs(kind, j, '2'))
    return sp.expand(e)


def D_sym(e):
    """(1/(2 pi)) d/dx2; x1 fixed"""
    out = 0
    for (K, p), s in list(_H.items()):
        if p in ('2', '12'):
            out += sp.diff(e, s) * sK(K) * Hs(K + 1, p)
    for (kind, a, p), s in list(_Q.items()):
        if p in ('2', '12'):
            out += sp.diff(e, s) * (-Qs('s', a + 1, p) if kind == 'c' else Qs('c', a + 1, p))
    return sp.expand(out)


def mu(j):
    """the sign with D(E_(j-1)) = mu_j E_j"""
    d = D_sym(E_sym(j - 1))
    e = E_sym(j)
    for m in (1, -1):
        if sp.expand(d - m * e) == 0:
            return m
    raise AssertionError('stage %d does not follow from stage %d' % (j, j - 1))


def kappa_check():
    """the stage identities have the right sign pattern: c_(j,b) = +-C(j,b) and r_j = +-2"""
    for j in range(1, JMAX + 1):
        cs, r, _ = stage(j)
        assert [abs(c) for c in cs] == [comb(j, b) for b in range(j + 1)] and abs(r) == 2


# ---------- Lean text ----------
def num(c):
    return str(c) if c >= 0 else '(%d)' % c


def numR(c):
    return '(%d : ℝ)' % c


def pt(p, var):
    return {'1': 'x1', '2': var, '12': '(x1 + %s)' % var}[p]


def lhs_text(j, f, var):
    """Ht1(x1) F_(j+1)(var) - (sum) - F_(j+1)(x12) Ht1(x1); f = 'Ht' or 'kap'"""
    cs, _, _ = stage(j)
    arg = (lambda K, p: '%s %d %s Z' % (f, K, pt(p, var))) if f == 'Ht' else (lambda K, p: '%s %d %s' % (f, K, pt(p, var)))
    s = '%s * %s' % (arg(1, '1'), arg(j + 1, '2'))
    s += '\n      - (%s)' % ' + '.join('%s * (%s * %s)' % (num(c), arg(j - b + 1, '12'), arg(b + 1, '2')) for b, c in enumerate(cs))
    s += '\n      - %s * %s' % (arg(j + 1, '12'), arg(1, '1'))
    return s


def rhs_text(j, var):
    cs, r, kind = stage(j)
    if j == 0:
        return '1 / 4 - 2 * (qc 0 1 (x1 + %s) Z + qc 0 1 %s Z + qc 0 1 x1 Z)' % (var, var)
    return '%s * (q%s %d 1 (x1 + %s) Z + q%s %d 1 %s Z)' % (num(r), kind, j, var, kind, j, var)


SKN = {1: 'one', 2: 'two', 3: 'three', 4: 'four', 5: 'five', 6: 'six', 7: 'seven'}


def deriv_facts(j):
    """the HasDerivAt facts at x2 for the function E_j (variable y)"""
    cs, r, kind = stage(j)
    s = ''
    Ks2 = sorted(set([j + 1] + [b + 1 for b in range(j + 1)]))
    Ks12 = sorted(set([j + 1] + [j - b + 1 for b in range(j + 1)]))
    for K in Ks2:
        s += '  have dB%d : HasDerivAt (fun y => Ht %d y Z) (%s * (2 * π) * Ht %d x2 Z) x2 :=\n' % (K, K, num(sK(K)), K + 1)
        s += '    hD_Ht (by norm_num) rfl sK_%s hx2 hx2\' hZ\n' % SKN[K]
    for K in Ks12:
        s += '  have dA%d : HasDerivAt (fun y => Ht %d (x1 + y) Z) (%s * (2 * π) * Ht %d (x1 + x2) Z) x2 :=\n' % (
            K, K, num(sK(K)), K + 1)
        s += '    hD_Ht_add (by norm_num) rfl sK_%s h12\' h12 hZ\n' % SKN[K]
    if j == 0:
        kind, a = 'c', 0
    else:
        a = j
    if kind == 'c':
        s += '  have dq2 : HasDerivAt (fun y => qc %d 1 y Z) (-(2 * π) * qs %d 1 x2 Z) x2 := hD_qc rfl 1 hZ x2\n' % (a, a + 1)
        s += '  have dq12 : HasDerivAt (fun y => qc %d 1 (x1 + y) Z) (-(2 * π) * qs %d 1 (x1 + x2) Z) x2 :=\n' % (a, a + 1)
        s += '    hD_qc_add rfl 1 hZ x1 x2\n'
    else:
        s += '  have dq2 : HasDerivAt (fun y => qs %d 1 y Z) (2 * π * qc %d 1 x2 Z) x2 := hD_qs rfl 1 hZ x2\n' % (a, a + 1)
        s += '  have dq12 : HasDerivAt (fun y => qs %d 1 (x1 + y) Z) (2 * π * qc %d 1 (x1 + x2) Z) x2 :=\n' % (a, a + 1)
        s += '    hD_qs_add rfl 1 hZ x1 x2\n'
    return s


def combinator(j):
    cs, r, kind = stage(j)
    t1 = '(dB%d.const_mul (Ht 1 x1 Z))' % (j + 1)
    terms = ['((dA%d.fun_mul dB%d).const_mul %s)' % (j - b + 1, b + 1, numR(c)) for b, c in enumerate(cs)]
    S = terms[0]
    for t in terms[1:]:
        S = '(%s.fun_add\n      %s)' % (S, t)
    t3 = '(dA%d.mul_const (Ht 1 x1 Z))' % (j + 1)
    if j == 0:
        R = '((hasDerivAt_const x2 (1 / 4 : ℝ)).fun_sub (((dq12.fun_add dq2).fun_add (hasDerivAt_const x2 (qc 0 1 x1 Z))).const_mul (2 : ℝ)))'
    else:
        R = '((dq12.fun_add dq2).const_mul %s)' % numR(r)
    return '(((%s.fun_sub\n      %s).fun_sub\n      %s).fun_sub\n      %s)' % (t1, S, t3, R)


HYP = '{x1 x2 Z : ℝ} (hx1 : 0 < x1) (hx2 : 0 < x2) (h12 : x1 + x2 < 1) (hZ : 0 < Z)'


def stage_theorem(j):
    s = '/-- **dFAY_(0,%d)**: the stage %d identity (`(1/(2π)) ∂/∂x₂` of stage %d, sign %d). -/\n' % (j, j, j - 1, mu(j))
    s += 'theorem dfay_%d %s :\n' % (j, HYP)
    s += '    %s\n      = %s := by\n' % (lhs_text(j, 'Ht', 'x2'), rhs_text(j, 'x2'))
    s += '  have hx2\' : x2 < 1 := by linarith\n'
    s += '  have h12\' : 0 < x1 + x2 := by linarith\n'
    s += deriv_facts(j - 1)
    s += '  have hF := %s\n' % combinator(j - 1)
    s += '  have hu := deriv_zero_of_eq (a := 0) (b := 1 - x1) hx2 (by linarith) hF (fun y hy0 hy1 => by\n'
    s += '    linear_combination dfay_%d hx1 hy0 (by linarith) hZ)\n' % (j - 1)
    s += '  have h2 : (2 * π) * ((%s)\n      - (%s)) = 0 := by\n' % (lhs_text(j, 'Ht', 'x2').replace('\n', '\n  '), rhs_text(j, 'x2'))
    s += '    linear_combination %s * hu\n' % num(mu(j))
    s += "  have h3 := (mul_eq_zero.mp h2).resolve_left Real.two_pi_pos.ne'\n"
    s += '  linear_combination h3\n'
    return s


def kappa_theorem(j):
    cs, r, kind = stage(j)
    s = '/-- The kappa identity of stage %d (`Z → ∞` in `dfay_%d`). -/\n' % (j, j)
    s += 'theorem dfayK_%d {x1 x2 : ℝ} (hx1 : 0 < x1) (hx2 : 0 < x2) (h12 : x1 + x2 < 1) :\n' % j
    s += '    %s\n      = %s := by\n' % (lhs_text(j, 'kap', 'x2'), '1 / 4' if j == 0 else '0')
    Ks2 = sorted(set([j + 1] + [b + 1 for b in range(j + 1)]))
    Ks12 = sorted(set([j + 1] + [j - b + 1 for b in range(j + 1)]))
    for K in Ks2:
        s += '  have tB%d : Tendsto (fun Z => Ht %d x2 Z) atTop (𝓝 (kap %d x2)) := tendsto_Ht %d x2\n' % (K, K, K, K - 1)
    for K in Ks12:
        s += '  have tA%d : Tendsto (fun Z => Ht %d (x1 + x2) Z) atTop (𝓝 (kap %d (x1 + x2))) := tendsto_Ht %d (x1 + x2)\n' % (
            K, K, K, K - 1)
    if True:
        s += '  have tC1 : Tendsto (fun Z => Ht 1 x1 Z) atTop (𝓝 (kap 1 x1)) := tendsto_Ht 0 x1\n'
    terms = ['((tA%d.mul tB%d).const_mul %s)' % (j - b + 1, b + 1, numR(c)) for b, c in enumerate(cs)]
    S = terms[0]
    for t in terms[1:]:
        S = '(%s.add\n      %s)' % (S, t)
    s += '  have hL := ((tC1.mul tB%d).sub\n      %s).sub (tA%d.mul tC1)\n' % (j + 1, S, j + 1)
    s += '  have hR : Tendsto (fun Z => %s) atTop (𝓝 %s) := by\n' % (
        lhs_text(j, 'Ht', 'x2').replace('\n', '\n    '), '(1 / 4 : ℝ)' if j == 0 else '(0 : ℝ)')
    if j == 0:
        s += '    have hq := (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 / 4 : ℝ)) atTop (𝓝 (1 / 4))).sub\n'
        s += '      ((((tendsto_qc 0 1 (x1 + x2)).add (tendsto_qc 0 1 x2)).add (tendsto_qc 0 1 x1)).const_mul (2 : ℝ))\n'
        s += '    have e : (1 / 4 : ℝ) - 2 * (0 + 0 + 0) = 1 / 4 := by norm_num\n'
    else:
        s += '    have hq := ((tendsto_q%s %d 1 (x1 + x2)).add (tendsto_q%s %d 1 x2)).const_mul %s\n' % (kind, j, kind, j, numR(r))
        s += '    have e : %s * (0 + 0) = 0 := by norm_num\n' % numR(r)
    s += '    rw [e] at hq\n'
    s += '    refine hq.congr\' ?_\n'
    s += '    filter_upwards [eventually_gt_atTop 0] with Z hZ\n'
    s += '    exact (dfay_%d hx1 hx2 h12 hZ).symm\n' % j
    s += '  exact tendsto_nhds_unique hL hR\n'
    return s


HEADER = '''import Mathlib
import Tower.C6.QTsplit0

/-!
# The Gram rung, step 13 (part 1): `FAY_{0,0}` and its derivatives `dFAY_{0,j}` in the H-frame

Written by `tools/gen_dfay.py`.  `fayPt_0_0`, `fayL_0_0`: Fay's identity of weight 2 (pair `(0, 0)`), pointwise and for the
limits `LamC` (as `tools/gen_fay_point.py`, `tools/gen_fay_lam.py` write the other pairs).  With `LamC 1 = i H̃₁`,
`LamC 2 = -lE 2`, `lE 2 = 1/12 - 2 qc 0 1` it becomes, for `x₁₂ = x₁ + x₂`, `0 < x₁, x₂`, `x₁₂ < 1`, `Z > 0`,

`dfay_0`: `H̃₁(x₁) H̃₁(x₂) - H̃₁(x₁₂) H̃₁(x₂) - H̃₁(x₁₂) H̃₁(x₁) = 1/4 - 2 (qc₀₁(x₁₂) + qc₀₁(x₂) + qc₀₁(x₁))`,

and `dfay_j` (`j = 1, …, 5`) is `(1/(2π)) ∂/∂x₂` of `dfay_{j-1}` (up to a sign):

`H̃₁(x₁) H̃_{j+1}(x₂) - Σ_b c_{j,b} H̃_{j-b+1}(x₁₂) H̃_{b+1}(x₂) - H̃_{j+1}(x₁₂) H̃₁(x₁) = r_j (q_j(x₁₂) + q_j(x₂))`,

`c_{j,b} = C(j,b) σ_j σ_{j-b} σ_b`, `σ_n = (-1)^⌊n/2⌋`, `r_j = ±2`, `q_j = qs j 1` (`j` odd), `qc j 1` (`j` even); for odd `j` all
`c_{j,b} = C(j,b)` and `r_j = 2`: these are the identities `dFAY_{0,3}`, `dFAY_{0,5}` of the matching.  Each step: both sides agree on
an open interval in `x₂`, so their derivatives agree (`deriv_zero_of_eq`).  `dfayK_j`: the same identities for `κ`
(`Z → ∞`: `H̃_K → κ_K`, `qc, qs → 0`), with right-hand side `1/4` (`j = 0`) and `0` (`j ≥ 1`).
-/

namespace Tower.C6

open Real Filter Topology

'''

HELPERS = '''theorem sK_one : sK 1 = 1 := sK_of_odd (by decide)

theorem sK_two : sK 2 = -1 := sK_of_even (by decide)

theorem sK_three : sK 3 = 1 := sK_of_odd (by decide)

theorem sK_four : sK 4 = -1 := sK_of_even (by decide)

theorem sK_five : sK 5 = 1 := sK_of_odd (by decide)

theorem sK_six : sK 6 = -1 := sK_of_even (by decide)

/-- `H̃₁ = -(lO 1 - cot(πx)/2)`. -/
theorem Ht_one_eq (x Z : ℝ) : Ht 1 x Z = -(lO 1 x Z - Real.cot (π * x) / 2) := by
  have h1 : Hq 1 x Z = qs 0 0 x Z := Hq_of_odd (by decide) x Z
  have h2 : ls 1 x Z = qs 0 0 x Z := ls_eq_qs 1 x Z
  unfold Ht lO
  rw [h1, h2, kap_one]
  ring

/-- `lE 2 = 1/12 - 2 qc 0 1`. -/
theorem lE_two_eq (x Z : ℝ) : lE 2 x Z = 1 / 12 - 2 * qc 0 1 x Z := by
  have h : lc 2 x Z = qc 0 1 x Z := lc_eq_qc 2 x Z
  unfold lE
  rw [h, bernoulli_two]
  push_cast
  ring

theorem negI_mul (a b : ℂ) : (-Complex.I * a) * (-Complex.I * b) = -(a * b) := by
  rw [show (-Complex.I * a) * (-Complex.I * b) = Complex.I ^ 2 * (a * b) by ring, Complex.I_sq]
  ring

/-- `∂ₓ H̃_K` with clean numerals. -/
theorem hD_Ht {K K' : ℕ} (hK : 1 ≤ K) (hK' : K' = K + 1) {s : ℝ} (hs : sK K = s) {x Z : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hZ : 0 < Z) : HasDerivAt (fun y => Ht K y Z) (s * (2 * π) * Ht K' x Z) x := by
  obtain ⟨j, rfl⟩ : ∃ j, K = j + 1 := ⟨K - 1, by omega⟩
  subst hK' hs
  exact hasDerivAt_Ht j hx0 hx1 hZ

theorem hD_Ht_add {K K' : ℕ} (hK : 1 ≤ K) (hK' : K' = K + 1) {s : ℝ} (hs : sK K = s) {x1 x Z : ℝ} (hx0 : 0 < x1 + x)
    (hx1 : x1 + x < 1) (hZ : 0 < Z) : HasDerivAt (fun y => Ht K (x1 + y) Z) (s * (2 * π) * Ht K' (x1 + x) Z) x :=
  (hD_Ht hK hK' hs hx0 hx1 hZ).comp_const_add x1 x

theorem hD_qc {a a' : ℕ} (ha : a' = a + 1) (b : ℕ) {Z : ℝ} (hZ : 0 < Z) (x : ℝ) :
    HasDerivAt (fun y => qc a b y Z) (-(2 * π) * qs a' b x Z) x := by
  subst ha
  exact hasDerivAt_qc_x a b hZ x

theorem hD_qs {a a' : ℕ} (ha : a' = a + 1) (b : ℕ) {Z : ℝ} (hZ : 0 < Z) (x : ℝ) :
    HasDerivAt (fun y => qs a b y Z) (2 * π * qc a' b x Z) x := by
  subst ha
  exact hasDerivAt_qs_x a b hZ x

theorem hD_qc_add {a a' : ℕ} (ha : a' = a + 1) (b : ℕ) {Z : ℝ} (hZ : 0 < Z) (x1 x : ℝ) :
    HasDerivAt (fun y => qc a b (x1 + y) Z) (-(2 * π) * qs a' b (x1 + x) Z) x :=
  (hD_qc ha b hZ (x1 + x)).comp_const_add x1 x

theorem hD_qs_add {a a' : ℕ} (ha : a' = a + 1) (b : ℕ) {Z : ℝ} (hZ : 0 < Z) (x1 x : ℝ) :
    HasDerivAt (fun y => qs a b (x1 + y) Z) (2 * π * qc a' b (x1 + x) Z) x :=
  (hD_qs ha b hZ (x1 + x)).comp_const_add x1 x

/-- A function that vanishes on an open interval around `x` has derivative `0` there. -/
theorem deriv_zero_of_eq {F : ℝ → ℝ} {D x a b : ℝ} (ha : a < x) (hb : x < b) (hF : HasDerivAt F D x)
    (h0 : ∀ y, a < y → y < b → F y = 0) : D = 0 := by
  have hz : HasDerivAt F 0 x := by
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ha hb] with y hy
    exact h0 y hy.1 hy.2
  exact hF.unique hz

theorem tendsto_exp_pi : Tendsto (fun Z : ℝ => Real.exp (-(π * Z))) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop pi_pos)

/-- `qc a b x Z → 0` as `Z → ∞`. -/
theorem tendsto_qc (a b : ℕ) (x : ℝ) : Tendsto (fun Z => qc a b x Z) atTop (𝓝 0) := by
  have hb := tendsto_exp_pi.const_mul (mnS a b (1 / 2))
  rw [mul_zero] at hb
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with Z hZ
  rw [Real.norm_eq_abs]
  exact (abs_qc_le a b x (by linarith)).trans (mnS_le a b hZ)

/-- `qs a b x Z → 0` as `Z → ∞`. -/
theorem tendsto_qs (a b : ℕ) (x : ℝ) : Tendsto (fun Z => qs a b x Z) atTop (𝓝 0) := by
  have hb := tendsto_exp_pi.const_mul (mnS a b (1 / 2))
  rw [mul_zero] at hb
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with Z hZ
  rw [Real.norm_eq_abs]
  exact (abs_qs_le a b x (by linarith)).trans (mnS_le a b hZ)

/-- `H̃_K(x, Z) → κ_K(x)` as `Z → ∞`. -/
theorem tendsto_Ht (j : ℕ) (x : ℝ) : Tendsto (fun Z => Ht (j + 1) x Z) atTop (𝓝 (kap (j + 1) x)) := by
  have hb := tendsto_exp_pi.const_mul (mnS j 0 (1 / 2))
  rw [mul_zero] at hb
  have hq : Tendsto (fun Z => Hq (j + 1) x Z) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with Z hZ
    rw [Real.norm_eq_abs]
    have h := abs_Hq_large (j + 1) x hZ
    rw [Nat.add_sub_cancel] at h
    exact h
  have h := (hq.const_mul 2).add (tendsto_const_nhds : Tendsto (fun _ : ℝ => kap (j + 1) x) atTop (𝓝 (kap (j + 1) x)))
  rw [mul_zero, zero_add] at h
  exact h

'''


def fay00_text():
    t = gen_fay_point.theorem_text(0, 0)
    d = gen_fay_lam.fay_data(0, 0)
    t += '\n/-- `FAY_{0,0}` for the limits `LamC` (weight 2). -/\n'
    t += 'theorem fayL_0_0 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x1 x2 : ℝ} (hx1 : eC x1 ≠ 1) (hx2 : eC x2 ≠ 1)\n'
    t += '    (hx12 : eC (x1 + x2) ≠ 1) :\n'
    t += gen_fay_lam.statement(*d)
    t += gen_fay_lam.call(*d, 'fayPt_0_0 hq0 hq1 m n', '(Or.inl hx12)')
    return t


DFAY0 = '''/-- **FAY_(0,0) in the H-frame** (stage 0). -/
theorem dfay_0 HYP :
    LHS
      = RHS := by
  have hq0 : 0 < Real.exp (-(2 * π * Z)) := Real.exp_pos _
  have hq1 : Real.exp (-(2 * π * Z)) < 1 := exp_neg_two_pi_lt_one hZ
  have e1 : eC x1 ≠ 1 := eC_ne_one hx1 (by linarith)
  have e2 : eC x2 ≠ 1 := eC_ne_one hx2 (by linarith)
  have e12 : eC (x1 + x2) ≠ 1 := eC_ne_one (by linarith) h12
  have h := fayL_0_0 hq0 hq1 e1 e2 e12
  rw [LamC_one_eq hZ e1, LamC_one_eq hZ e2, LamC_one_eq hZ e12, LamC_two hZ, LamC_two hZ, LamC_two hZ] at h
  simp only [negI_mul] at h
  have hR : Ht 1 x1 Z * Ht 1 x2 Z - 1 * (Ht 1 (x1 + x2) Z * Ht 1 x2 Z) - Ht 1 (x1 + x2) Z * Ht 1 x1 Z
      - (lE 2 (x1 + x2) Z + lE 2 x2 Z + lE 2 x1 Z) = 0 := by
    have hc : ((Ht 1 x1 Z * Ht 1 x2 Z - 1 * (Ht 1 (x1 + x2) Z * Ht 1 x2 Z) - Ht 1 (x1 + x2) Z * Ht 1 x1 Z
        - (lE 2 (x1 + x2) Z + lE 2 x2 Z + lE 2 x1 Z) : ℝ) : ℂ) = 0 := by
      rw [Ht_one_eq x1, Ht_one_eq x2, Ht_one_eq (x1 + x2)]
      push_cast at h ⊢
      linear_combination (-1 : ℂ) * h
    exact Complex.ofReal_eq_zero.mp hc
  rw [lE_two_eq (x1 + x2), lE_two_eq x2, lE_two_eq x1] at hR
  linear_combination hR

'''


def main():
    kappa_check()
    for j in range(1, JMAX + 1):
        mu(j)
    out = HEADER + HELPERS + fay00_text() + '\n'
    out += DFAY0.replace('HYP', HYP).replace('LHS', lhs_text(0, 'Ht', 'x2')).replace('RHS', rhs_text(0, 'x2'))
    for j in range(1, JMAX + 1):
        out += stage_theorem(j) + '\n'
    for j in range(0, JMAX + 1):
        out += kappa_theorem(j) + '\n'
    out += 'end Tower.C6\n'
    open(OUT, 'w').write(out)
    print('wrote %s: %d lines, %d bytes; signs mu = %s' % (OUT, out.count('\n'), len(out.encode()),
                                                       [mu(j) for j in range(1, JMAX + 1)]))


if __name__ == '__main__':
    main()
