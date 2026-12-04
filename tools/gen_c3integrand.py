"""Generator of Tower/C6/C3Integrand.lean (wave C6-L96): the integrand of Psi^S(1/6) as Z^4 J4 + Z^6 J6.

The integrand PsiSint is the sum of the PiF / PiF0 of the definition of PsiS at t = 1/6.  It is reduced by an exact elimination over
the hypotheses listed in HYPS (each linear in one designated atom with a constant coefficient, or matched as a whole): W4x_eq, W6x_eq, the
odd letters at 1/2, H6(1/3), the even letters on the axis, Q4_axis, Q6_axis, the derivative letters, qc_one_zero, qc_zero_sig, kap_solved
and the values of kappa_1.  The normal form defines J4, J6; the multipliers give one linear_combination.
"""
import os, re, sys
from fractions import Fraction as Fr

sys.path.insert(0, os.path.dirname(__file__))
import gen_c3ring as GR
import sympy as sp

ROOT = os.path.join(os.path.dirname(__file__), '..')
OUT = os.path.join(ROOT, 'Tower', 'C6', 'C3Integrand.lean')
DS = (1, 2, 3, 6)
PTS = {1: '1 / 6', 2: '1 / 3', 3: '1 / 2'}
XS = ('1 / 6', '1 / 3', '1 / 2')

SYM = {}     # lean text -> sympy symbol
LEAN = {}    # sympy symbol -> lean text


def S(txt):
    if txt not in SYM:
        s = sp.Symbol('s%d' % len(SYM))
        SYM[txt] = s
        LEAN[s] = txt
    return SYM[txt]


Z = sp.Symbol('Z')
LEAN[Z] = 'Z'


def Ht(K, x): return S('Ht %d (%s) Z' % (K, x))
def Ht0(K): return S('Ht0 %d Z' % K)
def kap(K, x): return S('kap %d (%s)' % (K, x))
def kap0(K): return S('kap0 %d' % K)
def darg(d): return 'Z' if d == 1 else '(%d * Z)' % d
def qc(a, b, x): return S('qc %d %d (%s) Z' % (a, b, x))
def qc0(a, b, d): return S('qc %d %d 0 %s' % (a, b, darg(d)))
def QS(k, d): return S('RV6.qa (RV6.sig %d) %s' % (k, darg(d)))
def QN(k, d): return S('RV6.qa (fun n => (n : ℝ) * RV6.sig %d n) %s' % (k, darg(d)))
def LTs(nm): return S('%sR Z' % nm)


PSI = S('RV6.evA Tower.RV6.PsiS Z')
TA = S('RV6.evA TAs Z')
TB = S('RV6.evA TBs Z')


def num(txt):
    """a Lean real numeral `(c : ℝ)` or `((c : ℝ) / d)`"""
    m = re.fullmatch(r'\(\((-?\d+) : ℝ\) / (\d+)\)', txt)
    if m:
        return sp.Rational(int(m.group(1)), int(m.group(2)))
    m = re.fullmatch(r'\((-?\d+) : ℝ\)', txt)
    assert m, txt
    return sp.Integer(int(m.group(1)))


def read(path):
    return open(os.path.join(ROOT, path)).read()


def psis_terms():
    src = read('Tower/C6/ProductPart.lean')
    body = re.search(r'noncomputable def PsiS \(t : ℝ\) : ℝ :=\n(.*?)\n\n', src, re.S).group(1)
    out = []
    for line in body.split('\n'):
        line = line.strip()
        if line.startswith('+ '):
            line = line[2:]
        m = re.fullmatch(r'(\(.*?\)) \* PiT (\d) (\d) \((\d) \* t\) \((\d) \* t\) (\d)', line)
        if m:
            out.append((num(m.group(1)), 'PiT', int(m.group(2)), int(m.group(3)), int(m.group(4)), int(m.group(5)), int(m.group(6))))
            continue
        m = re.fullmatch(r'(\(.*?\)) \* PiT0 (\d) (\d) \((\d) \* t\) (\d)', line)
        assert m, line
        out.append((num(m.group(1)), 'PiT0', int(m.group(2)), int(m.group(3)), None, int(m.group(4)), int(m.group(5))))
    return out


def parse_real_poly(body):
    """a sum of `(c : ℝ) * (Ht K (x) Z * Ht K' (x') Z)` / `(c : ℝ) * (qc a b (x) Z)` / `(c : ℝ) * (Ht K (x) Z)`"""
    tot = 0
    for line in re.sub(r'\n\s*\+ ', '\n', body.strip()).split('\n'):
        line = line.strip()
        m = re.fullmatch(r'(\(.*?\)|\(\(.*?\) / \d+\)) \* \((.*)\)', line)
        assert m, line
        c = num(m.group(1))
        fac = 1
        for f in m.group(2).split(' * '):
            mm = re.fullmatch(r'Ht (\d) \((.*?)\) Z', f)
            if mm:
                fac *= Ht(int(mm.group(1)), mm.group(2))
                continue
            mm = re.fullmatch(r'qc (\d) (\d) \((.*?)\) Z', f)
            assert mm, f
            fac *= qc(int(mm.group(1)), int(mm.group(2)), mm.group(3))
        tot += c * fac
    return tot


def defbody(src, name):
    return re.search(r'noncomputable def %s \(Z : ℝ\) : ℝ :=\n(.*?)\n\n' % name, src, re.S).group(1)


# --- the integrand -----------------------------------------------------------------------------------------------------------
def integrand():
    lean_terms, expr = [], 0
    for c, kind, A, B, a, b, n in psis_terms():
        if kind == 'PiT':
            x, y = PTS[a], PTS[b]
            lean_terms.append((c, 'PiF %d %d (%s) (%s) %d Z' % (A, B, x, y, n)))
            expr += c * Z ** n * (Ht(A, x) * Ht(B, y) - kap(A, x) * kap(B, y))
        else:
            y = PTS[b]
            lean_terms.append((c, 'PiF0 %d %d (%s) %d Z' % (A, B, y, n)))
            expr += c * Z ** n * (Ht0(A) * Ht(B, y) - kap0(A) * kap(B, y))
    return lean_terms, sp.expand(expr)


# --- hypotheses: (name, lean statement or None, lean proof, lhs - rhs, mode, designated atom) ----------------------------------
def hyps():
    H = []
    red = read('Tower/C6/C3Reduce.lean')
    for n in (4, 6):
        W = parse_real_poly(defbody(red, 'W%dx' % n))
        R = parse_real_poly(defbody(red, 'R%dx' % n))
        H.append(('hW%d' % n, None, 'W%dx_eq hZ' % n, sp.expand(W - R), 'match', 'odd', 'W%dx R%dx' % (n, n)))
    for K in (1, 3, 5):
        H.append(('hh%d' % K, None, 'Ht_%d_half hZ' % K, Ht(K, '1 / 2'), 'lin', Ht(K, '1 / 2'), None))
    H.append(('hH6', 'Ht 6 (1 / 3) Z = 2 * qc 5 0 (1 / 3) Z + kap 6 (1 / 3)', 'Ht6_third_eq Z',
              Ht(6, '1 / 3') - 2 * qc(5, 0, '1 / 3') - kap(6, '1 / 3'), 'lin', Ht(6, '1 / 3'), None))
    for K, sc in ((2, 24), (4, 240)):
        for y, nm in ((Fr(1, 6), 'sixth'), (Fr(1, 3), 'third'), (Fr(1, 2), 'half')):
            x = '1 / %d' % y.denominator
            ln = '%s%s' % ('LT2' if K == 2 else 'LF4', nm)
            H.append(('hL%d%s' % (K, nm), None, '%s_eq hZ' % ln, sc * Ht(K, x) - LTs(ln), 'lin', Ht(K, x), None))
        ln = '%szero' % ('LT2' if K == 2 else 'LF4')
        H.append(('hL%dzero' % K, None, '%s_eq hZ' % ln, sc * Ht0(K) - LTs(ln), 'lin', Ht0(K), None))
    for n in (4, 6):
        D, Sc, N, terms, basis, coef, mu = GR.solve(n)
        q = sum(c * LTs(GR.ltext(*a)) * LTs(GR.ltext(*b)) for c, a, b in terms)
        rhs = 0
        for c, (nm, _) in zip(coef, basis):
            if c == 0:
                continue
            cc = int(c * N)
            if nm == 'PsiS * (TAs + TBs)':
                rhs += cc * PSI * (TA + TB)
            elif nm.startswith('theta'):
                K, d = int(nm[7]), int(nm[9])
                rhs += cc * ((-24 * d) * QN(1, d) if K == 2 else (240 * d) * QN(3, d))
            else:
                K, d = int(nm[1]), int(nm[3])
                rhs += cc * (1 + {4: 240, 6: -504}[K] * QS({4: 3, 6: 5}[K], d))
        H.append(('hQ%d' % n, None, 'Q%d_axis hZ' % n, sp.expand(N * q - rhs), 'match', 'LT', 'Q%dR' % n))
    # derivative letters
    H.append(('hq21h', None, 'qc_half 2 1 hZ', qc(2, 1, '1 / 2') - (8 * qc0(2, 1, 2) - qc0(2, 1, 1)), 'lin', qc(2, 1, '1 / 2'), None))
    H.append(('hq21s', None, 'qc_sixth 2 1 hZ',
              qc(2, 1, '1 / 6') - sp.Rational(1, 2) * (216 * qc0(2, 1, 6) - 27 * qc0(2, 1, 3) - 8 * qc0(2, 1, 2) + qc0(2, 1, 1)),
              'lin', qc(2, 1, '1 / 6'), None))
    H.append(('hq41h', None, 'qc_half 4 1 hZ', qc(4, 1, '1 / 2') - (32 * qc0(4, 1, 2) - qc0(4, 1, 1)), 'lin', qc(4, 1, '1 / 2'), None))
    H.append(('hq41t', None, 'qc_third 4 1 hZ', qc(4, 1, '1 / 3') - sp.Rational(1, 2) * (243 * qc0(4, 1, 3) - qc0(4, 1, 1)),
              'lin', qc(4, 1, '1 / 3'), None))
    H.append(('hq50t', None, 'qc_third 5 0 hZ', qc(5, 0, '1 / 3') - sp.Rational(1, 2) * (729 * qc0(5, 0, 3) - qc0(5, 0, 1)),
              'lin', qc(5, 0, '1 / 3'), None))
    for d in DS:
        pos = 'hZ' if d == 1 else '(by linarith : (0 : ℝ) < %d * Z)' % d
        H.append(('c21_%d' % d, '%s = %s' % (LEAN[qc0(2, 1, d)], LEAN[QN(1, d)]), 'qc_one_zero 1 %s' % pos,
                  qc0(2, 1, d) - QN(1, d), 'lin', qc0(2, 1, d), None))
        H.append(('c41_%d' % d, '%s = %s' % (LEAN[qc0(4, 1, d)], LEAN[QN(3, d)]), 'qc_one_zero 3 %s' % pos,
                  qc0(4, 1, d) - QN(3, d), 'lin', qc0(4, 1, d), None))
        H.append(('c50_%d' % d, None, 'qc_zero_sig 5 %s' % pos, qc0(5, 0, d) - QS(5, d), 'lin', qc0(5, 0, d), None))
    # kappa
    for x, tag in zip(XS, ('s', 't', 'h')):
        k1 = kap(1, x)
        k = {K: kap(K, x) for K in range(1, 7)}
        rel = {2: -sp.Rational(1, 4) - k1 * k1, 3: 2 * k1 * k[2], 4: 2 * k[2] * k[2] - 2 * k1 * k[3],
               5: 6 * k[2] * k[3] + 2 * k1 * k[4], 6: -6 * k[3] * k[3] + 8 * k[2] * k[4] - 2 * k1 * k[5]}
        for K in (6, 5, 4, 3, 2):
            H.append(('k%d%s' % (K, tag), None, None, k[K] - rel[K], 'lin', k[K], ('ks%s' % tag, K)))
    H.append(('kh', None, 'kap1_half', kap(1, '1 / 2'), 'lin', kap(1, '1 / 2'), None))
    H.append(('k63', None, 'kap1_sixth_three', kap(1, '1 / 6') - 3 * kap(1, '1 / 3'), 'lin', kap(1, '1 / 6'), None))
    H.append(('k3sq', None, 'kap1_third_sq', kap(1, '1 / 3') ** 2 - sp.Rational(1, 12), 'quad', kap(1, '1 / 3'), None))
    H.append(('k02', None, 'kap0_two', kap0(2) + sp.Rational(1, 12), 'lin', kap0(2), None))
    H.append(('k04', None, 'kap0_four', kap0(4) - sp.Rational(1, 120), 'lin', kap0(4), None))
    return H


def reduce_all(E, H):
    mu = {}
    E = sp.expand(E)
    for name, st, pf, h, mode, v, extra in H:
        if mode == 'lin':
            ch = sp.Poly(h, v).coeff_monomial(v)
            assert sp.Poly(h, v).degree() == 1 and ch.free_symbols == set(), (name, ch)
            while True:
                pe = sp.Poly(E, v)
                if pe.degree() <= 0:
                    break
                deg = pe.degree()
                lc = pe.coeff_monomial(v ** deg)
                m = sp.expand(lc * v ** (deg - 1) / ch)
                mu[name] = sp.expand(mu.get(name, 0) + m)
                E = sp.expand(E - m * h)
        elif mode == 'quad':
            while True:
                pe = sp.Poly(E, v)
                if pe.degree() <= 1:
                    break
                deg = pe.degree()
                lc = pe.coeff_monomial(v ** deg)
                m = sp.expand(lc * v ** (deg - 2))
                mu[name] = sp.expand(mu.get(name, 0) + m)
                E = sp.expand(E - m * h)
        else:   # match: the hypothesis polynomial, times a polynomial in Z
            hp = sp.Poly(h, *sorted(h.free_symbols, key=str))
            def good(mon):
                gs = [LEAN[g] for g, k in zip(hp.gens, mon) if k]
                if v == 'odd':
                    return any(re.match(r'Ht [135] ', t) for t in gs)
                return any(t.endswith('R Z') for t in gs)
            mon, ch = [t for t in hp.terms() if good(t[0])][0]
            mon_expr = sp.Mul(*[g ** k for g, k in zip(hp.gens, mon)])
            pe = sp.Poly(E, *hp.gens)
            ce = pe.coeff_monomial(mon_expr)
            m = sp.expand(ce / ch)
            assert m.free_symbols <= {Z}, (name, m)
            mu[name] = m
            E = sp.expand(E - m * h)
    return E, mu


def lean_poly(e):
    e = sp.expand(e)
    if e == 0:
        return '0'
    gens = sorted(e.free_symbols, key=str)
    pol = sp.Poly(e, *gens)
    out = []
    for mon, c in pol.terms():
        c = sp.Rational(c)
        cs = '(%d : ℝ)' % c.p if c.q == 1 else '((%d : ℝ) / %d)' % (c.p, c.q)
        fs = []
        for g, k in zip(gens, mon):
            t = LEAN[g]
            t = t if g == Z else '(%s)' % t
            fs += [t] * k if g != Z or k <= 1 else ['%s ^ %d' % (t, k)]
        out.append(' * '.join([cs] + fs))
    return ' + '.join(out)


HEAD = r'''import Mathlib
import Tower.C6.C3Axis
import Tower.C6.WordClosed

/-!
# The Gram rung, C3 step 5b: the integrand of `Ψ^S(1/6)`

Written by `tools/gen_c3integrand.py`.  `PsiSint Z` is the integrand of `Ψ^S(1/6)` (the `PiF`, `PiF0` of the definition of `PsiS`
at the points `1/6, 1/3, 1/2`).  **`psiS_integrand`**: for `Z > 0`, `PsiSint Z = Z⁴ J4 Z + Z⁶ J6 Z`, where `J4` is a combination of
`Σ σ₃(n) e^{-2πndZ}` and `Σ n σ₁(n) e^{-2πndZ}` and `J6` of `Ψ^W (T_A + T_B)`, `Σ σ₅(n) e^{-2πndZ}` and `Σ n σ₃(n) e^{-2πndZ}` (`d ∣ 6`).

The odd letters leave through `W4x_eq`, `W6x_eq` (and vanish at `1/2`); the even letters are Eisenstein series (`LT2sixth_eq`, …);
their products are `Q4_axis`, `Q6_axis`; the derivative letters `qc_{a,1}(x)` and `H̃₆(1/3)` reduce to `x = 0` by the distribution
relation, and `qc_{k+1,1}(0, Z) = Σ n σ_k(n) e^{-2πnZ}` (**`qc_one_zero`**, by uniqueness of derivatives).  The constants `Σ d κκ`
cancel: `κ_K` is a polynomial in `κ₁` (`kap_solved`), `κ₁(1/2) = 0`, `κ₁(1/6) = 3 κ₁(1/3)`, `κ₁(1/3)² = 1/12`.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

/-! ## `qc_{k+1,1}` at `x = 0` -/

theorem qc_swap_zero (a b : ℕ) (Z : ℝ) : qc a b 0 Z = qc b a 0 Z := by
  unfold qc
  rw [← (Equiv.prodComm ℕ ℕ).tsum_eq]
  refine tsum_congr (fun p => ?_)
  have he : ew Z ((Equiv.prodComm ℕ ℕ) p) = ew Z p := by
    unfold ew
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    congr 1
    ring
  rw [he]
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, mul_zero, Real.cos_zero]
  ring

theorem dC_zero_eq (k : ℕ) (y : ℝ) : dC (k + 1) 0 y = 2 * π * qc 1 (k + 1) 0 y := by
  unfold dC qc
  rw [← tsum_mul_left]
  refine tsum_congr (fun p => ?_)
  simp only [mul_zero, Real.cos_zero, pow_one]
  ring

theorem lc_zero_eq (k : ℕ) {y : ℝ} (hy : 0 < y) : lc (k + 1) 0 y = RV6.qa (RV6.sig k) y := by
  rw [← tsum_sig_eq_lc k hy, RV6.qa_eq_shift (RV6.sig_zero k) (RV6.summable_qa (RV6.sig_abs_le k) hy)]

/-- **`qc_{k+1,1}(0, y) = Σ n σ_k(n) e^{-2πny}`.** -/
theorem qc_one_zero (k : ℕ) {y : ℝ} (hy : 0 < y) :
    qc (k + 1) 1 0 y = RV6.qa (fun n => (n : ℝ) * RV6.sig k n) y := by
  have h1 : HasDerivAt (fun y => lc (k + 1) 0 y) (-dC (k + 1) 0 y) y := hasDerivAt_lc_y k 0 hy
  have h2 : HasDerivAt (RV6.qa (RV6.sig k)) (-(2 * π) * RV6.qa (fun n => (n : ℝ) * RV6.sig k n) y) y :=
    RV6.hasDerivAt_qa (RV6.sig_abs_le k) hy
  have heq : (fun y => lc (k + 1) 0 y) =ᶠ[𝓝 y] RV6.qa (RV6.sig k) :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds hy) (fun z hz => lc_zero_eq k hz)
  have h3 := (h1.congr_of_eventuallyEq heq.symm).unique h2
  rw [dC_zero_eq, qc_swap_zero] at h3
  have hpi : (0 : ℝ) < 2 * π := by positivity
  exact mul_left_cancel₀ hpi.ne' (by linarith [h3])

/-! ## `κ₁` -/

theorem kap1_half : kap 1 (1 / 2) = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp kap1_half_sq

theorem kap1_sixth_three : kap 1 (1 / 6) = 3 * kap 1 (1 / 3) := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  have hv6 : kap 1 (1 / 6) = Real.sqrt 3 / 2 := by
    rw [kap_one, show π * (1 / 6) = π / 6 by ring, Real.cot_eq_cos_div_sin, Real.cos_pi_div_six, Real.sin_pi_div_six]
    ring
  have hv3 : kap 1 (1 / 3) * (2 * Real.sqrt 3) = 1 := by
    rw [kap_one, show π * (1 / 3) = π / 3 by ring, Real.cot_eq_cos_div_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]
    first | (field_simp; done) | (field_simp; ring)
  rw [hv6]
  linear_combination (-(Real.sqrt 3 / 2)) * hv3 + kap 1 (1 / 3) * h3

/-! ## The letters on the axis -/

theorem Ht6_third_eq (Z : ℝ) : Ht 6 (1 / 3) Z = 2 * qc 5 0 (1 / 3) Z + kap 6 (1 / 3) := by
  have hq : Hq 6 (1 / 3) Z = qc 5 0 (1 / 3) Z := Hq_of_even ⟨3, rfl⟩ _ _
  unfold Ht
  rw [hq]

'''

LETTER_TMPL = '''theorem {nm}_eq {{Z : ℝ}} (hZ : 0 < Z) : {sc} * {ht} = {nm}R Z := by
  have hq : {hq}
{haves}  unfold Ht{ht0} {nm}R
  rw [{rws}]
  ring

'''


def letter_lemmas():
    s = ''
    names = []
    for K, sc, tab in ((2, 24, GR.L2), (4, 240, GR.L4)):
        a = K - 1
        ev = '⟨%d, rfl⟩' % (K // 2)
        for y in tab:
            nm = GR.ltext(K, y)
            if y == 0:
                ht = 'Ht0 %d Z' % K
                hq = 'Hq %d 0 Z = qc %d 0 0 Z := Hq_of_even %s _ _' % (K, a, ev)
                haves = '  have e1 := qc_zero_sig %d hZ\n' % a
                rws = 'hq, e1, %s' % ('kap0_two' if K == 2 else 'kap0_four')
                s += LETTER_TMPL.format(nm=nm, sc=sc, ht=ht, hq=hq, haves=haves, ht0='0', rws=rws)
            else:
                x = '1 / %d' % y.denominator
                ht = 'Ht %d (%s) Z' % (K, x)
                hq = 'Hq %d (%s) Z = qc %d 0 (%s) Z := Hq_of_even %s _ _' % (K, x, a, x, ev)
                dist = {2: 'qc_half', 3: 'qc_third', 6: 'qc_sixth'}[y.denominator]
                ds = {2: (1, 2), 3: (1, 3), 6: (1, 2, 3, 6)}[y.denominator]
                haves = '  have hd := %s %d 0 hZ\n' % (dist, a)
                rw_e = []
                for d in ds:
                    if d == 1:
                        haves += '  have e1 := qc_zero_sig %d hZ\n' % a
                    else:
                        haves += '  have e%d := qc_zero_sig %d (by linarith : (0 : ℝ) < %d * Z)\n' % (d, a, d)
                    rw_e.append('e%d' % d)
                kname = 'kap%d_%s' % (K, {6: 'sixth', 3: 'third', 2: 'half'}[y.denominator])
                rws = ', '.join(['hq', 'hd'] + rw_e[::-1] + [kname])
                s += LETTER_TMPL.format(nm=nm, sc=sc, ht=ht, hq=hq, haves=haves, ht0='', rws=rws)
            names.append('%s_eq' % nm)
    return s, names


def main():
    lean_terms, P = integrand()
    H = hyps()
    E, mu = reduce_all(P, H)
    # the normal form: Z^4 J4 + Z^6 J6, no constants
    pe = sp.Poly(E, Z)
    J = {}
    for (k,), c in pe.terms():
        J[k] = sp.expand(c)
    assert set(J) <= {4, 6}, J.keys()
    for k in J:
        cst = sp.Poly(J[k], *sorted(J[k].free_symbols, key=str)).coeff_monomial(1) if J[k].free_symbols else J[k]
        assert cst == 0, ('constant', k, cst)
        allowed = {QS(3, d) for d in DS} | {QN(1, d) for d in DS} if k == 4 else \
            {QS(5, d) for d in DS} | {QN(3, d) for d in DS} | {PSI, TA, TB}
        assert J[k].free_symbols <= allowed, (k, J[k].free_symbols - allowed)
    out = HEAD
    ls, lnames = letter_lemmas()
    out += ls
    names = ['qc_swap_zero', 'dC_zero_eq', 'lc_zero_eq', 'qc_one_zero', 'kap1_half', 'kap1_sixth_three', 'Ht6_third_eq'] + lnames
    # definitions
    out += '/-! ## The integrand -/\n\n/-- The integrand of `Ψ^S(1/6)`: `Ψ^S(1/6) = Σ_q d_q ∫ PiF/PiF0 = ∫ PsiSint`. -/\n'
    out += 'noncomputable def PsiSint (Z : ℝ) : ℝ :=\n  ' + '\n    + '.join(
        '%s * %s' % (('(%d : ℝ)' % c.p) if c.q == 1 else ('((%d : ℝ) / %d)' % (c.p, c.q)), t) for c, t in lean_terms) + '\n\n'
    f66 = PSI * (TA + TB)
    for k in (4, 6):
        e = J[k]
        if k == 6:
            # write Psi^W (T_A + T_B) as one factor
            g = sp.Poly(e, PSI, TA, TB).coeff_monomial(PSI * TA)
            assert sp.expand(sp.Poly(e, PSI, TA, TB).coeff_monomial(PSI * TB) - g) == 0
            rest = sp.expand(e - g * f66)
            txt = '%s * (RV6.evA Tower.RV6.PsiS Z * (RV6.evA TAs Z + RV6.evA TBs Z)) + %s' % (
                ('(%d : ℝ)' % sp.Rational(g).p) if sp.Rational(g).q == 1 else '((%d : ℝ) / %d)' % (sp.Rational(g).p, sp.Rational(g).q),
                lean_poly(rest))
        else:
            txt = lean_poly(e)
        out += '/-- The weight-%d part of the integrand, divided by `Z^%d`. -/\nnoncomputable def J%d (Z : ℝ) : ℝ :=\n  %s\n\n' % (k, k, k, txt)
    names += ['PsiSint', 'J4', 'J6', 'psiS_integrand']
    # the main theorem
    pf = 'set_option maxHeartbeats 8000000 in\n'
    pf += '/-- **The integrand of `Ψ^S(1/6)`**: `PsiSint Z = Z⁴ J4 Z + Z⁶ J6 Z`. -/\n'
    pf += 'theorem psiS_integrand {Z : ℝ} (hZ : 0 < Z) : PsiSint Z = Z ^ 4 * J4 Z + Z ^ 6 * J6 Z := by\n'
    for tag, x in (('s', '1 / 6'), ('t', '1 / 3'), ('h', '1 / 2')):
        pf += '  obtain ⟨k2%s, k3%s, k4%s, k5%s, k6%s⟩ := kap_solved (a := (%s)) (by norm_num) (by norm_num)\n' % ((tag,) * 5 + (x,))
    for name, st, prf, h, mode, v, extra in H:
        if prf is None:
            continue
        if st is None:
            pf += '  have %s := %s\n' % (name, prf)
        else:
            pf += '  have %s : %s := %s\n' % (name, st, prf)
        if extra and isinstance(extra, str):
            pf += '  unfold %s at %s\n' % (extra, name)
    pf += '  unfold PsiSint PiF PiF0 J4 J6\n'
    parts = []
    for name, st, prf, h, mode, v, extra in H:
        if name not in mu or mu[name] == 0:
            continue
        parts.append('(%s) * %s' % (lean_poly(mu[name]), name))
    pf += '  linear_combination %s\n\n' % '\n    + '.join(parts)
    out += pf + 'end Tower.C6\n'
    with open(OUT, 'w') as fh:
        fh.write(out)
    print('\n'.join(names))
    return J, mu, H, P


if __name__ == '__main__':
    main()
