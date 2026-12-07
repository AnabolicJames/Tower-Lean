"""Generator of Tower/C6/C3Mellin.lean (wave C6-L97): the Mellin transforms of the integrand; Psi~_H(1/6) in closed form (C3).

Psi^S(1/6) = ∫ PsiSint (52 integrable terms), PsiSint = Z^4 J4 + Z^6 J6 (C3Integrand), and every atom of J4, J6 has an explicit Mellin
transform: Σσ_k(n)e^{-2πndZ} and Σnσ_k(n)e^{-2πndZ} through qc at x = 0 and a change of variables, Ψ^W(T_A + T_B) through Λ7.
"""
import os, re, sys, io, contextlib
from math import factorial

sys.path.insert(0, os.path.dirname(__file__))
import sympy as sp
with contextlib.redirect_stdout(io.StringIO()):
    import gen_c3integrand as G

ROOT = os.path.join(os.path.dirname(__file__), '..')
OUT = os.path.join(ROOT, 'Tower', 'C6', 'C3Mellin.lean')
DS = (1, 2, 3, 6)


def rnum(c):
    c = sp.Rational(c)
    return '(%d : ℝ)' % c.p if c.q == 1 else '((%d : ℝ) / %d)' % (c.p, c.q)


HEAD = r'''import Mathlib
import Tower.C6.C3Integrand
import Tower.C6.BoundD7
import Tower.C6.MstarLevel1
import Tower.C6.RhoClosed

/-!
# The Gram rung, C3 step 6: the Mellin transforms; `Ψ̃_H(1/6)` in closed form

Written by `tools/gen_c3mellin.py`.  `Ψ^S(1/6) = ∫₀^∞ PsiSint` (**`psiS_sixth_integral`**, the 52 terms are integrable), and
`PsiSint = Z⁴ J4 + Z⁶ J6` (`psiS_integrand`).  The atoms of `J4`, `J6` have explicit Mellin transforms: by the change of variables
`Z ↦ dZ` and `mellin_qc` at `x = 0`, `∫ Z^n Σ σ_k(m) e^{-2πmdZ} = d^{-(n+1)} n!/(2π)^{n+1} ζ(n+1) ζ(n+1-k)` (**`mellin_qaS`**) and
`∫ Z^n Σ m σ_k(m) e^{-2πmdZ} = d^{-(n+1)} n!/(2π)^{n+1} ζ(n) ζ(n-k)` (**`mellin_qaN`**); these integrands are integrable because their
integrals are positive (`integral_undef`).  On the axis `Ψ^W (T_A + T_B) = Σ c66(n) e^{-2πnZ}` (`evA_f66`), whose transform is `Λ7`
(**`mellin_f66`**).  Hence **`psiH_sixth`** (C3):
`Ψ̃_H(1/6) = (27648/(7π²)) Λ(f,7) - (19688/105) ζ(3)/π³ + 48 ζ(5)/π⁵ - (436/7) ζ(7)/π⁷`.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

/-! ## Linearity on `(0, ∞)` -/

theorem integrableOn_cmul {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0)) (c : ℝ) :
    IntegrableOn (fun Z => c * g Z) (Ioi 0) :=
  Integrable.const_mul hg c

theorem integrableOn_add_cmul {f g : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) (hg : IntegrableOn g (Ioi 0)) (c : ℝ) :
    IntegrableOn (fun Z => f Z + c * g Z) (Ioi 0) :=
  Integrable.add hf (Integrable.const_mul hg c)

theorem integral_cmul_Ioi (g : ℝ → ℝ) (c : ℝ) :
    ∫ Z in Ioi (0 : ℝ), c * g Z = c * ∫ Z in Ioi (0 : ℝ), g Z :=
  integral_const_mul c _

theorem integral_add_cmul {f g : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) (hg : IntegrableOn g (Ioi 0)) (c : ℝ) :
    ∫ Z in Ioi (0 : ℝ), (f Z + c * g Z) = (∫ Z in Ioi (0 : ℝ), f Z) + c * ∫ Z in Ioi (0 : ℝ), g Z := by
  rw [integral_add hf (Integrable.const_mul hg c), integral_const_mul]

theorem zr_pos {s : ℕ} (hs : 2 ≤ s) : 0 < zr s := by
  unfold zr
  exact Summable.tsum_pos (summable_one_div_succ_pow hs) (fun m => by positivity) 0 (by positivity)

/-! ## The Mellin transforms of the atoms -/

/-- `∫ Z^n qc_{a,b}(0, dZ) = d^{-(n+1)} n!/(2π)^{n+1} ζ(n+1-b) ζ(n+1-a)`. -/
theorem mellin_qc0_dil (a b n : ℕ) (ha : a + 2 ≤ n + 1) (hb : b + 2 ≤ n + 1) {d : ℝ} (hd : 0 < d) :
    ∫ Z in Ioi (0 : ℝ), Z ^ n * qc a b 0 (d * Z)
      = (d ^ (n + 1))⁻¹ * ((n.factorial : ℝ) / (2 * π) ^ (n + 1) * zr (n + 1 - b) * zr (n + 1 - a)) := by
  have h := integral_comp_mul_left_Ioi (fun u => u ^ n * qc a b 0 u) 0 hd
  simp only [mul_zero, smul_eq_mul] at h
  rw [mellin_qc a b n ha hb 0, fC_zero] at h
  have e : ∫ Z in Ioi (0 : ℝ), (d * Z) ^ n * qc a b 0 (d * Z)
      = d ^ n * ∫ Z in Ioi (0 : ℝ), Z ^ n * qc a b 0 (d * Z) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun Z _ => ?_)
    ring
  rw [e] at h
  have hdn : d ^ n ≠ 0 := pow_ne_zero n hd.ne'
  have h2 : ∫ Z in Ioi (0 : ℝ), Z ^ n * qc a b 0 (d * Z)
      = (d ^ n)⁻¹ * (d⁻¹ * ((n.factorial : ℝ) / (2 * π) ^ (n + 1) * zr (n + 1 - b) * zr (n + 1 - a))) := by
    rw [← h, ← mul_assoc, inv_mul_cancel₀ hdn, one_mul]
  rw [h2, pow_succ d n, mul_inv]
  ring

/-- The integrand of `mellin_qc0_dil` is integrable: its integral is positive. -/
theorem integrableOn_qc0_dil (a b n : ℕ) (ha : a + 2 ≤ n + 1) (hb : b + 2 ≤ n + 1) {d : ℝ} (hd : 0 < d) :
    IntegrableOn (fun Z => Z ^ n * qc a b 0 (d * Z)) (Ioi 0) := by
  by_contra hni
  have h0 : ∫ Z in Ioi (0 : ℝ), Z ^ n * qc a b 0 (d * Z) = 0 := integral_undef hni
  rw [mellin_qc0_dil a b n ha hb hd] at h0
  have p1 := zr_pos (s := n + 1 - b) (by omega)
  have p2 := zr_pos (s := n + 1 - a) (by omega)
  have p3 : (0 : ℝ) < (d ^ (n + 1))⁻¹ := inv_pos.mpr (pow_pos hd _)
  have p4 : (0 : ℝ) < (n.factorial : ℝ) / (2 * π) ^ (n + 1) :=
    div_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)) (pow_pos (by positivity) _)
  have p5 := mul_pos p3 (mul_pos (mul_pos p4 p1) p2)
  linarith

/-- **`∫ Z^n Σ σ_k(m) e^{-2πmdZ} = d^{-(n+1)} n!/(2π)^{n+1} ζ(n+1) ζ(n+1-k)`.** -/
theorem mellin_qaS (k n : ℕ) (hk : k + 2 ≤ n + 1) {d : ℝ} (hd : 0 < d) :
    ∫ Z in Ioi (0 : ℝ), Z ^ n * RV6.qa (RV6.sig k) (d * Z)
      = (d ^ (n + 1))⁻¹ * ((n.factorial : ℝ) / (2 * π) ^ (n + 1) * zr (n + 1 - 0) * zr (n + 1 - k)) := by
  have e : ∫ Z in Ioi (0 : ℝ), Z ^ n * RV6.qa (RV6.sig k) (d * Z) = ∫ Z in Ioi (0 : ℝ), Z ^ n * qc k 0 0 (d * Z) :=
    setIntegral_congr_fun measurableSet_Ioi (fun Z hZ => by simp only [qc_zero_sig k (mul_pos hd (mem_Ioi.mp hZ))])
  rw [e, mellin_qc0_dil k 0 n hk (by omega) hd]

theorem integrableOn_qaS (k n : ℕ) (hk : k + 2 ≤ n + 1) {d : ℝ} (hd : 0 < d) :
    IntegrableOn (fun Z => Z ^ n * RV6.qa (RV6.sig k) (d * Z)) (Ioi 0) := by
  refine IntegrableOn.congr_fun (integrableOn_qc0_dil k 0 n hk (by omega) hd) (fun Z hZ => ?_) measurableSet_Ioi
  simp only [qc_zero_sig k (mul_pos hd (mem_Ioi.mp hZ))]

/-- **`∫ Z^n Σ m σ_k(m) e^{-2πmdZ} = d^{-(n+1)} n!/(2π)^{n+1} ζ(n) ζ(n-k)`.** -/
theorem mellin_qaN (k n : ℕ) (hk : k + 3 ≤ n + 1) (hn : 2 ≤ n) {d : ℝ} (hd : 0 < d) :
    ∫ Z in Ioi (0 : ℝ), Z ^ n * RV6.qa (fun m => (m : ℝ) * RV6.sig k m) (d * Z)
      = (d ^ (n + 1))⁻¹ * ((n.factorial : ℝ) / (2 * π) ^ (n + 1) * zr (n + 1 - 1) * zr (n + 1 - (k + 1))) := by
  have e : ∫ Z in Ioi (0 : ℝ), Z ^ n * RV6.qa (fun m => (m : ℝ) * RV6.sig k m) (d * Z)
      = ∫ Z in Ioi (0 : ℝ), Z ^ n * qc (k + 1) 1 0 (d * Z) :=
    setIntegral_congr_fun measurableSet_Ioi (fun Z hZ => by simp only [qc_one_zero k (mul_pos hd (mem_Ioi.mp hZ))])
  rw [e, mellin_qc0_dil (k + 1) 1 n (by omega) (by omega) hd]

theorem integrableOn_qaN (k n : ℕ) (hk : k + 3 ≤ n + 1) (hn : 2 ≤ n) {d : ℝ} (hd : 0 < d) :
    IntegrableOn (fun Z => Z ^ n * RV6.qa (fun m => (m : ℝ) * RV6.sig k m) (d * Z)) (Ioi 0) := by
  refine IntegrableOn.congr_fun (integrableOn_qc0_dil (k + 1) 1 n (by omega) (by omega) hd) (fun Z hZ => ?_)
    measurableSet_Ioi
  simp only [qc_one_zero k (mul_pos hd (mem_Ioi.mp hZ))]

/-- On the axis `Ψ^W (T_A + T_B) = Σ c66(n) e^{-2πnZ}`. -/
theorem evA_f66 {Z : ℝ} (hZ : 0 < Z) :
    RV6.evA Tower.RV6.PsiS Z * (RV6.evA TAs Z + RV6.evA TBs Z) = RV6.qa c66 Z := by
  rw [← RV6.evA_add absS_TAs absS_TBs hZ, ← RV6.evA_mul absS_PsiS (RV6.absS_add absS_TAs absS_TBs) hZ]
  unfold RV6.evA
  congr 1
  funext n
  unfold RV6.cfS
  rw [coeff_PsiS_pq, c66_eq_conv]

theorem integrableOn_f66 :
    IntegrableOn (fun Z => Z ^ 6 * (RV6.evA Tower.RV6.PsiS Z * (RV6.evA TAs Z + RV6.evA TBs Z))) (Ioi 0) := by
  obtain ⟨B, K, -, -, hb⟩ := polyBdd_c66
  have h := RV6.integrable_qa_pow hb c66_zero 6 summable_c66
  refine IntegrableOn.congr_fun h (fun Z hZ => ?_) measurableSet_Ioi
  simp only [evA_f66 (mem_Ioi.mp hZ)]
  ring

/-- **`∫ Z⁶ Ψ^W (T_A + T_B) = Λ(f, 7)`.** -/
theorem mellin_f66 :
    ∫ Z in Ioi (0 : ℝ), Z ^ 6 * (RV6.evA Tower.RV6.PsiS Z * (RV6.evA TAs Z + RV6.evA TBs Z)) = Lambda7 := by
  unfold Lambda7
  refine setIntegral_congr_fun measurableSet_Ioi (fun Z hZ => ?_)
  simp only [evA_f66 (mem_Ioi.mp hZ)]
  ring

'''


def atoms():
    """(coef, kind, k, n, d) for the atoms of Z^4 J4 + Z^6 J6"""
    with contextlib.redirect_stdout(io.StringIO()):
        J, mu, H, P = G.main()
    out = []
    for n in (4, 6):
        e = J[n]
        if n == 6:
            pol = sp.Poly(e, G.PSI, G.TA, G.TB)
            g = pol.coeff_monomial(G.PSI * G.TA)
            out.append((g, 'F', None, 6, None))
            e = sp.expand(e - g * G.PSI * (G.TA + G.TB))
        for d in DS:
            for kind, k in (('S', 3 if n == 4 else 5), ('N', 1 if n == 4 else 3)):
                sym = G.QS(k, d) if kind == 'S' else G.QN(k, d)
                c = sp.Poly(e, sym).coeff_monomial(sym)
                if c != 0:
                    out.append((c, kind, k, n, d))
    return out


def atom_text(kind, k, n, d):
    if kind == 'F':
        return 'Z ^ 6 * (RV6.evA Tower.RV6.PsiS Z * (RV6.evA TAs Z + RV6.evA TBs Z))'
    if kind == 'S':
        return 'Z ^ %d * RV6.qa (RV6.sig %d) (%d * Z)' % (n, k, d)
    return 'Z ^ %d * RV6.qa (fun m => (m : ℝ) * RV6.sig %d m) (%d * Z)' % (n, k, d)


def atom_value(kind, k, n, d):
    """(rational r, list of zr arguments): the transform is r / π^(n+1) * Π zr; for F: Lambda7"""
    if kind == 'F':
        return None
    r = sp.Rational(factorial(n), d ** (n + 1) * 2 ** (n + 1))
    zs = (n + 1, n + 1 - k) if kind == 'S' else (n, n - k)
    return r, zs


def main():
    out = HEAD
    names = ['integrableOn_cmul', 'integrableOn_add_cmul', 'integral_cmul_Ioi', 'integral_add_cmul', 'zr_pos', 'mellin_qc0_dil',
             'integrableOn_qc0_dil', 'mellin_qaS', 'integrableOn_qaS', 'mellin_qaN', 'integrableOn_qaN', 'evA_f66', 'integrableOn_f66',
             'mellin_f66']
    # --- PsiS(1/6) as an integral ---
    lean_terms, _ = G.integrand()
    s = '/-! ## `Ψ^S(1/6)` as an integral -/\n\n'
    s += 'set_option maxHeartbeats 4000000 in\n'
    s += '/-- **`Ψ^S(1/6) = ∫₀^∞ PsiSint`.** -/\ntheorem psiS_sixth_integral : PsiS (1 / 6) = ∫ Z in Ioi (0 : ℝ), PsiSint Z := by\n'
    for i, (c, t) in enumerate(lean_terms, 1):
        m = re.fullmatch(r'PiF (\d) (\d) \((.*?)\) \((.*?)\) (\d) Z', t)
        if m:
            A, B, x, y, n = int(m.group(1)), int(m.group(2)), m.group(3), m.group(4), int(m.group(5))
            s += '  have hF%d : IntegrableOn (PiF %d %d (%s) (%s) %d) (Ioi 0) :=\n    integrableOn_PiF %d %d %d (by norm_num) (by norm_num) (by norm_num) (by norm_num)\n' % (
                i, A, B, x, y, n, A - 1, B - 1, n - 2)
        else:
            m = re.fullmatch(r'PiF0 (\d) (\d) \((.*?)\) (\d) Z', t)
            A, B, y, n = int(m.group(1)), int(m.group(2)), m.group(3), int(m.group(4))
            s += '  have hF%d : IntegrableOn (PiF0 %d %d (%s) %d) (Ioi 0) :=\n    integrableOn_PiF0 %d %d %d (by norm_num) (by norm_num) (by norm_num)\n' % (
                i, A, B, y, n, A - 1, B - 1, n)
    N = len(lean_terms)
    s += '  have T1 := integrableOn_cmul hF1 %s\n' % rnum(lean_terms[0][0])
    for i in range(2, N):
        s += '  have T%d := integrableOn_add_cmul T%d hF%d %s\n' % (i, i - 1, i, rnum(lean_terms[i - 1][0]))
    rhs = ' + '.join('%s * (∫ Z in Ioi (0 : ℝ), %s)' % (rnum(c), t) for c, t in lean_terms)
    s += '  have e : ∫ Z in Ioi (0 : ℝ), PsiSint Z = %s := by\n' % rhs
    s += '    unfold PsiSint\n'
    rws = ['integral_add_cmul T%d hF%d %s' % (i - 1, i, rnum(lean_terms[i - 1][0])) for i in range(N, 1, -1)]
    rws.append('integral_cmul_Ioi (%s) %s' % (lean_terms[0][1][:-2], rnum(lean_terms[0][0])))
    s += '    rw [%s]\n' % ',\n      '.join(rws)
    s += '  rw [e]\n  unfold PsiS PiT PiT0\n'
    s += '  simp only [show (1 : ℝ) * (1 / 6) = 1 / 6 by norm_num, show (2 : ℝ) * (1 / 6) = 1 / 3 by norm_num,\n'
    s += '    show (3 : ℝ) * (1 / 6) = 1 / 2 by norm_num]\n\n'
    out += s
    names.append('psiS_sixth_integral')
    # --- the atoms ---
    at = atoms()
    s = '/-! ## The transforms of the atoms -/\n\n'
    vals = []
    for i, (c, kind, k, n, d) in enumerate(at, 1):
        if kind == 'F':
            vals.append(None)
            continue
        r, zs = atom_value(kind, k, n, d)
        lem = 'mellin_qaS %d %d (by norm_num)' % (k, n) if kind == 'S' else 'mellin_qaN %d %d (by norm_num) (by norm_num)' % (k, n)
        nm = 'mel%s_%d_%d_%d' % (kind, k, n, d)
        s += 'theorem %s :\n    ∫ Z in Ioi (0 : ℝ), %s = %s / π ^ %d * zr %d * zr %d := by\n' % (nm, atom_text(kind, k, n, d), rnum(r), n + 1, zs[0], zs[1])
        a1, a2 = ('%d + 1 - 0' % n, '%d + 1 - %d' % (n, k)) if kind == 'S' else ('%d + 1 - 1' % n, '%d + 1 - (%d + 1)' % (n, k))
        s += '  have hf : ((Nat.factorial %d : ℕ) : ℝ) = %d := by norm_num [Nat.factorial]\n' % (n, factorial(n))
        s += '  rw [%s (by norm_num : (0 : ℝ) < %d), hf, show (%s : ℕ) = %d from rfl, show (%s : ℕ) = %d from rfl]\n' % (
            lem, d, a1, zs[0], a2, zs[1])
        s += '  first\n    | ring1\n    | (field_simp; ring1)\n\n'
        vals.append(nm)
        names.append(nm)
    out += s
    # --- the closed form ---
    gbody = ' + '.join('%s * (%s)' % (rnum(c), atom_text(kind, k, n, d)) for c, kind, k, n, d in at)
    s = '/-! ## `Ψ̃_H(1/6)` -/\n\n'
    s += 'set_option maxHeartbeats 4000000 in\n'
    s += '/-- `Ψ^S(1/6)` through the transforms of the atoms. -/\ntheorem psiS_sixth_eq : PsiS (1 / 6) = '
    terms = []
    for (c, kind, k, n, d), v in zip(at, vals):
        if kind == 'F':
            terms.append('%s * Lambda7' % rnum(c))
        else:
            r, zs = atom_value(kind, k, n, d)
            terms.append('%s * (%s / π ^ %d * zr %d * zr %d)' % (rnum(c), rnum(r), n + 1, zs[0], zs[1]))
    s += ' + '.join(terms) + ' := by\n'
    s += '  have hJ : ∫ Z in Ioi (0 : ℝ), PsiSint Z = ∫ Z in Ioi (0 : ℝ), (%s) := by\n' % gbody
    s += '    refine setIntegral_congr_fun measurableSet_Ioi (fun Z hZ => ?_)\n'
    s += '    simp only [psiS_integrand (mem_Ioi.mp hZ), J4, J6, one_mul]\n    ring\n'
    for i, (c, kind, k, n, d) in enumerate(at, 1):
        if kind == 'F':
            s += '  have g%d := integrableOn_f66\n' % i
        elif kind == 'S':
            s += '  have g%d := integrableOn_qaS %d %d (by norm_num) (by norm_num : (0 : ℝ) < %d)\n' % (i, k, n, d)
        else:
            s += '  have g%d := integrableOn_qaN %d %d (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < %d)\n' % (i, k, n, d)
    M = len(at)
    s += '  have U1 := integrableOn_cmul g1 %s\n' % rnum(at[0][0])
    for i in range(2, M):
        s += '  have U%d := integrableOn_add_cmul U%d g%d %s\n' % (i, i - 1, i, rnum(at[i - 1][0]))
    rws = ['integral_add_cmul U%d g%d %s' % (i - 1, i, rnum(at[i - 1][0])) for i in range(M, 1, -1)]
    rws.append('integral_cmul_Ioi (fun Z => %s) %s' % (atom_text(*at[0][1:]), rnum(at[0][0])))
    s += '  rw [psiS_sixth_integral, hJ, %s]\n' % ',\n    '.join(rws)
    s += '  try beta_reduce\n'
    s += '  rw [%s]\n\n' % ', '.join([v if v else 'mellin_f66' for v in vals])
    names.append('psiS_sixth_eq')
    s += 'set_option maxHeartbeats 1000000 in\n'
    s += '/-- **C3**: `Ψ̃_H(1/6) = (27648/(7π²)) Λ(f,7) - (19688/105) ζ(3)/π³ + 48 ζ(5)/π⁵ - (436/7) ζ(7)/π⁷`. -/\n'
    s += 'theorem psiH_sixth : PsiH (1 / 6) = 27648 / (7 * π ^ 2) * Lambda7 - 19688 / 105 * zr 3 / π ^ 3 + 48 * zr 5 / π ^ 5\n'
    s += '    - 436 / 7 * zr 7 / π ^ 7 := by\n'
    s += '  have hπ : π ≠ 0 := Real.pi_ne_zero\n'
    s += '  unfold PsiH\n  rw [psiS_sixth_eq, zr_two, zr_four, zr_six]\n  field_simp\n  ring\n\n'
    names.append('psiH_sixth')
    out += s + 'end Tower.C6\n'
    with open(OUT, 'w') as fh:
        fh.write(out)
    print('\n'.join(names))
    return at


if __name__ == '__main__':
    main()
