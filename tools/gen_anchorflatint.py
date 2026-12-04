"""Writes Tower/C6/AnchorFlatInt.lean (wave C6-L107): the integral of the flat integrand and the Pq part of Psi^S(1/3 - s) at s = 0."""
import os
import re
import sys
import io
import contextlib
import sympy as sp

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
with contextlib.redirect_stdout(io.StringIO()):
    import gen_anchorflat as AF
    import gen_c3mellin as GM
import gen_c3integrand as GI
import gen_anchorpsi as ga

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'Tower', 'C6', 'AnchorFlatInt.lean')
rnum = GM.rnum
XP = {1: '1 / 3', 2: '2 / 3'}

HEAD = r'''import Mathlib
import Tower.C6.AnchorFlat
import Tower.C6.C3Mellin
import Tower.C6.AnchorPsiLim

/-!
# The anchor, Ψ-side constant step 3: `∫ AFlat` and the `Pq` part at `s = 0`

Written by `tools/gen_anchorflatint.py`.  `H_K(1, Z) = H_K(0, Z)` (**`Hq_one`**), so the soft points of `APqS 0` are level-1 points; an odd
letter there vanishes (**`Pq_odd_zero`**).  **`aflat_integral`**: `∫ AFlat` is the sum of the `PiT`, `PiT0`, `PiT00` of the kept terms;
**`aflat_value`**: its closed form from `aflat_integrand` and the Mellin transforms of `C3Mellin`; **`apqs_zero_eq`**:
`4·APqS 0 = ∫ AFlat - Σ 2c(κ̂M + κ̂M)` by the splits `PiT_split_gen`, `PiT0_split_gen`, `PiT00_split_gen`.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

theorem Hq_one (K : ℕ) (Z : ℝ) : Hq K 1 Z = Hq K 0 Z := by
  unfold Hq
  split_ifs
  · have h := qc_one_sub (K - 1) 0 0 Z
    rw [sub_zero] at h
    exact h
  · have h := qs_one_sub (K - 1) 0 0 Z
    rw [sub_zero, qs_zero] at h
    rw [h, qs_zero, neg_zero]

theorem Pq_one_right (A B : ℕ) (x : ℝ) (n : ℕ) : Pq A B x 1 n = Pq A B x 0 n := by
  unfold Pq
  simp only [Hq_one]

theorem Pq_one_left (A B : ℕ) (y : ℝ) (n : ℕ) : Pq A B 1 y n = Pq A B 0 y n := by
  unfold Pq
  simp only [Hq_one]

theorem Pq_swap (A B : ℕ) (x y : ℝ) (n : ℕ) : Pq A B x y n = Pq B A y x n := by
  unfold Pq
  refine setIntegral_congr_fun measurableSet_Ioi (fun Z _ => ?_)
  ring

theorem Pq_odd_zero (A B : ℕ) (hB : ¬ Even B) (x : ℝ) (n : ℕ) : Pq A B x 0 n = 0 := by
  unfold Pq
  have e : ∀ Z : ℝ, Z ^ n * (Hq A x Z * Hq B 0 Z) = 0 := fun Z => by
    rw [Hq_of_odd hB, qs_zero, mul_zero, mul_zero]
  simp only [e, integral_zero]

/-- `Z^n (H̃⁰_A H̃⁰_B - κ⁰_A κ⁰_B)`. -/
noncomputable def PiF00 (A B n : ℕ) (Z : ℝ) : ℝ := Z ^ n * (Ht0 A Z * Ht0 B Z - kap0 A * kap0 B)

noncomputable def PiT00 (A B n : ℕ) : ℝ := ∫ Z in Ioi (0 : ℝ), PiF00 A B n Z

theorem PiF00_split (A B n : ℕ) (Z : ℝ) :
    PiF00 A B n Z = 4 * (Z ^ n * (Hq A 0 Z * Hq B 0 Z)) + 2 * kap0 A * (Z ^ n * Hq B 0 Z)
      + 2 * kap0 B * (Z ^ n * Hq A 0 Z) := by
  unfold PiF00 Ht0
  ring

theorem integrableOn_PiF00 (i j n : ℕ) (hA : Even (i + 1)) (hB : Even (j + 1)) (hn : i + j + 2 ≤ n) (hA2 : i + 2 ≤ n)
    (hB2 : j + 2 ≤ n) : IntegrableOn (PiF00 (i + 1) (j + 1) n) (Ioi 0) := by
  have hP : IntegrableOn (fun Z => 4 * (Z ^ n * (Hq (i + 1) 0 Z * Hq (j + 1) 0 Z))) (Ioi 0) :=
    (integrableOn_Pq_all i j n hn 0 0).const_mul 4
  have h1 : IntegrableOn (fun Z => 2 * kap0 (i + 1) * (Z ^ n * Hq (j + 1) 0 Z)) (Ioi 0) :=
    (integrableOn_powHq0 hB (by omega) (by omega : j + 1 + 1 ≤ n)).const_mul _
  have h2 : IntegrableOn (fun Z => 2 * kap0 (j + 1) * (Z ^ n * Hq (i + 1) 0 Z)) (Ioi 0) :=
    (integrableOn_powHq0 hA (by omega) (by omega : i + 1 + 1 ≤ n)).const_mul _
  have h : IntegrableOn (fun Z => 4 * (Z ^ n * (Hq (i + 1) 0 Z * Hq (j + 1) 0 Z)) + 2 * kap0 (i + 1) * (Z ^ n * Hq (j + 1) 0 Z)
      + 2 * kap0 (j + 1) * (Z ^ n * Hq (i + 1) 0 Z)) (Ioi 0) := (hP.add h1).add h2
  refine IntegrableOn.congr_fun h (fun Z _ => ?_) measurableSet_Ioi
  rw [PiF00_split]

theorem PiT00_split (i j n : ℕ) (hA : Even (i + 1)) (hB : Even (j + 1)) (hn : i + j + 2 ≤ n) (hA2 : i + 2 ≤ n)
    (hB2 : j + 2 ≤ n) :
    PiT00 (i + 1) (j + 1) n = 4 * Pq (i + 1) (j + 1) 0 0 n + 2 * kap0 (i + 1) * MK (j + 1) 0 n
      + 2 * kap0 (j + 1) * MK (i + 1) 0 n := by
  have hP4 : IntegrableOn (fun Z => 4 * (Z ^ n * (Hq (i + 1) 0 Z * Hq (j + 1) 0 Z))) (Ioi 0) :=
    (integrableOn_Pq_all i j n hn 0 0).const_mul 4
  have h1 : IntegrableOn (fun Z => 2 * kap0 (i + 1) * (Z ^ n * Hq (j + 1) 0 Z)) (Ioi 0) :=
    (integrableOn_powHq0 hB (by omega) (by omega : j + 1 + 1 ≤ n)).const_mul _
  have h2 : IntegrableOn (fun Z => 2 * kap0 (j + 1) * (Z ^ n * Hq (i + 1) 0 Z)) (Ioi 0) :=
    (integrableOn_powHq0 hA (by omega) (by omega : i + 1 + 1 ≤ n)).const_mul _
  have hPB : IntegrableOn (fun Z => 4 * (Z ^ n * (Hq (i + 1) 0 Z * Hq (j + 1) 0 Z))
      + 2 * kap0 (i + 1) * (Z ^ n * Hq (j + 1) 0 Z)) (Ioi 0) := hP4.add h1
  have e : PiT00 (i + 1) (j + 1) n = ∫ Z in Ioi (0 : ℝ), (4 * (Z ^ n * (Hq (i + 1) 0 Z * Hq (j + 1) 0 Z))
      + 2 * kap0 (i + 1) * (Z ^ n * Hq (j + 1) 0 Z) + 2 * kap0 (j + 1) * (Z ^ n * Hq (i + 1) 0 Z)) :=
    setIntegral_congr_fun measurableSet_Ioi (fun Z _ => PiF00_split _ _ _ Z)
  rw [e, integral_add hPB h2, integral_add hP4 h1, integral_const_mul, integral_const_mul, integral_const_mul]
  rfl

theorem PiT00_split_gen (A B n : ℕ) (hA : Even A) (hB : Even B) (hA1 : 1 ≤ A) (hB1 : 1 ≤ B) (hn : A + B ≤ n)
    (hA2 : A + 1 ≤ n) (hB2 : B + 1 ≤ n) :
    PiT00 A B n = 4 * Pq A B 0 0 n + 2 * kap0 A * MK B 0 n + 2 * kap0 B * MK A 0 n := by
  obtain ⟨i, rfl⟩ : ∃ i, A = i + 1 := ⟨A - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, B = j + 1 := ⟨B - 1, by omega⟩
  exact PiT00_split i j n hA hB (by omega) (by omega) (by omega)

'''


def kept():
    """(coef, kind, A, B, xa, xb, n, flat text) of the kept flat terms, and the dropped (coef, A, B, a, b, n)"""
    out, dropped = [], []
    for (c, A, B, a, b, n) in ga.decompose()[0]:
        c = sp.Rational(c)
        la, lb = a in (0, 3), b in (0, 3)
        if (la and A % 2 == 1) or (lb and B % 2 == 1):
            dropped.append((c, A, B, a, b, n))
            continue
        if not la and not lb:
            out.append((c, 'PiT', A, B, a, b, n))
        elif la and not lb:
            out.append((c, 'PiT0', A, B, a, b, n))
        elif lb and not la:
            out.append((c, 'PiT0s', A, B, a, b, n))
        else:
            out.append((c, 'PiT00', A, B, a, b, n))
    return out, dropped


def integ_text(kind, A, B, a, b, n):
    if kind == 'PiT':
        return 'PiT %d %d (%s) (%s) %d' % (A, B, XP[a], XP[b], n)
    if kind == 'PiT0':
        return 'PiT0 %d %d (%s) %d' % (A, B, XP[b], n)
    if kind == 'PiT0s':
        return 'PiT0 %d %d (%s) %d' % (B, A, XP[a], n)
    return 'PiT00 %d %d %d' % (A, B, n)


def hF_text(i, kind, A, B, a, b, n):
    if kind == 'PiT':
        return ('  have hF%d : IntegrableOn (PiF %d %d (%s) (%s) %d) (Ioi 0) :=\n    integrableOn_PiF %d %d %d (by norm_num) (by norm_num)'
                ' (by norm_num) (by norm_num)\n') % (i, A, B, XP[a], XP[b], n, A - 1, B - 1, n - 2)
    if kind in ('PiT0', 'PiT0s'):
        L, M, y = (A, B, XP[b]) if kind == 'PiT0' else (B, A, XP[a])
        return ('  have hF%d : IntegrableOn (PiF0 %d %d (%s) %d) (Ioi 0) :=\n    integrableOn_PiF0 %d %d %d (by norm_num) (by norm_num)'
                ' (by norm_num)\n') % (i, L, M, y, n, L - 1, M - 1, n)
    return ('  have hF%d : IntegrableOn (fun Z => Z ^ %d * (Ht0 %d Z * Ht0 %d Z - kap0 %d * kap0 %d)) (Ioi 0) :=\n'
            '    integrableOn_PiF00 %d %d %d (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)\n') % (
        i, n, A, B, A, B, A - 1, B - 1, n)


def kappa_M(kind, A, B, a, b, n):
    """the 2(κ̂M + κ̂M) of the split, as Lean text"""
    if kind == 'PiT':
        return '2 * kap %d (%s) * MK %d (%s) %d + 2 * kap %d (%s) * MK %d (%s) %d' % (A, XP[a], B, XP[b], n, B, XP[b], A, XP[a], n)
    if kind == 'PiT0':
        return '2 * kap0 %d * MK %d (%s) %d + 2 * kap %d (%s) * MK %d 0 %d' % (A, B, XP[b], n, B, XP[b], A, n)
    if kind == 'PiT0s':
        return '2 * kap0 %d * MK %d (%s) %d + 2 * kap %d (%s) * MK %d 0 %d' % (B, A, XP[a], n, A, XP[a], B, n)
    return '2 * kap0 %d * MK %d 0 %d + 2 * kap0 %d * MK %d 0 %d' % (A, B, n, B, A, n)


def split_rw(kind, A, B, a, b, n):
    if kind == 'PiT':
        return 'PiT_split_gen %d %d %d (by norm_num) (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < %s) (by norm_num : (%s : ℝ) < 1)' \
               ' (by norm_num : (0 : ℝ) < %s) (by norm_num : (%s : ℝ) < 1)' % (A, B, n, XP[a], XP[a], XP[b], XP[b])
    if kind in ('PiT0', 'PiT0s'):
        L, M, y = (A, B, XP[b]) if kind == 'PiT0' else (B, A, XP[a])
        return 'PiT0_split_gen %d %d %d (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < %s)' \
               ' (by norm_num : (%s : ℝ) < 1)' % (L, M, n, y, y)
    return 'PiT00_split_gen %d %d %d (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)' % (A, B, n)


def main():
    with contextlib.redirect_stdout(io.StringIO()):
        terms, J, mu, H = AF.main()
    flat = [(c, t) for c, t, _, _ in terms]
    ks, dropped = kept()
    assert len(ks) == len(flat)
    out = HEAD
    # --- aflat_integral ---
    s = 'set_option maxHeartbeats 4000000 in\n/-- **`∫ AFlat` as the sum of the `PiT`, `PiT0`, `PiT00` of the kept terms.** -/\n'
    s += 'theorem aflat_integral : ∫ Z in Ioi (0 : ℝ), AFlat Z = %s := by\n' % ' + '.join(
        '%s * %s' % (rnum(c), integ_text(*k[1:])) for c, k in zip([k[0] for k in ks], ks))
    for i, k in enumerate(ks, 1):
        s += hF_text(i, *k[1:])
    N = len(ks)
    s += '  have T1 := integrableOn_cmul hF1 %s\n' % rnum(ks[0][0])
    for i in range(2, N):
        s += '  have T%d := integrableOn_add_cmul T%d hF%d %s\n' % (i, i - 1, i, rnum(ks[i - 1][0]))
    s += '  unfold AFlat\n'
    rws = ['integral_add_cmul T%d hF%d %s' % (i - 1, i, rnum(ks[i - 1][0])) for i in range(N, 1, -1)]
    first = flat[0][1]
    assert first.endswith(' Z') and not first.startswith('(')
    rws.append('integral_cmul_Ioi (%s) %s' % (first[:-2], rnum(ks[0][0])))
    s += '  rw [%s]\n' % ',\n    '.join(rws)
    s += '  unfold PiT PiT0 PiT00 PiF00\n  try rfl\n\n'
    out += s
    # --- aflat_value ---
    at = []
    for n in (4, 6):
        e = J[n]
        for d in (1, 3):
            for kind, k in (('S', 3 if n == 4 else 5), ('N', 1 if n == 4 else 3)):
                sym = GI.QS(k, d) if kind == 'S' else GI.QN(k, d)
                c = sp.Poly(e, sym).coeff_monomial(sym)
                if c != 0:
                    at.append((c, kind, k, n, d))
    gbody = ' + '.join('%s * (%s)' % (rnum(c), GM.atom_text(kind, k, n, d)) for c, kind, k, n, d in at)
    vals = []
    terms_v = []
    for c, kind, k, n, d in at:
        r, zs = GM.atom_value(kind, k, n, d)
        terms_v.append('%s * (%s / π ^ %d * zr %d * zr %d)' % (rnum(c), rnum(r), n + 1, zs[0], zs[1]))
        vals.append('mel%s_%d_%d_%d' % (kind, k, n, d))
    s = 'set_option maxHeartbeats 4000000 in\n/-- **`∫ AFlat` in closed form.** -/\n'
    s += 'theorem aflat_value : ∫ Z in Ioi (0 : ℝ), AFlat Z = %s := by\n' % ' + '.join(terms_v)
    s += '  have hJ : ∫ Z in Ioi (0 : ℝ), AFlat Z = ∫ Z in Ioi (0 : ℝ), (%s) := by\n' % gbody
    s += '    refine setIntegral_congr_fun measurableSet_Ioi (fun Z hZ => ?_)\n'
    s += '    simp only [aflat_integrand (mem_Ioi.mp hZ), JA4, JA6, one_mul]\n    ring\n'
    for i, (c, kind, k, n, d) in enumerate(at, 1):
        if kind == 'S':
            s += '  have g%d := integrableOn_qaS %d %d (by norm_num) (by norm_num : (0 : ℝ) < %d)\n' % (i, k, n, d)
        else:
            s += '  have g%d := integrableOn_qaN %d %d (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < %d)\n' % (i, k, n, d)
    M = len(at)
    s += '  have U1 := integrableOn_cmul g1 %s\n' % rnum(at[0][0])
    for i in range(2, M):
        s += '  have U%d := integrableOn_add_cmul U%d g%d %s\n' % (i, i - 1, i, rnum(at[i - 1][0]))
    rws = ['integral_add_cmul U%d g%d %s' % (i - 1, i, rnum(at[i - 1][0])) for i in range(M, 1, -1)]
    rws.append('integral_cmul_Ioi (fun Z => %s) %s' % (GM.atom_text(*at[0][1:]), rnum(at[0][0])))
    s += '  rw [hJ, %s]\n' % ',\n    '.join(rws)
    s += '  try beta_reduce\n'
    s += '  rw [%s]\n\n' % ', '.join(vals)
    out += s
    # --- apqs_zero_eq ---
    km = ' + '.join('%s * (%s)' % (rnum(k[0]), kappa_M(*k[1:])) for k in ks)
    s = 'set_option maxHeartbeats 4000000 in\n/-- **The `Pq` part at `s = 0`**: `4·APqS 0 = ∫ AFlat - Σ 2c(κ̂M + κ̂M)`. -/\n'
    s += 'theorem apqs_zero_eq : 4 * APqS 0 = (∫ Z in Ioi (0 : ℝ), AFlat Z) - (%s) := by\n' % km
    s += '  rw [aflat_integral]\n  unfold APqS\n'
    s += '  simp only [show (1 : ℝ) * (1 / 3 - 0) = 1 / 3 by norm_num, show (2 : ℝ) * (1 / 3 - 0) = 2 / 3 by norm_num,\n'
    s += '    show (1 : ℝ) - 3 * 0 = 1 by norm_num, Pq_one_right, Pq_one_left]\n'
    seen_split = set()
    for k in ks:
        t = integ_text(*k[1:])
        if t in seen_split:
            continue
        seen_split.add(t)
        s += '  rw [%s]\n' % split_rw(*k[1:])
    # swaps: APqS has Pq A B x 0 n (soft second) while PiT0s gives Pq B A 0 x n
    seen = set()
    for c, kind, A, B, a, b, n in ks:
        if kind == 'PiT0s' and (A, B, a, n) not in seen:
            seen.add((A, B, a, n))
            s += '  rw [Pq_swap %d %d (%s) 0 %d]\n' % (A, B, XP[a], n)
    dseen = set()
    for c, A, B, a, b, n in dropped:
        # odd letter at a level-1 point: bring it to the second slot and kill it
        if b in (0, 3) and B % 2 == 1:
            key = ('r', A, B, a, n)
            if key in dseen:
                continue
            dseen.add(key)
            x = '0' if a in (0, 3) else '(%s)' % XP[a]
            s += '  rw [Pq_odd_zero %d %d (by decide) %s %d]\n' % (A, B, x, n)
        else:
            key = ('l', A, B, b, n)
            if key in dseen:
                continue
            dseen.add(key)
            y = '0' if b in (0, 3) else '(%s)' % XP[b]
            s += '  rw [Pq_swap %d %d 0 %s %d, Pq_odd_zero %d %d (by decide) %s %d]\n' % (A, B, y, n, B, A, y, n)
    s += '  ring\n\n'
    out += s + 'end Tower.C6\n'
    with open(OUT, 'w') as fh:
        fh.write(out)
    return ks, dropped, at


if __name__ == '__main__':
    ks, dropped, at = main()
    print(len(ks), 'kept;', len(dropped), 'dropped;', len(at), 'atoms')
    for d in dropped:
        print('dropped', d)
