#!/usr/bin/env python3
"""Writes Tower/C6/GeomPow.lean (step 9, part 6 of the Gram rung): closed forms of sum_n n^p Q^n.

For 0 <= Q < 1, u = 1/(1 - Q) and p = 0..5:  sum_n n^p Q^n = pk (p+1) u  (Tower.C6.pk, the polynomials p_k).
Recursion: with S_p = sum_n n^p Q^n, the index shift n -> n + 1 gives S_p = Q sum_n (n+1)^p Q^n, hence
S_p = Q u T_p with T_p = sum_n ((n+1)^p - n^p) Q^n = sum_(j<p) C(p,j) S_j, and Q u T_p = (u - 1) T_p = p_(p+1)(u).

usage: python3 tools/gen_geom_pow.py  (from the repository root)
"""
from math import comb

OUT = 'Tower/C6/GeomPow.lean'
NUMW = ['zero', 'one', 'two', 'three', 'four', 'five', 'six']
PK = {1: 'u', 2: 'u ^ 2 - u', 3: '2 * u ^ 3 - 3 * u ^ 2 + u', 4: '6 * u ^ 4 - 12 * u ^ 3 + 7 * u ^ 2 - u',
      5: '24 * u ^ 5 - 60 * u ^ 4 + 50 * u ^ 3 - 15 * u ^ 2 + u',
      6: '120 * u ^ 6 - 360 * u ^ 5 + 390 * u ^ 4 - 180 * u ^ 3 + 31 * u ^ 2 - u'}
U = '(1 - Q)⁻¹'

HEADER = '''import Mathlib
import Tower.C6.FayLam

/-!
# The Gram rung, step 9 (part 6): closed forms of `Σ n^p Q^n`

Written by `tools/gen_geom_pow.py`.  For `0 ≤ Q < 1`, `u = 1/(1-Q)` and `p = 0, …, 5`:
**`hasSum_pow_geom_p`**: `Σ_n n^p Q^n = pk (p+1) u`.  The recursion `S_p = Q u Σ_n ((n+1)^p - n^p) Q^n` comes from the
index shift (`hasSum_shift_pow`) and the uniqueness of sums (`hasSum_pow_geom_step`).  Also `bernoulli_six_div`:
`B_6/6 = 1/252`.
-/

namespace Tower.C6

open Real

theorem bernoulli'_six : bernoulli' 6 = 1 / 42 := by
  have h2 : Nat.choose 6 2 = 15 := by decide
  have h3 : Nat.choose 6 3 = 20 := by decide
  have h4 : Nat.choose 6 4 = 15 := by decide
  have h5 : Nat.choose 6 5 = 6 := by decide
  have b5 : bernoulli' 5 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by norm_num)
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, h2, h3, h4, h5, b5]

theorem bernoulli_six_div : (bernoulli 6 : ℝ) / (6 : ℕ) = 1 / 252 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_six]
  norm_num

/-- The index shift: `Σ_n (n+1)^p Q^{n+1} = Σ_n n^p Q^n` for `p ≠ 0`. -/
theorem hasSum_shift_pow {Q : ℝ} {p : ℕ} (hp : p ≠ 0) {S : ℝ} (h : HasSum (fun n : ℕ => (n : ℝ) ^ p * Q ^ n) S) :
    HasSum (fun n : ℕ => ((n : ℝ) + 1) ^ p * Q ^ (n + 1)) S := by
  have h1 : HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ p * Q ^ (n + 1))
      (S - ∑ i ∈ Finset.range 1, (i : ℝ) ^ p * Q ^ i) := (hasSum_nat_add_iff' 1).mpr h
  rw [Finset.sum_range_one, Nat.cast_zero, zero_pow hp, zero_mul, sub_zero] at h1
  have e : (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ p * Q ^ (n + 1))
      = fun n : ℕ => ((n : ℝ) + 1) ^ p * Q ^ (n + 1) := by
    funext n
    rw [Nat.cast_add_one]
  rw [e] at h1
  exact h1

/-- The recursion step: `Σ_n n^p Q^n = Q u T` with `T = Σ_n ((n+1)^p - n^p) Q^n`, `u = 1/(1-Q)`. -/
theorem hasSum_pow_geom_step {Q : ℝ} (h0 : 0 ≤ Q) (h1 : Q < 1) {p : ℕ} (hp : p ≠ 0) {T : ℝ}
    (hT : HasSum (fun n : ℕ => (((n : ℝ) + 1) ^ p - (n : ℝ) ^ p) * Q ^ n) T) :
    HasSum (fun n : ℕ => (n : ℝ) ^ p * Q ^ n) (Q * (1 - Q)⁻¹ * T) := by
  have hnorm : ‖Q‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact h1
  have hs : Summable (fun n : ℕ => (n : ℝ) ^ p * Q ^ n) := summable_pow_mul_geometric_of_norm_lt_one p hnorm
  have h := hs.hasSum
  have hsh := hasSum_shift_pow hp h
  have hc : HasSum (fun n : ℕ => Q * ((n : ℝ) ^ p * Q ^ n + (((n : ℝ) + 1) ^ p - (n : ℝ) ^ p) * Q ^ n))
      (Q * ((∑' n : ℕ, (n : ℝ) ^ p * Q ^ n) + T)) := (h.add hT).mul_left Q
  have e : (fun n : ℕ => Q * ((n : ℝ) ^ p * Q ^ n + (((n : ℝ) + 1) ^ p - (n : ℝ) ^ p) * Q ^ n))
      = fun n : ℕ => ((n : ℝ) + 1) ^ p * Q ^ (n + 1) := by
    funext n
    ring
  rw [e] at hc
  have E := hsh.unique hc
  have hu : (1 - Q) * (1 - Q)⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  have hS : (∑' n : ℕ, (n : ℝ) ^ p * Q ^ n) = Q * (1 - Q)⁻¹ * T := by
    linear_combination (1 - Q)⁻¹ * E - (∑' n : ℕ, (n : ℝ) ^ p * Q ^ n) * hu
  rw [← hS]
  exact h

theorem hasSum_pow_geom_0 {Q : ℝ} (h0 : 0 ≤ Q) (h1 : Q < 1) :
    HasSum (fun n : ℕ => (n : ℝ) ^ 0 * Q ^ n) (pk 1 (1 - Q)⁻¹) := by
  have h := hasSum_geometric_of_lt_one h0 h1
  have e : (fun n : ℕ => (n : ℝ) ^ 0 * Q ^ n) = fun n : ℕ => Q ^ n := by
    funext n
    rw [pow_zero, one_mul]
  rw [e, pk_one]
  exact h

'''


def step(p):
    js = list(range(p - 1, -1, -1))
    coefs = [comb(p, j) for j in js]
    t = ''
    t += 'theorem hasSum_pow_geom_%d {Q : ℝ} (h0 : 0 ≤ Q) (h1 : Q < 1) :\n' % p
    t += '    HasSum (fun n : ℕ => (n : ℝ) ^ %d * Q ^ n) (pk %d (1 - Q)⁻¹) := by\n' % (p, p + 1)
    for j in js:
        t += '  have s%d := hasSum_pow_geom_%d h0 h1\n' % (j, j)
    fun_terms = ' + '.join('%d * ((n : ℝ) ^ %d * Q ^ n)' % (c, j) for c, j in zip(coefs, js))
    val_terms = ' + '.join('%d * pk %d (1 - Q)⁻¹' % (c, j + 1) for c, j in zip(coefs, js))
    combo = '(s%d.mul_left %d)' % (js[0], coefs[0])
    for c, j in zip(coefs[1:], js[1:]):
        combo = '(%s.add (s%d.mul_left %d))' % (combo, j, c)
    t += '  have hT : HasSum (fun n : ℕ => (((n : ℝ) + 1) ^ %d - (n : ℝ) ^ %d) * Q ^ n)\n' % (p, p)
    t += '      (%s) := by\n' % val_terms
    t += '    have hc : HasSum (fun n : ℕ => %s)\n' % fun_terms
    t += '        (%s) := %s\n' % (val_terms, combo)
    t += '    have e : (fun n : ℕ => %s)\n' % fun_terms
    t += '        = fun n : ℕ => (((n : ℝ) + 1) ^ %d - (n : ℝ) ^ %d) * Q ^ n := by\n' % (p, p)
    t += '      funext n\n'
    t += '      ring\n'
    t += '    rw [e] at hc\n'
    t += '    exact hc\n'
    t += '  have h := hasSum_pow_geom_step h0 h1 (by norm_num : (%d : ℕ) ≠ 0) hT\n' % p
    t += '  have hu : (1 - Q) * (1 - Q)⁻¹ = 1 := mul_inv_cancel₀ (by linarith)\n'
    t += '  have hv : Q * (1 - Q)⁻¹ * (%s) = pk %d (1 - Q)⁻¹ := by\n' % (val_terms, p + 1)
    t += '    rw [%s]\n' % ', '.join('pk_%s' % NUMW[k] for k in range(1, p + 2))
    texp = ' + '.join('%d * (%s)' % (c, PK[j + 1].replace('u', U)) for c, j in zip(coefs, js))
    t += '    linear_combination (-(%s)) * hu\n' % texp
    t += '  rw [hv] at h\n'
    t += '  exact h\n'
    return t


def main():
    out = HEADER + '\n'.join(step(p) for p in range(1, 6)) + '\nend Tower.C6\n'
    open(OUT, 'w').write(out)
    print('wrote %s: %d lines, %d bytes' % (OUT, out.count('\n'), len(out.encode())))


if __name__ == '__main__':
    main()
