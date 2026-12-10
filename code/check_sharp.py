#!/usr/bin/env python3
"""Brute-force test of the exact inequalities formalised in lean/Decode/Sharp.lean
(experiment 007, revision 2).

Data: integers a, b, q, u, v with q >= 1, v >= 1, gcd(a, b, q) = 1 and v*(a^n + 3*b^n) = u*q^n
(u/v need NOT be in lowest terms).  A=|a|, B=|b|, U=|u|, M=max(A,B,q), H=max(U,v).

abc itself cannot be tested.  In the main case (a, b, u != 0) the proof applies abc at level j
(c^(j+1) <= K^(j+1) * rad^(j+2)) to ONE explicit coprime triple; the test replaces K^(j+1) by the
exact rational kappa = c^(j+1)/rad^(j+2) of that triple (the smallest value for which the
hypothesis holds for that triple), so every other step of the proof is tested exactly.  In the
degenerate cases (a = 0 or b = 0 or u = 0) no abc is used and kappa = 1 (the theorems use K >= 1).

Tested, for n = 2..8, j = 0..3, |a|,|b| <= 7, 1 <= q <= 7, t in {1,2,3,4,6} with (u,v) = t*(u0,v0):
  (S1) u != 0:   M^(n(j+1)) <= 3^(j+2) * kappa * U * H^(j+1) * M^(3j+6)
  (S2) all:      M^(n(j+1)) <= 3^(j+2) * kappa * H^(j+2)     * M^(3j+6)
  (C1) n >= 6:   M^(n-6)    <= 9   * kappa_0 * H^2                (j = 0)
  (C2) n >= 4:   M^(4n-15)  <= 243 * kappa_3 * H^5                (j = 3, kappa_3 stands for K_3^4)
  (R)  n >= 6:   M^(n-6)    <= 27  * kappa_0 * H^6                (form of revision 1, kappa_0 from the triple used there)
  (G)  all:      M^(n(j+1) -. (3j+6)) <= 3^(j+2) * max(kappa,1) * H^(j+2)   (truncated subtraction;
                 Lean: sharp_height_bound_cancelled; the theorems assume K >= 1)
  (F)  u != 0:   M^n <= 3^(1+eps) * kappa^(1/(j+1)) * U^eps * H * M^(3+3eps), eps = 1/(j+1), in floating
                 point with relative tolerance 1e-9 (Lean: sharp_height_bound_real; sanity check only,
                 the exact statement is (S1))
and the intermediate claims of the Lean proof (see the asserts).  Further, the elementary facts used in
lean/Decode/Decoding.lean and lean/Decode/Tail.lean:
  (P)  primitive common-denominator representation of a pair of rationals (exists_primitive_rep);
  (T)  {s^n + 3 t^n : s, t in {-1,0,1}} = {-4..4} for odd n and {0,1,3,4} for even n >= 2;
  (E)  H < 2^L  =>  9 * 2^t * H^2 < 2^(4 + t + 2L)   (searchBound_lt, with t in place of T_2(90));
  (E2) H < 2^L, (n-6)*lam >= 4 + t + 2L, M^(n-6) <= 9 * 2^t * H^2  =>  M < 2^lam   (preimage_lt_two_pow).
Finally three statements of the note that are NOT in Lean:
  (V)  the trivial converse H(z) <= 4 * M^n for z = x^n + 3 y^n (in the main loop);
  (U)  the unconditional restricted case: if the reduced denominators q1, q2 of x, y are coprime and
       x^n * y^n >= 0, then (a, b, q) = (num(x)*q2, num(y)*q1, q1*q2) is primitive and M^n <= 3 * H(z),
       for n = 1..6; the two examples showing that neither condition can be dropped;
  (N2) for n = 2 no bound exists: x^2 + 3 y^2 = 1 at x = (1-3t^2)/(1+3t^2), y = 2t/(1+3t^2).
Standard library only.
"""
from fractions import Fraction
from math import gcd
from itertools import product


def rad(n):
    n = abs(n)
    assert n > 0
    out, p = 1, 2
    while p * p <= n:
        if n % p == 0:
            out *= p
            while n % p == 0:
                n //= p
        p += 1
    return out * n if n > 1 else out


def check_primitive():
    """(P) the construction in exists_primitive / exists_primitive_rep."""
    cnt = 0
    vals = [Fraction(p, r) for p in range(-6, 7) for r in range(1, 7) if gcd(p, r) == 1]
    for x in vals:
        for y in vals:
            a0, b0, q0 = x.numerator * y.denominator, y.numerator * x.denominator, x.denominator * y.denominator
            d = gcd(gcd(abs(a0), abs(b0)), q0)
            assert d > 0 and a0 % d == 0 and b0 % d == 0 and q0 % d == 0
            a, b, q = a0 // d, b0 // d, q0 // d
            assert q > 0 and gcd(gcd(abs(a), abs(b)), q) == 1
            assert x == Fraction(a, q) and y == Fraction(b, q)
            cnt += 1
    return cnt


def check_tail():
    """(T) values of s^n + 3 t^n on {-1,0,1}^2, and balanced ternary digits of -4..4."""
    for n in range(1, 40):
        img = {s**n + 3 * t**n for s in (-1, 0, 1) for t in (-1, 0, 1)}
        assert img == (set(range(-4, 5)) if n % 2 else {0, 1, 3, 4}), n
    return 39


def check_threshold():
    """(E) the arithmetic of searchBound_lt with a small stand-in t for T_2(90)."""
    cnt = 0
    for t in range(0, 7):
        for L in range(0, 8):
            for H in range(0, 2**L):
                assert 9 * 2**t * H**2 < 2**(4 + t + 2 * L)
                cnt += 1
    return cnt


def check_small_preimage():
    """(E2) the arithmetic of preimage_lt_two_pow with a small stand-in t for T_2(90)."""
    cnt = 0
    for t in range(0, 4):
        for L in range(0, 4):
            for n in range(6, 14):
                for lam in range(0, 6):
                    if (n - 6) * lam < 4 + t + 2 * L:
                        continue
                    for H in range(0, 2**L):
                        B = 9 * 2**t * H**2
                        for M in range(0, 2**lam + 3):
                            if M**(n - 6) <= B:
                                assert M < 2**lam, (t, L, n, lam, H, M)
                            cnt += 1
    return cnt


def check_restricted():
    """(U) the unconditional restricted case of the note (checked by hand there, not in Lean)."""
    cnt = 0
    vals = [Fraction(p, r) for p in range(-8, 9) for r in range(1, 9) if gcd(p, r) == 1]
    for n in range(1, 7):
        for x in vals:
            for y in vals:
                q1, q2 = x.denominator, y.denominator
                if gcd(q1, q2) != 1 or x**n * y**n < 0:
                    continue
                a, b, q = x.numerator * q2, y.numerator * q1, q1 * q2
                assert gcd(gcd(abs(a), abs(b)), q) == 1, (n, x, y)
                z = x**n + 3 * y**n
                M, H = max(abs(a), abs(b), q), max(abs(z.numerator), z.denominator)
                assert M**n <= 3 * H, (n, x, y)
                cnt += 1
    # neither condition can be dropped:
    # common factor in the denominators: x = y = 1/2, n = 3, z = 1/2, M = 2, M^3 = 8 > 3 H = 6
    z = Fraction(1, 2)**3 + 3 * Fraction(1, 2)**3
    assert z == Fraction(1, 2) and 2**3 > 3 * max(abs(z.numerator), z.denominator)
    # opposite signs: x = -7, y = 5, n = 3, z = 32, M = 7, M^3 = 343 > 3 H = 96
    z = Fraction(-7)**3 + 3 * Fraction(5)**3
    assert z == 32 and 7**3 > 3 * 32
    return cnt


def check_conic():
    """(N2) infinitely many rational points on x^2 + 3 y^2 = 1, so no height bound for n = 2."""
    pts = set()
    for p in range(-12, 13):
        for r in range(1, 13):
            t = Fraction(p, r)
            x, y = (1 - 3 * t * t) / (1 + 3 * t * t), 2 * t / (1 + 3 * t * t)
            assert x * x + 3 * y * y == 1
            pts.add((x, y))
    return len(pts)


def main():
    stats = dict(main=0, a0=0, b0=0, u0=0, noncoprime=0, neg=0, odd=0, even=0, G_nontrivial=0, tight=None)
    best = None
    for n, a, b, q in product(range(2, 9), range(-7, 8), range(-7, 8), range(1, 8)):
        if gcd(gcd(a, b), q) != 1:
            continue
        z = Fraction(a**n + 3 * b**n, q**n)
        A, B, M = abs(a), abs(b), max(abs(a), abs(b), q)
        assert max(abs(z.numerator), z.denominator) <= 4 * M**n      # (V) trivial converse
        for t in (1, 2, 3, 4, 6):
            u, v = t * z.numerator, t * z.denominator
            assert v >= 1 and v * (a**n + 3 * b**n) == u * q**n
            U, H = abs(u), max(abs(u), v)
            stats['noncoprime'] += (t > 1)
            stats['neg'] += (a < 0 or b < 0 or u < 0)
            stats['odd' if n % 2 else 'even'] += 1
            main_case = (a != 0 and b != 0 and u != 0)
            if u == 0:
                # 3-adic step: only a = b = 0 (and then q = 1)
                assert a == 0 and b == 0 and q == 1 and M == 1
                stats['u0'] += 1
            elif a == 0:
                stats['a0'] += 1
                assert M**n <= 3 * H
            elif b == 0:
                stats['b0'] += 1
                assert M**n <= H
            kap = {}
            if main_case:
                stats['main'] += 1
                e = gcd(a, b)
                a1, b1 = a // e, b // e
                assert gcd(e, q) == 1 and U % e**n == 0
                U1 = U // e**n
                w = a1**n + 3 * b1**n
                W = abs(w)
                assert v * W == U1 * q**n and W > 0
                g = gcd(a1**n, 3 * b1**n)
                assert g in (1, 3)
                x, y, zz = abs(a1)**n // g, 3 * abs(b1)**n // g, W // g
                assert gcd(x, y) == 1
                assert x + y == zz or y + zz == x or x + zz == y
                m = max(x, y, zz)
                R = rad(x * y * zz)
                P = abs(a1) * abs(b1) * U1 * q
                assert g * R <= 3 * P                       # radical step
                T = e**n * g * m
                assert A**n <= T and 3 * B**n <= T and U * q**n <= v * T   # size step
                for j in range(4):
                    kap[j] = Fraction(m**(j + 1), R**(j + 2))
                    assert T**(j + 1) <= 3**(j + 2) * kap[j] * (A * B * U * q)**(j + 2)
                # the triple of revision 1, (v a^n, 3 v b^n, u q^n) / gcd, for the form of revision 1
                X, Y, Z = v * a**n, 3 * v * b**n, u * q**n
                G = gcd(X, Y)
                xr, yr, zr = abs(X) // G, abs(Y) // G, abs(Z) // G
                kap_rev1 = Fraction(max(xr, yr, zr), rad(xr * yr * zr)**2)
                assert (3 * U * v) % G == 0
            else:
                for j in range(4):
                    kap[j] = Fraction(1)
                kap_rev1 = Fraction(1)
            for j in range(4):
                lhs = M**(n * (j + 1))
                if u != 0:
                    rhs1 = 3**(j + 2) * kap[j] * U * H**(j + 1) * M**(3 * j + 6)
                    assert lhs <= rhs1, ('S1', n, j, a, b, q, t)
                    if main_case:
                        r = Fraction(lhs) / rhs1
                        if best is None or r > best[0]:
                            best = (r, n, j, a, b, q, t)
                rhs2 = 3**(j + 2) * kap[j] * H**(j + 2) * M**(3 * j + 6)
                assert lhs <= rhs2, ('S2', n, j, a, b, q, t)
                # (G) cancelled form with truncated subtraction
                ex = max(0, n * (j + 1) - (3 * j + 6))
                assert M**ex <= 3**(j + 2) * max(kap[j], 1) * H**(j + 2), ('G', n, j, a, b, q, t)
                stats['G_nontrivial'] += (ex > 0)
                # (F) real-exponent form, floating point sanity check
                if u != 0:
                    eps = 1.0 / (j + 1)
                    rhsF = (3.0**(1 + eps) * float(kap[j])**eps * float(U)**eps * float(H)
                            * float(M)**(3 + 3 * eps))
                    assert float(M)**n <= rhsF * (1 + 1e-9), ('F', n, j, a, b, q, t)
            if n >= 6:
                assert M**(n - 6) <= 9 * kap[0] * H**2, ('C1', n, a, b, q, t)
                assert M**(n - 6) <= 27 * kap_rev1 * H**6, ('R', n, a, b, q, t)
            if n >= 4:
                assert M**(4 * n - 15) <= 243 * kap[3] * H**5, ('C2', n, a, b, q, t)
    stats['tight'] = (float(best[0]),) + best[1:]
    stats['P'], stats['T'], stats['E'] = check_primitive(), check_tail(), check_threshold()
    stats['E2'] = check_small_preimage()
    stats['U'], stats['N2'] = check_restricted(), check_conic()
    print('all assertions passed')
    for k, val in stats.items():
        print(f'  {k}: {val}')
    # the statement S1 is FALSE at u = 0 (right-hand side 0), which is why S1 assumes u != 0:
    print('  note: S1 at u = 0 would read 1 <= 0; S2 is the form valid for all u')
    # n = 1 is excluded: a = -3, b = 1, q = 1 gives u = 0 with M = 3
    print('  note: for n = 1 the 3-adic step fails, e.g. (a,b,q) = (-3,1,1) gives z = 0')


if __name__ == '__main__':
    main()
