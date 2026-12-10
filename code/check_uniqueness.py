#!/usr/bin/env python3
"""Brute-force test of Remark 6.9(i) of the note (experiment 007, revision 3).  No hypothesis is involved.

Integer form.  Let n be odd and let A, B, C, D be integers (alpha, beta, gamma, delta in the note) with (A, B) != (C, D) and
A^n + 3 B^n = C^n + 3 D^n, and let S = max(|A|, |B|, |C|, |D|).  Then S >= 2 and S^n <= 7 (S - 1)^n;
in particular n < 2 S.

Rational form.  Let n be odd and let (a, b, q), (a', b', q') be primitive representations of two different
pairs (x, y), (x', y') of rational numbers with x^n + 3 y^n = x'^n + 3 y'^n.  Then n < 2 M M', where
M = max(|a|, |b|, q) and M' = max(|a'|, |b'|, q').

The program lists all such coincidences in a range by brute force and checks both statements.
usage: python3 check_uniqueness.py [Smax nmax m]   (defaults 60 121 12; integer form for |A|, ..., |D| <= Smax
and odd n <= nmax; rational form for M, M' <= m and odd n <= 2 m^2 + 1).  With the defaults the ranges
of n cover all exponents for which the two statements allow a coincidence (n < 2 * 60 and n < 2 * 12^2).
"""
import sys
from math import gcd
from fractions import Fraction
from collections import defaultdict

Smax = int(sys.argv[1]) if len(sys.argv) > 1 else 60
nmax = int(sys.argv[2]) if len(sys.argv) > 2 else 121
m = int(sys.argv[3]) if len(sys.argv) > 3 else 12

# integer form
count = 0
by_n = defaultdict(int)
best = None
for n in range(1, nmax + 1, 2):
    values = defaultdict(list)
    for A in range(-Smax, Smax + 1):
        An = A ** n
        for B in range(-Smax, Smax + 1):
            values[An + 3 * B ** n].append((A, B))
    for pairs in values.values():
        for i in range(len(pairs)):
            for k in range(i + 1, len(pairs)):
                (A, B), (C, D) = pairs[i], pairs[k]
                S = max(abs(A), abs(B), abs(C), abs(D))
                assert S >= 2 and S ** n <= 7 * (S - 1) ** n and n < 2 * S, (n, pairs[i], pairs[k])
                count += 1
                by_n[n] += 1
                if best is None or n / S > best[0]:
                    best = (n / S, n, pairs[i], pairs[k])
print(f"integer form: odd n <= {nmax}, absolute values <= {Smax}: {count} coincidences "
      f"(A, B) != (C, D), all with S^n <= 7 (S - 1)^n and n < 2 S")
print("  odd exponents with a coincidence:", sorted(n for n, c in by_n.items() if c > 0),
      "; numbers of coincidences:", [by_n[n] for n in sorted(by_n) if by_n[n] > 0])
print(f"  largest ratio n / S: {best[0]:.3f}, for n = {best[1]}: {best[2]} and {best[3]}")

# rational form
reps = [(a, b, q) for q in range(1, m + 1) for a in range(-m, m + 1) for b in range(-m, m + 1)
        if gcd(gcd(a, b), q) == 1]
count_r = 0
largest_n = 0
for n in range(1, 2 * m * m + 2, 2):
    values = defaultdict(list)
    for (a, b, q) in reps:
        values[Fraction(a ** n + 3 * b ** n, q ** n)].append((a, b, q))
    for rs in values.values():
        for i in range(len(rs)):
            for k in range(i + 1, len(rs)):
                (a, b, q), (a2, b2, q2) = rs[i], rs[k]
                # different primitive representations represent different pairs
                assert (Fraction(a, q), Fraction(b, q)) != (Fraction(a2, q2), Fraction(b2, q2))
                M, M2 = max(abs(a), abs(b), q), max(abs(a2), abs(b2), q2)
                assert n < 2 * M * M2, (n, rs[i], rs[k])
                count_r += 1
                largest_n = max(largest_n, n)
print(f"rational form: odd n <= {2 * m * m + 1}, primitive representations with M <= {m} ({len(reps)} of them): "
      f"{count_r} coincidences between different pairs, all with n < 2 M M'; largest such n: {largest_n}")
print("all assertions passed")
