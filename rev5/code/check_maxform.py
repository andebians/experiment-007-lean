#!/usr/bin/env python3
"""Experiment 007, revision 5: numerical checks and tables (exact arithmetic, deterministic).

1. Collisions: for odd n in {3, 5, 7}, all rational pairs (a/q, b/q) with gcd(a, b, q) = 1 and
   max(|a|, |b|, q) <= 30; values with two or more preimages are counted.
2. Small heights: for n in {5, ..., 9} the least height H(z) among the pairs with
   max(|a|, |b|, q) = M, for M <= 30, and the exponent log H / log M, beside the exponents that the
   abc bounds of the note guarantee for large heights ((n - 6)/2 at level j = 0, n - 3 in the limit).
3. The two branches with K = 1 at level j = 0 (that is, assuming c <= rad(abc)^2 for the triples
   that occur): M^n <= 3 H or M^(n-6) <= 9 H^2 for all pairs of part 1 with n in {7, 9}.
4. The example of Lean's `threshold_lower_bound`: (1/2)^n + 3 (1/2)^n = 2^(2-n), height 2^(n-2).
5. The exponent (j + 2)/(n (j + 1) - (3 j + 6)) of the radical branch, for n = 4..12, j = 0..5.
6. The sizes of the thresholds as iterated base-2 logarithms (closed forms, no evaluation).
"""
from fractions import Fraction
from math import gcd, log
import sys


def height(z):
    return max(abs(z.numerator), z.denominator)


def pairs(bound):
    for q in range(1, bound + 1):
        for a in range(-bound, bound + 1):
            for b in range(-bound, bound + 1):
                if gcd(gcd(abs(a), abs(b)), q) == 1:
                    yield a, b, q


def part1(bound=30):
    print("== 1. collisions, max(|a|,|b|,q) <= %d ==" % bound)
    for n in (3, 5, 7):
        seen = {}
        for a, b, q in pairs(bound):
            z = Fraction(a ** n + 3 * b ** n, q ** n)
            seen.setdefault(z, []).append((Fraction(a, q), Fraction(b, q)))
        coll = {z: v for z, v in seen.items() if len(v) > 1}
        line = "n=%d: %d pairs, %d values, %d values with >= 2 preimages" % (
            n, sum(len(v) for v in seen.values()), len(seen), len(coll))
        if coll:
            z = min(coll, key=lambda w: (height(w), w))
            line += "; least height %d: z=%s from %s" % (
                height(z), z, ", ".join("(%s, %s)" % p for p in sorted(coll[z])))
        print(line)


def part2(bound=30):
    print("== 2. least height H(z) at max(|a|,|b|,q) = M ==")
    for n in range(5, 10):
        best = {}
        for a, b, q in pairs(bound):
            m = max(abs(a), abs(b), q)
            z = Fraction(a ** n + 3 * b ** n, q ** n)
            h = height(z)
            if m not in best or h < best[m][0]:
                best[m] = (h, a, b, q)
        rows = []
        for m in (2, 4, 8, 16, 30):
            h, a, b, q = best[m]
            rows.append("M=%d: H=%d at (%d,%d,%d), log H/log M=%.3f" % (
                m, h, a, b, q, log(h) / log(m) if h > 1 else 0.0))
        print("n=%d (guaranteed for large heights: H >= M^e / const with e = %s at level j = 0, "
              "e -> %d as j grows)" % (n, Fraction(n - 6, 2) if n > 6 else "none", n - 3))
        for r in rows:
            print("  " + r)


def part3(bound=30):
    print("== 3. two branches at j = 0 with K = 1 ==")
    for n in (7, 9):
        bad = 0
        count = 0
        for a, b, q in pairs(bound):
            m = max(abs(a), abs(b), q)
            z = Fraction(a ** n + 3 * b ** n, q ** n)
            h = height(z)
            count += 1
            if not (m ** n <= 3 * h or m ** (n - 6) <= 9 * h * h):
                bad += 1
                print("violation", n, a, b, q)
        print("n=%d: %d pairs, %d violations" % (n, count, bad))


def part4():
    print("== 4. threshold_lower_bound example ==")
    for n in range(2, 13):
        z = Fraction(1, 2 ** n) + 3 * Fraction(1, 2 ** n)
        assert z == Fraction(4, 2 ** n) and height(z) == 2 ** (n - 2)
    print("n=2..12: (1/2)^n + 3(1/2)^n = 2^(2-n), height 2^(n-2): ok")


def part5():
    print("== 5. exponent of H in the radical branch: M <= 3^((j+2)/d) H^((j+2)/d) ==")
    print("n   " + " ".join("j=%d" % j for j in range(6)) + "   limit")
    for n in range(4, 13):
        cells = []
        for j in range(6):
            d = n * (j + 1) - (3 * j + 6)
            cells.append(str(Fraction(j + 2, d)) if d > 0 else "-")
        print("%-3d " % n + " ".join("%-6s" % c for c in cells) + "  " + str(Fraction(1, n - 3)))


def part6():
    print("== 6. thresholds, compared by their fourfold base-2 logarithm log2^(4) ==")
    for j in (0, 1, 3):
        w = 50 * 64000 * (j + 3)
        print("j=%d: announced T_3(%d): log2^(4) = log2(%d) = %.3f" % (
            j, 12 * j + 90, 12 * j + 90, log(12 * j + 90, 2)))
        print("     formal Kf_%d = 3^(2^(2^(3*2^%d))): log2^(4) = %d + log2(3) + (less than 2^-%d)"
              " = %.3f" % (j, w, w, w, w + log(3, 2)))
        print("     paper tow_6(%d*10^15): log2^(4) = 2^(2^(%d*10^15))" % (j + 2, j + 2))


def main():
    part1()
    part2()
    part3()
    part4()
    part5()
    part6()
    return 0


if __name__ == "__main__":
    sys.exit(main())
