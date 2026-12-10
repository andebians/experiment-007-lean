from fractions import Fraction
from math import gcd
from itertools import product


def rad(n):
    n = abs(n)
    assert n
    out, p = 1, 2
    while p * p <= n:
        if n % p == 0:
            out *= p
            while n % p == 0:
                n //= p
        p += 1
    return out * n


def check():
    count = zeros = 0
    for n, a, b, q in product(range(7, 12), range(-5, 6), range(-5, 6), range(1, 6)):
        if gcd(gcd(a, b), q) != 1:
            continue
        z = Fraction(a**n + 3*b**n, q**n)
        u, v = z.numerator, z.denominator
        M, H = max(abs(a), abs(b), q), max(abs(u), v)
        if not a or not b or not u:
            zeros += 1
            assert M**n <= 3*H
            continue
        A, B, C = v*a**n, 3*v*b**n, u*q**n
        g = gcd(gcd(A, B), C)
        assert A+B == C and 3*abs(u)*v % g == 0
        assert gcd(A//g, B//g) == 1
        # Factor only the small bases, not the giant powered terms.
        R = rad(3*abs(u)*v*abs(a*b)*q)
        assert R <= 3*abs(u)*v*M**3
        assert max(abs(A), abs(B), abs(C)) >= M**n
        count += 1
    for n in range(7, 20, 2):
        values = {a**n+3*b**n for a,b in product((-1,0,1), repeat=2)}
        assert values == set(range(-4, 5))
    print(f'checked {count} nonzero primitive cases, {zeros} zero-term cases, and 7 digit alphabets')

if __name__ == '__main__':
    check()