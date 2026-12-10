# Brute-force sanity check of the structural claims used in the sharpened bound (experiment 007,
# revision 2).  Written during the audit of revision 1, before the Lean proof; kept as a second,
# independently written script next to check_sharp.py.  Standard library only.
# For v(a^n+3b^n)=u q^n, gcd(a,b,q)=1, gcd(u,v)=1, a,b,u != 0, e=gcd(a,b):
#   (1) v | q^n,  (2) e^n | u,  (3) g=gcd(v a^n,3 v b^n,u q^n) = v e^n delta, delta in {1,3},
#   (4) the reduced triple has radical <= (3/delta) |a1 b1| rad(w) and rad(w) | rad(u1 q),
#   (5) "abc-free" inequality chain:  max(|a|^n,3|b|^n) <= e^n*delta*c0 and q^n = v e^n |w| / |u|,
#   (6) with any K, eps such that c0 <= K rad^(1+eps) holds for this triple, the final bound
#       M^n <= 3^(1+eps) K |u|^eps max(|u|,v) M^(3+3 eps) holds (checked with the triple's own
#       minimal K at eps=1, i.e. K0=c0/rad^2).
from fractions import Fraction
from math import gcd
from itertools import product
def rad(n):
    n=abs(n); out=1; p=2
    while p*p<=n:
        if n%p==0:
            out*=p
            while n%p==0: n//=p
        p+=1
    return out*n if n>1 else out
cnt=0
for n,a,b,q in product(range(2,9), range(-9,10), range(-9,10), range(1,10)):
    if a==0 or b==0 or gcd(gcd(a,b),q)!=1: continue
    z=Fraction(a**n+3*b**n, q**n); u,v=z.numerator,z.denominator
    if u==0: 
        assert n==1; continue
    e=gcd(a,b); a1,b1=a//e,b//e; w=a1**n+3*b1**n
    assert q**n % v==0 and u % e**n==0
    u1=u//e**n; assert v*w==u1*q**n
    delta=gcd(a1**n,3*b1**n); assert delta in (1,3) and delta==(3 if a1%3==0 else 1)
    g=gcd(gcd(v*a**n,3*v*b**n),u*q**n); assert g==v*e**n*delta
    assert (3*abs(u)*v)%g==0
    A,B,C=a1**n//delta,3*b1**n//delta,w//delta
    assert A+B==C and gcd(A,B)==1
    R=rad(A*B*C); c0=max(abs(A),abs(B),abs(C))
    assert R <= (3//delta)*abs(a1*b1)*rad(w) and (rad(u1*q))%rad(w)==0
    M=max(abs(a),abs(b),q); H=max(abs(u),v)
    assert max(abs(a)**n,3*abs(b)**n,e**n*abs(w))==e**n*delta*c0
    # exact rational check of the final chain at eps=1 with K0=c0/R^2:
    K0=Fraction(c0,R*R)
    assert M**n <= 9*K0*abs(u)*max(abs(u),v)*M**6, (n,a,b,q)
    # the bound of revision 1 (27 K H^6) and the sharpened one (9 K H^2), before cancelling M^6:
    assert M**n <= 27*K0*H**6*M**6 and M**n <= 9*K0*H**2*M**6
    cnt+=1
print("checked",cnt,"cases: all structural claims and the eps=1 chain M^n <= 9 K0 |u| max(|u|,v) M^6 hold")
