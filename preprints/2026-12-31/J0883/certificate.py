"""Exact rational certificate for D(3/8)>0 and L(3/8)<1.
Only Python standard library; no floating point is used for proof assertions.
"""
from fractions import Fraction as Q

def log_interval(n, terms=100):
    y = Q(n-1, n+1)
    lower = sum((2*y**(2*k+1)/Q(2*k+1) for k in range(terms)), Q(0))
    upper = lower + 2*y**(2*terms+1)/(Q(2*terms+1)*(1-y*y))
    return lower, upper

def linear_interval(coeff):
    lo=hi=Q(0)
    for n,a in coeff.items():
        l,u=log_interval(n)
        lo+=a*(l if a>=0 else u)
        hi+=a*(u if a>=0 else l)
    return lo,hi

L=linear_interval({7:Q(-7,4),3:Q(3,8),2:Q(1),11:Q(11,8)})
D=linear_interval({7:Q(-77,16),3:Q(45,32),2:Q(3),11:Q(77,32)})
assert Q(9968,10000)<L[0]<=L[1]<Q(997,1000)<1
assert 0<Q(296,10000)<D[0]<=D[1]<Q(297,10000)
assert Q(5,2)**3<16
print("PASS: 0.9968 < L(3/8) < 0.997; 0.0296 < D(3/8) < 0.0297.")
print("PASS: log(5/2) < (2/3) log(4).")
