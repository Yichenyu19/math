"""Exact CRT certificate for the MFX prime-curve parametrization.
The companion mathematical theorem, not this finite computation, supplies
the symbolic-power failure. Q(omega) with omega^2+omega+1=0 is used.
Outputs the complete factored recipe for rational-curve parametrization.
"""
from fractions import Fraction as Q
from math import comb, prod
N,M=12,12
a=list(range(1,N+1))
# Pair (constant, omega coefficient), omega^2=-1-omega.
def add(x,y): return (x[0]+y[0],x[1]+y[1])
def neg(x): return (-x[0],-x[1])
def scale(c,x): return (c*x[0],c*x[1])
def mul(x,y): return (x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0]-x[1]*y[1])
def inv(x):
    norm=x[0]**2-x[0]*x[1]+x[1]**2
    assert norm
    return ((x[0]-x[1])/norm,-x[1]/norm)
zero,one,omega=(Q(0),Q(0)),(Q(1),Q(0)),(Q(0),Q(1))
roots=[one,omega,mul(omega,omega)]
points=[(one,zero,zero),(zero,one,zero),(zero,zero,one)]
points += [(one,u,v) for u in roots for v in roots]
C=[]
for x,y,z in points:
    d=add(add(x,scale(2,y)),scale(4,z))
    assert d!=zero
    C.append((mul(y,inv(d)),mul(z,inv(d))))
assert len(set(C))==N
# Truncated computations about each node: E_j(s)=Q_j(s)*R_j(s-a_j),
# Q_j(s)=prod_{l!=j}(s-a_l)^(M-1); R_j is reciprocal Taylor jet.
def tmul(x,y,m):
    z=[Q(0)]*m
    for i,xi in enumerate(x):
        for j,yj in enumerate(y[:m-i]): z[i+j]+=xi*yj
    return z
def tshift_pow(d,e,m):
    return [Q(comb(e,i)*d**(e-i)) if i<=e else Q(0) for i in range(m)]
def qjet(j,b,m):
    z=[Q(1)]+[Q(0)]*(m-1)
    for l in a:
        if l!=j: z=tmul(z,tshift_pow(b-l,M-1,m),m)
    return z
R=[]
for j in a:
    U=qjet(j,j,M-1)
    r=[1/U[0]]
    for i in range(1,M-1): r.append(-sum(U[k]*r[i-k] for k in range(1,i+1))/U[0])
    R.append(r)
    for b in a:
        q=qjet(j,b,M-1)
        shifted=[sum(r[k]*comb(k,i)*(b-j)**(k-i) for k in range(i,M-1)) for i in range(M-1)]
        e=tmul(q,shifted,M-1)
        assert e==[Q(int(j==b))]+[Q(0)]*(M-2)
gprime=[prod(j-l for l in a if l!=j) for j in a]
assert all(gprime)
# Thus f0=g=prod(s-j), f_i=g*sum_j C[j-1][i-1]*E_j (i=1,2).
# The 24 desired congruences modulo (s-j)^M follow directly by multiplying E_j mod (s-j)^(M-1) by g.
print("Verified 12 distinct directions, 144 CRT idempotent jets, and 12 nonzero g' values.")
print("f_i(s) = g(s) * sum_j c_ij Q_j(s) R_j(s-a_j), degrees <= 143.")
print("Directions c_1j,c_2j as Q(omega) pairs:",C)
for j,r in zip(a,R):
    print("Node",j,"reciprocal Taylor coefficients:",[str(x) for x in r])
