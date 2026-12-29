#!/usr/bin/env python3
"""Orthogonal exact checks of the companion certificate (stdlib only).

1. Read its integer power-basis numerator P and prove its algebraic identity
   with the F/g expression on a 41 x 41 integer tensor grid (unisolvence).
   The independent direction evaluation uses 1-variable Laurent products,
   never the original symbolic trivariate recurrence.
2. Recompute Bernstein positivity on the claimed dyadic rectangles by direct
   affine power-basis substitutions and monomial-to-Bernstein conversion;
   no de Casteljau subdivision is used for these positivity checks.
"""
from pathlib import Path
from math import comb,lcm
from fractions import Fraction
from functools import lru_cache
import runpy
import sys
from collections import defaultdict

cert=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().with_name('verify_positivity.py')
ns=runpy.run_path(str(cert))
P=ns['Q']
coeff=ns['COEFF']
E=[(i,j,10-i-j) for i in range(11) for j in range(11-i)]
assert len(coeff)==66 and all(i+j<=40 for i,j in P)

# Real/imaginary pair arithmetic (unbounded integers, no floats).
def mul(a,b):
    return a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0]

def add(a,b):
    return a[0]+b[0], a[1]+b[1]

def power_evaluation(x,y):
    a=(1+x*x-y*y,2*x*y,-2*y)
    b=(2*x*y,1-x*x+y*y,2*x)
    n=(2*y,-2*x,1-x*x-y*y)
    # A coefficient array at homogeneous degree m is indexed by j=0..m,
    # with Laurent exponent m-2*j; the arrays below are integer numerators.
    plus=tuple(zip(a,(-v for v in b)))
    minus=tuple(zip(a,b))
    @lru_cache(None)
    def product(i,j,k):
        ex=[i,j,k]
        if i+j+k==0:return ((1,0),)
        r=next(p for p in range(3) if ex[p])
        ex[r]-=1
        parent=product(*ex)
        out=[(0,0)]*(i+j+k+1)
        for h,value in enumerate(parent):
            out[h]=add(out[h],mul(value,plus[r]))
            out[h+1]=add(out[h+1],mul(value,minus[r]))
        return tuple(out)
    F=[(0,0)]*11
    G=[(0,0)]*10
    for c,ex in zip(coeff,E):
        for j,(a0,b0) in enumerate(product(*ex)):
            F[j]=add(F[j],(c*a0,c*b0))
        for r,k in enumerate(ex):
            if k:
                pred=list(ex);pred[r]-=1
                m=2*c*k*n[r]
                for j,(a0,b0) in enumerate(product(*pred)):
                    G[j]=add(G[j],(m*a0,m*b0))
    wF={2:0,4:720,6:-480,8:2880,10:-1440}
    wG={3:-30,5:-10,7:-20,9:-12}
    def norm2(z):return z[0]*z[0]+z[1]*z[1]
    return sum(w*norm2(F[(10-j)//2]) for j,w in wF.items()) + sum(w*norm2(G[(9-j)//2]) for j,w in wG.items())

def eval_poly(P,x,y):
    xx=[x**j for j in range(41)]
    yy=[y**j for j in range(41)]
    return sum(v*xx[i]*yy[j] for (i,j),v in P.items())

for x in range(-20,21):
    for y in range(-20,21):
        assert eval_poly(P,x,y)==power_evaluation(x,y), (x,y)
print('Exact numerator identity: all 1681 points; deg_x,deg_y <= 40 => identical.',flush=True)

# Recheck the explicitly listed full leaf partition.  None of the sign
# calculation below depends on the original subdivision routine.
d=40
D=lcm(*(comb(d,i) for i in range(d+1)))
leaves='000 0010 0011 010 0110 0111 1000 1001 101 11000 11001 1101 111'.split()
assert len(leaves)==13
assert sum(Fraction(1,2**len(p)) for p in leaves)==1
assert not any(a.startswith(b) for a in leaves for b in leaves if a!=b)

# Since all endpoints are dyadic, express x=(Ax+Bx*X)/Cx and
# y=(Ay+By*Y)/Cy. Pass the common positive Cx^d*Cy^d scale.
def bounds(path):
    a=[Fraction(-1),Fraction(-1)]
    b=[Fraction(1),Fraction(1)]
    for depth,ch in enumerate(path):
        h=depth%2
        mid=(a[h]+b[h])/2
        if ch=='0':b[h]=mid
        else:a[h]=mid
    return a,b

def affine(A,B,C):
    return [[comb(i,k)*A**(i-k)*B**k*C**(d-i) for k in range(i+1)] for i in range(d+1)]

denoms=[]
for p in leaves:
    a,b=bounds(p)
    width=[b0-a0 for a0,b0 in zip(a,b)]
    C=[lcm(a0.denominator,w.denominator) for a0,w in zip(a,width)]
    aint=[int(q*c) for q,c in zip(a,C)]
    bint=[int(q*c) for q,c in zip(width,C)]
    ax=affine(aint[0],bint[0],C[0]); ay=affine(aint[1],bint[1],C[1])
    H=defaultdict(int)
    for (i,j),v in P.items():
        for k,z in enumerate(ax[i]):
            H[k,j]+=v*z
    J=defaultdict(int)
    for (i,j),v in H.items():
        for k,z in enumerate(ay[j]):
            J[i,k]+=v*z
    beta=[[comb(k,i)*(D//comb(d,i)) for i in range(k+1)] for k in range(d+1)]
    T=[[sum(J[i,j]*beta[k][i] for i in range(k+1)) for j in range(d+1)] for k in range(d+1)]
    U=[[sum(T[i][j]*beta[k][j] for j in range(k+1)) for k in range(d+1)] for i in range(d+1)]
    mn=min(min(row) for row in U)
    assert mn>0, p
    denominator=C[0]**d*C[1]**d*D*D
    denoms.append(Fraction(mn,denominator))
    print('Strictly positive all 1681 Bernstein coefficients in box',p,a,b)
mn=min(denoms)
print('Independent direct-affine positivity: 13 closed dyadic boxes, exact positive lower bound.')
print('Leaf paths:',','.join(leaves))
print('Integer lower bound on P:',mn.numerator//mn.denominator)
