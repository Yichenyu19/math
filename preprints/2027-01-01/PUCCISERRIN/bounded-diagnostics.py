"""Bounded diagnostics for manuscript identities. No solver or symbolic certification of the main PDE theorem."""
from itertools import product
from math import prod, atan2, pi
import sympy as sp
import numpy as np
from numpy.polynomial import Polynomial

def sgn(x): return 1 if x > 0 else -1
def variation(v,e): return sum(v[i]*v[i+1]<0 for i in range(len(v)-1))+(e*v[-1]*v[0]<0)
# An independent edgewise sign calculation through any simultaneous zero pattern.
N=0
for k in range(1,6):
    m,e=2*k,(-1)**k
    for x in product((-1,0,1),repeat=m):
        if not any(x) or all(x): continue
        sides=[[],[]]
        for i in range(m):
            j=i; direction=1; h=0
            while not x[j]:
                if j==m-1: direction*=e
                j=(j+1)%m; h+=1
            sides[0].append(direction*x[j]*(-1)**h)
            sides[1].append(direction*x[j])
        v0,v1=map(lambda u:variation(u,e),sides)
        assert v0>=v1 and (v0-k)%2==0 and (v1-k)%2==0
        N+=1
print('Twisted-cycle zero patterns checked:',N)
# Telescoping of Hamiltonian, sign of integrated leading order.
for k in range(1,13):
    u=sp.symbols('u0:'+str(2*k+1))
    S=sum((-1)**(i-1)*u[i]*u[2*k-i] for i in range(1,k))+sp.Rational((-1)**(k-1),2)*u[k]**2
    DS=sum(sp.diff(S,u[i])*u[i+1] for i in range(2*k))
    assert sp.expand(DS-u[1]*u[2*k])==0
    integrated=-(-1)**k*(sum((-1)**(i-1)*(-1)**(k-i) for i in range(1,k))+sp.Rational((-1)**(k-1),2))
    assert integrated==k-sp.Rational(1,2)
print('Exact differentiated and integrated Hamiltonian identities: k=1,...,12')
# Solve a scaled polynomial in z^2 to avoid the poor scaling in the dimensional variable.
# These floating-point samples do not prove the spectral lemma.
C=R=0
for k in range(1,7):
    for n in [2*k+1,4*k,8*k,16*k,24*k]:
        a=(n-2*k)/2
        aa=np.asarray([a+2*j for j in range(k)])
        h=max(aa); b=aa/h
        P=Polynomial([1.])
        for aj in b: P*=Polynomial([aj*aj,-1])
        for f in [.1,.5,.91]:
            roots2=(P-f*P(0)).roots()
            roots=[]
            for z2 in roots2:
                u=np.sqrt(complex(z2)); roots.extend((u,-u))
            pos=sorted([z for z in roots if z.real>0],key=lambda z:z.real)
            assert len(pos)==k and abs(pos[0].imag)<1e-6
            d=pos[0].real
            rho=list(b)+list(-b)
            for z in roots:
                if abs(z.imag)<1e-7:
                    r=sum(t>z.real for t in rho); assert (r-k)%2==0
                    if abs(abs(z.real)-d)<1e-6: assert r==k
                    elif z.real>0: assert r<=k-2
                    else: assert r>=k+2
                    R+=1
                elif z.imag>0:
                    ph=sum(atan2(z.imag,z.real-t) for t in rho)/pi
                    j=round(ph); assert abs(j-ph)<2e-5 and (j-k)%2==0
                    if z.real>0: assert j<=k-2
                    else: assert j>=k+2
                    C+=1
print('Floating-point factor-phase samples: real modes',R,'nonreal conjugate pairs',C)

