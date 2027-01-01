"""Non-load-bearing numerical cross-check of weighted tensor identities on R^2.
The convex quartic has two nonorthogonal directions, so the matrix jets
are not assumed to commute. No inequality below is certified by quadrature.
"""
import itertools, math
import numpy as np
from numpy.polynomial.legendre import leggauss
import sympy as s
x,y=s.symbols('x y', real=True); coords=(x,y)
V=(x*x+s.Rational(17,10)*y*y)/2+s.Rational(7,100)*x*y+s.Rational(3,50)*(x+s.Rational(3,5)*y)**4+s.Rational(7,200)*(s.Rational(3,10)*x-s.Rational(4,5)*y)**4
jets={}
for k in range(6):
 for i in range(k+1): jets[k,i]=s.lambdify([x,y],s.diff(V,x,k-i,y,i),'numpy')
def run(n):
 z,w=leggauss(n); U,VV=np.meshgrid(9*z,9*z,indexing='ij'); U=U.ravel(); VV=VV.ravel()
 wt=(np.outer(w,w)*81).ravel()*np.exp(-jets[0,0](U,VV));wt/=wt.sum()
 def T(k):
  out=np.empty((len(U),)+(2,)*k)
  for I in itertools.product(range(2),repeat=k):out[(slice(None),)+I]=jets[k,sum(I)](U,VV)
  return out
 b,A,B,C,D=(T(k) for k in range(1,6))
 LA=np.einsum('niijk->njk',C)-np.einsum('ni,nijk->njk',b,B)
 LB=np.einsum('niijkl->njkl',D)-np.einsum('ni,nijkl->njkl',b,C)
 def av(v):return wt@v/2
 e=np.einsum
 B12=av(e('nij,nkl,nika,njla->n',A,A,B,B,optimize=True))
 C1=av(e('nij,niklm,njklm->n',A,C,C,optimize=True))
 X=av(e('nijkl,nijm,nklm->n',C,B,B,optimize=True))
 W=av(e('nij,njk,nki->n',A,LA,LA,optimize=True))
 p3=av(e('njkl,nij,nikl->n',LB,A,B,optimize=True))
 Tm=e('nijk,nijl->nkl',B,B)
 d9=2*X+av(e('nij,nji->n',LA,Tm));d10=W-(C1+3*X+B12);d11=p3+C1+X
 comm=av(e('niab,niab->n', (K:=e('nij,najk->naik',A,B)-e('naij,njk->naik',B,A)),K))
 return d9,d10,d11,comm
for n in [90,140]:
 out=run(n);print(n,'weighted identities B.9/10/11 and mean-square commutator',out)
 if n==140:assert max(map(abs,out[:3]))<1e-8 and out[3]>1e-3

