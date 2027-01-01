from fractions import Fraction as F
from itertools import permutations
class I:
 def __init__(self,a,b=None):self.lo=F(a);self.hi=F(a if b is None else b)
 def __add__(s,o):
  o=o if isinstance(o,I) else I(o);return I(s.lo+o.lo,s.hi+o.hi)
 __radd__=__add__
 def __neg__(s):return I(-s.hi,-s.lo)
 def __sub__(s,o):return s+-o if isinstance(o,I) else s+I(-o)
 def __rsub__(s,o):return I(o)+-s
 def __mul__(s,o):
  o=o if isinstance(o,I) else I(o);p=[a*b for a in [s.lo,s.hi] for b in [o.lo,o.hi]];return I(min(p),max(p))
 __rmul__=__mul__
 def inv(s):
  assert s.lo*s.hi>0;return I(1/s.hi,1/s.lo)
 def __truediv__(s,o):return s*(o if isinstance(o,I) else I(o)).inv()
 def __rtruediv__(s,o):return I(o)*s.inv()
 def __repr__(s):return f'({float(s.lo):.15g},{float(s.hi):.15g})'
def det(M):
 n=len(M);z=0
 for p in permutations(range(n)):
  sign=(-1)**sum(p[i]>p[j] for i in range(n) for j in range(i+1,n));c=sign
  for i in range(n):c=c*M[i][p[i]]
  z=z+c
 return z
def data(u):
 t=[u,I(F(1,20)),-1/u,I(-20)];M=[[-1/t[i] if i==j else 3/(t[i]-t[j]) for j in range(4)] for i in range(4)]
 B=[(-1)**j*det([[M[i][k] for k in range(4) if k!=j] for i in [1,2,3]]) for j in range(4)]
 A=[I(0) for _ in range(4)]
 for j in range(4):
  p=[I(1)]
  for k in range(4):
   if j==k: continue
   q=[I(0) for _ in range(len(p)+1)]
   for l,v in enumerate(p): q[l]+= -t[k]*v;q[l+1]+=v
   p=q
  for l,v in enumerate(p): A[l]+= -B[j]*v
 return det(M),B,A
def inside(i,a,b):return F(a)<i.lo<=i.hi<F(b)
a,b=F(201,250),F(8041,10000)
da,db=data(I(a))[0],data(I(b))[0]
d,B,A=data(I(a,b))
assert inside(da,'0.0002755','0.0002756')
assert inside(db,'-0.0001810','-0.0001809')
assert all(inside(i,l,h) for i,(l,h) in zip(B,[('-1.029','-1.028'),('.0928','.0931'),('-.656','-.654'),('-4.786','-4.782')]))
assert all(inside(i,l,h) for i,(l,h) in zip(A,[('1.343','1.347'),('7.715','7.735'),('34.300','34.315'),('6.373','6.376')]))
assert (A[2]*A[1]-A[3]*A[0]).lo>0
print('endpoints',da,db)
print('cofactors',B)
print('coefficients',A)
print('PASS exact rational intervals; printed floats are diagnostic only')
