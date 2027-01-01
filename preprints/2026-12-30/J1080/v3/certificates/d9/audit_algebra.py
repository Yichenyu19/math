"""Independent shifted-coordinate Bernstein, exterior ray and far-constant certificates."""
from make_coeff import *
from fractions import Fraction as Q
from math import comb
import gzip
# Truncate only with weighted tail accounting by the triangle inequality.
def small(p,n=70):
 e=[x+sum(a.m()*(j+1)**m for j,a in enumerate(p.c[n:],n)) for m,x in enumerate(p.e)]
 return P(p.c[:n],e)
oldmul=P.__mul__;P.__mul__=lambda self,other: small(oldmul(self,other))
A=small(A);B=small(B);H=small(h);Ze=small(z);P2=small(p2)
def const(x):return P([k(x)],[0]*7)
def powp(p,n):
 y=One
 for _ in range(n):y=y*p
 return y
def div1(p):
 v=zero;arr=[]
 assert (sum(p.c,zero)).l<=p.e[0] and (sum(p.c,zero)).h>=-p.e[0]
 for x in reversed(p.c[1:]):v=v-x;arr.append(v)
 return P(arr[::-1],p.e[1:])
def check(n,p):
 d=len(p.c)-1; m=min(sum((p.c[i]*k(Q(comb(j,i),comb(d,i))) for i in range(j+1)),zero).l for j in range(d+1))-p.e[0]
 assert m>0,(n,m/S)
 print(n,'strict Bernstein gap >=',m/S)
def f_l(l):
 co=bcoef(7+2*l,a);return small(P([sum((co[j]*k(comb(j,i)*(-1)**i) for j in range(i,R+1)),zero) for i in range(R+1)],[10**20]*7))
check('A',A);check('B',B);check('eta/(1-s) numerator',H);check('p/(1-s)^2 -3/4 numerator',P2-const(Q(3,4))*A*A)
for l in range(1,5):
 F=f_l(l); D=A*A*B*F; N=Two*H*(T*A*(const(l)*F-Two*S0*F.d())+Ze*F)
 check('regular mode '+str(l),F)
 check('Gamma '+str(l),div1(N-const(2*l)*D) if l<=3 else N-const(Q(20,3))*D)
 if l==1:
  Tt=const(Q(13,10))*powp(S0,4)+const(Q(33,25))*powp(S0,8)
  inside=(const(9)*Tt-Two*S0*Tt.d()+Tt*Tt)*F-const(4)*S0*F.d()*Tt
  num=S0*B*B*(N-Two*D+Two*T*H*Tt*A*F)-(const(Q(1301,1000))*A*A-S0*B*B)*A*A*B*inside
  check('V1 tilted positive',div1(div1(num)))
# All exterior ray polynomials have none of the first solver's Bessel-coefficient dependencies.
# For the sharp potentials use lower V, upper a; substitution is pointwise monotone since p,A >=0.
from sympy.polys.rings import ring
from sympy.polys.domains import QQ
ring_,x=ring('y',QQ)
def rr(a,b=1):return QQ(a,b)
def ray(name,P):
 assert all(coef>=0 for coef in P.values()) and P[(0,)]>0, name
def polys(off):
 d=x+off;r=1+d; z=1+150*d*d;pnum=rr(27,8)*d*d;wn=z**2-pnum;dpn=rr(27,4)*d*(1-150*d*d);ddpn=rr(27,4)*(1-1200*d*d+67500*d**4)
 den=4*z**4*wn;p=4*pnum*z**2*wn;w=4*z**2*wn**2;rp=4*r*dpn*z*wn; A=p+rr(301,1000)*den
 a=rr(48831194,10**6); b=rr(66954311,10**6)
 V=w*((b-a)*r*r-8)-2*r*r*ddpn*wn-r*r*dpn**2-16*r*dpn*z*wn
 return r,den,p,w,rp,A,a,V
# coarse constants used below are certified by the directly bracketed refined roots.
assert a.h*10**6<48831194*S and b.l*10**6>66954311*S
r,den,p,w,rp,Ak,az,V=polys(0);ray('low exterior',V-p*az*r*r-rr(20,3)*w)
r,den,p,w,rp,Ak,az,V=polys(rr(1,4));ray('far exterior scalar',V-p*az*r*r-rr(9003,500)*den)
r,den,p,w,rp,Ak,az,V=polys(1);ray('far exterior vector',V-Ak*az*r*r)
r,den,p,w,rp,Ak,az,V=polys(7);kappa=4+rr(16,5)*r
for c,j in [(8,1),(0,0)]:ray('trace tail', Ak*(c-az*r**2+rr(16,5)*r-kappa**2+7*kappa)+V-2*j*w+rp*kappa)
r,den,p,w,rp,Ak,az,V=polys(2)
with gzip.open('slopes.txt.gz','rt') as src:
 for l in range(5,120):
  el,n,_,_=map(int,next(src).split());assert el==l
  for i in range(n):node,uu,vv=map(int,next(src).split())
  assert node==15000; u=rr(uu-10000,10**8);v=rr(vv-10000,10**8);c=l*(l+7)
  k=p*(c-az*r*r-u*u-7*u)+V-rp*u-rr(1,500)*w
  vres=Ak*(c-az*r*r-v*v-7*v)+V-rp*v+14*w
  ray('tail scalar',k);ray('tail determinant', k*vres-4*c*w*w)
 assert not src.read().strip()
print('Rational coefficients on shifted half-lines: low mode, two far bounds, two Riccati tails, 230 medium tail signs passed.')
t=Q(301,1000); u=Q(1,120);ff=Q(25,34);beta=Q(49,50)*(1+8*u);shift=Q(21,4)
assert 1-Q(49,14400)-(1+Q(9,500))*ff**2>Q(44,100)
assert Q(22,100)*Q(3,4)*400-Q(3,1000)>64
assert Q(49,50)*Q(3000,79)*Q(20,21)>shift
assert beta*ff<Q(77,100) and beta*Q(9,500)*ff**2<Q(11,1000) and 7*u*Q(77,100)<Q(45,1000)
assert t*(1-Q(49,15240)-Q(77,100)**2-Q(11,1000)-Q(45,1000))>Q(1,32)
ff=Q(5,14); assert 1-(1+Q(9,500))*ff**2-u/4-2*ff/100-2*u*ff>Q(85,100)
assert Q(85,100)*Q(27,8)*10000/(1+Q(150,16))**2>Q(9003,500)
assert beta*ff+shift*u<Q(418,1000) and beta*(Q(9,500)*ff**2+u/4)<Q(5,1000)
assert 2*Q(9,1600)*(u+Q(1,100))*Q(418,1000)<Q(1,10000)
assert t- Q(2,9)-Q(307,1000)*(Q(418,1000)**2+Q(5,1000))-Q(59,15240)-Q(1,10000)>0
print('Independent exact far-region constants passed.')
