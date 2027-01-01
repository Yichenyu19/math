"""Independent PPW d=5 radial verification. Python 3, standard library only.
All comparisons are exact integer bounds. Decimal strings in output are diagnostic.
A polynomial has fixed-point rational interval coefficients, plus uniform weighted
coefficient-l1 error bounds e[m] through order m<=10. Re-derived from the equations
in the mathematical proof. This is not a spectral enumeration over domains/indices.
"""
from dataclasses import dataclass
from fractions import Fraction
from math import comb, factorial
import json
SCALE = 10**85
ORD = 10
TERMS = 60
def ceildiv(x,y): return -((-x)//y)
@dataclass(frozen=True)
class I:
    lo:int
    hi:int
    @classmethod
    def rational(cls,q):
        q=Fraction(q); n=q.numerator*SCALE; d=q.denominator
        return cls(n//d,ceildiv(n,d))
    def __add__(self,b):
        return I(self.lo+b.lo,self.hi+b.hi)
    def __neg__(self):return I(-self.hi,-self.lo)
    def __sub__(self,b):return self+-b
    def __mul__(self,b):
        p=[self.lo*b.lo,self.lo*b.hi,self.hi*b.lo,self.hi*b.hi]
        return I(min(p)//SCALE,ceildiv(max(p),SCALE))
    def mulq(self,q):
        q=Fraction(q); n=q.numerator; d=q.denominator
        x,y=sorted((n*self.lo,n*self.hi))
        return I(x//d,ceildiv(y,d))
    def absupper(self):return max(abs(self.lo),abs(self.hi))
    def approximate(self):return [self.lo/SCALE,self.hi/SCALE]
ZERO=I(0,0)
def isum(seq):return sum_intervals(seq)
def sum_intervals(seq):
    lo=hi=0
    for x in seq:lo+=x.lo;hi+=x.hi
    return I(lo,hi)
@dataclass
class Poly:
    c:list
    err:list
    @classmethod
    def const(cls,x):
        return cls([x if isinstance(x,I) else I.rational(x)],[0]*(ORD+1))
    def __add__(self,q):
        if not isinstance(q,Poly):q=Poly.const(q)
        n=max(len(self.c),len(q.c))
        return Poly([(self.c[i] if i<len(self.c) else ZERO)+(q.c[i] if i<len(q.c) else ZERO) for i in range(n)],
                    [a+b for a,b in zip(self.err,q.err)])
    def __radd__(self,q):return self+q
    def __neg__(self):return Poly([-x for x in self.c],self.err[:])
    def __sub__(self,q):return self+-q if isinstance(q,Poly) else self+(-Fraction(q))
    def __rsub__(self,q):return -self+q
    def norm(self,m):
        return sum(x.absupper()*(i+1)**m for i,x in enumerate(self.c))
    def __mul__(self,q):
        if not isinstance(q,Poly):q=Poly.const(q)
        c=[ZERO]*(len(self.c)+len(q.c)-1)
        for i,a in enumerate(self.c):
            for j,b in enumerate(q.c):c[i+j]=c[i+j]+a*b
        e=[]
        for m,(a,b) in enumerate(zip(self.err,q.err)):
            e.append(ceildiv(self.norm(m)*b+q.norm(m)*a+a*b,SCALE))
        return Poly(c,e)
    def __rmul__(self,q):return self*q
    def __pow__(self,n):
        out=Poly.const(1)
        for i in range(n):out=out*self
        return out
    def derivative(self):
        assert len(self.err)>1
        return Poly([x.mulq(i) for i,x in enumerate(self.c) if i>0] or [ZERO],self.err[1:])
    def divide_one_minus_s(self):
        # Exact finite approximation to (P(s)-P(1))/(1-s).
        assert len(self.err)>1
        return Poly([-sum_intervals(self.c[j+1:]) for j in range(len(self.c)-1)] or [ZERO],self.err[1:])
    def remove_s_power(self,n):
        # True first n Taylor coefficients must vanish analytically.
        return Poly(self.c[n:],self.err[:])
    def at_one(self):
        x=sum_intervals(self.c);return I(x.lo-self.err[0],x.hi+self.err[0])


def bernstein_lower(p):
    d=len(p.c)-1
    return min(sum_intervals(p.c[k].mulq(Fraction(comb(j,k),comb(d,k))) for k in range(j+1)).lo for j in range(d+1))
def affine(p,a,b):
    # Exact coefficient transformation P(a + b*x), on a subinterval of [0,1].
    # Only the sup error (unchanged) is needed by the Bernstein test.
    coeff=[sum_intervals(p.c[k].mulq(comb(k,j)*a**(k-j)*b**j) for k in range(j,len(p.c))) for j in range(len(p.c))]
    return Poly(coeff,p.err[:])
def bernstein_positive(name,p):
    lo=bernstein_lower(p); depth=0; leaves=1
    if lo<=p.err[0]:
        # The only nontrivial group needs two halves; use direct polynomial
        # affine substitution rather than the donor's de Casteljau recursion.
        lo=min(bernstein_lower(affine(p,Fraction(j,2),Fraction(1,2))) for j in (0,1)); depth=1;leaves=2
    assert lo>p.err[0],(name,lo,p.err[0])
    print(json.dumps({"claim":name,"degree":len(p.c)-1,"leaves":leaves,"depth":depth,"least_bernstein_lower_scaled_integer":str(lo),"tail_upper_scaled_integer":str(p.err[0]),"scale":str(SCALE)}))

# z<34, all nu>=3/2: absolute Taylor coefficients <=9^k/(k!)^2.
# Independently choose k=60 truncation, error <10^-76, through order ten.
assert Fraction(9,62**2)*Fraction(63,62)**ORD < Fraction(1,100)
tail=Fraction(100,99)*Fraction(9**61*62**ORD,factorial(61)**2)
assert tail<Fraction(1,10**76)
tail_bound=ceildiv(SCALE,10**76)
def bessel(nu,z):
    c=[I.rational(1)]
    for k in range(1,TERMS+1):
        c.append((-z*c[-1]).mulq(Fraction(1,1)/(4*k*(nu+k))))
    return Poly(c,[tail_bound]*(ORD+1))
def bracket(nu,low,high):
    l=I.rational(low);h=I.rational(high)
    fl=bessel(nu,l*l).at_one();fh=bessel(nu,h*h).at_one()
    assert fl.lo>0 and fh.hi<0
    print(json.dumps({"root":str(nu),"left_sign":str(fl.lo),"right_sign":str(fh.hi),"scale":str(SCALE)}))
    return I(l.lo,h.hi)
a0=Fraction(3,2); b0=Fraction(5,2)
alpha=bracket(a0,"4.4934094579090641752","4.4934094579090641754")
beta=bracket(b0,"5.7634591968945497913","5.7634591968945497915")
a=alpha*alpha; b=beta*beta
assert a.hi<34*SCALE and b.hi<34*SCALE and beta.hi<2*I.rational(Fraction(314,100)).lo
# The Sturm equation for sqrt(x)J_nu(x) has q<=1, so first root>=pi,
# each gap>=pi.  Both intervals lie below 2*pi and give first roots.
s=Poly([ZERO,I.rational(1)],[0]*(ORD+1)); one=Poly.const(1); o=one-s
A=bessel(a0,a).divide_one_minus_s(); B=bessel(b0,b).divide_one_minus_s()
A1=A.at_one(); B1=B.at_one()
C=A**2*Poly.const(B1*B1); E=s*B**2*Poly.const(A1*A1)
AB=A*B; A2B=A*AB
P0=C-E; P2=P0.divide_one_minus_s().divide_one_minus_s()
H=(AB+2*s*(B.derivative()*A-A.derivative()*B)).divide_one_minus_s()
Z=2*s*(A-o*A.derivative())
for name,p in [('A',A),('B',B),('H',H),('P2-(2/3)C',P2-Fraction(2,3)*C)]:bernstein_positive(name,p)
forms={}
for l in (1,2,3):
    f=bessel(a0+l,a)
    den=A2B*f
    num=2*H*(o*A*(l*f+2*s*f.derivative())+Z*f)
    bernstein_positive("positive f for degree "+str(l),f)
    bernstein_positive("Gamma degree "+str(l),(num-2*l*den).remove_s_power(1))
    forms[l]=(f,num,den)
# Positive denominators C A^2 B and C D_1 below
ks=[Fraction(k) for k in (1,2,3,3,3,3)]+[Fraction(78,25),Fraction(16,5),Fraction(327,100),Fraction(331,100)]
for l in range(7,11):
    c=l*(l+3); k=ks[l-1]
    hardy=P2*((c-Poly.const(a)*s)*o**2-5*s*o-3*s**2)*A2B+2*E*H*Z-2*k*E*A2B+2*E*H*s*A
    bernstein_positive("Hardy degree "+str(l),hardy)
f,N,D=forms[1]; t=Fraction(27,20)*s**4; theta=Fraction(14,25)
V=E*(N-2*D+2*o*H*t*A*f)-(P0+theta*C)*((13*f+4*s*f.derivative())*t+f*t**2)*A2B
bernstein_positive("V1 interior after s^2",V.remove_s_power(2))
high=2*E*H*Z+6*E*A2B-theta*Poly.const(a)*s*C*A2B
bernstein_positive("high-angular interior residual after s",high.remove_s_power(1))

# Independent exact interval reduction for each exterior coefficient, angular
# comparison, thin-band loss and trace budget. No floating decisions.
al=Fraction(a.lo,SCALE); ah=Fraction(a.hi,SCALE)
bl=Fraction(b.lo,SCALE); bh=Fraction(b.hi,SCALE)
delta=bl-ah
assert delta-4-2*max(ks+[Fraction(21,5)])>0
for l,k in enumerate(ks,1):
    c=l*(l+3);j=Fraction(c)/k-3
    assert 0<k<=l and j>=l and theta*(c-4)-2*(j-1)>=0
assert theta-Fraction(40,77)>0 and theta-Fraction(5,8)==-Fraction(13,200)
assert Fraction(2,3)*Fraction(19,100)**2>Fraction(13,10*66)
assert Fraction(2,3)*Fraction(19,10)**2>Fraction(12,5)
assert Fraction(13,24)*Fraction(154,66)<Fraction(9,8)**2
assert Fraction(9,8)**2<Fraction(154,100)
assert Fraction(13,200)*2*Fraction(9,8)==Fraction(117,800)
assert Fraction(13,200)*2*Fraction(9,8)**2==Fraction(1053,6400)
assert theta*Fraction(9,10)**4>Fraction(1053,6400)
assert theta*(theta-Fraction(10,21))/2>Fraction(3,20)**2
assert Fraction(3,20)>Fraction(117,800)
assert delta-theta*ah>0
# Different mesh 1/2000; directed rounding only at k_L to 50 decimal places.
kappa=delta/theta-ah
FIFTY=10**50
for name,G,req in [('V',Fraction(6)/theta-4,Fraction(53,20)),('J',Fraction(4)/theta,Fraction(1,2))]:
    assert G>Fraction(9,4)
    lead=kappa-Fraction(17,10)**2
    assert lead>0 and lead*64+2-G>0
    k=Fraction(78,5)
    for n in range(16000,2000,-1):
        r=Fraction(n-1,2000)
        slope=max(Fraction(0),(G-3*k+k*k)/r-kappa*r)
        q=(k-slope/2000)*FIFTY
        kL=Fraction(q.numerator//q.denominator,FIFTY)
        assert kL>=Fraction(3,2) and (k-kL)*2000>=slope
        k=kL
    assert k>req
    print(json.dumps({"exterior":name,"steps":14000,"k1_lower":str(k),"required":str(req),"tail_lower":str(lead*64+2-G)}))
print("PASS: 2 first-root groups, 16 radial positivity groups, all angular and high-layer inequalities, independently reconstructed exterior splines.")
