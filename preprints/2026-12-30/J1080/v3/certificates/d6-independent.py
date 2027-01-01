"""Independent PPW d=6 radial verification. Python 3, standard library only.
All comparisons are exact integer bounds. Decimal strings in output are diagnostic.
A polynomial has fixed-point rational interval coefficients, plus uniform weighted
coefficient-l1 error bounds e[m] through order m<=10. Re-derived from the equations
in the mathematical proof. This is not a spectral enumeration over domains/indices.
"""
from dataclasses import dataclass
from fractions import Fraction
from math import comb, factorial
import json
SCALE = 10**80
ORD = 10
TERMS = 55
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
    def __post_init__(self):
        # Discard only after adding an outward weighted absolute coefficient
        # sum for every retained error order. Different cutoff from donor.
        if len(self.c)>131:
            self.err=[e+sum(x.absupper()*(j+1)**m for j,x in enumerate(self.c[131:],131)) for m,e in enumerate(self.err)]
            self.c=self.c[:131]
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


# z<41, nu>=2. Independent tail majorant through degree 55, weighted m<=10.
assert Fraction(11,57**2)*Fraction(58,57)**ORD < Fraction(1,50)
tail=Fraction(50,49)*Fraction(11**56*57**ORD,factorial(56)**2)
assert tail<Fraction(1,10**65)
tail_bound=ceildiv(SCALE,10**65)
def bessel(nu,z):
    c=[I.rational(1)]
    for k in range(1,TERMS+1):
        c.append((-z*c[-1]).mulq(Fraction(1,4*k*(nu+k))))
    return Poly(c,[tail_bound]*(ORD+1))
def bracket(nu,low,high):
    L=I.rational(low).lo; H=I.rational(high).hi
    def value(x):q=I(x,x);return bessel(nu,q*q).at_one()
    fl=value(L);fh=value(H);assert fl.lo>0 and fh.hi<0
    for i in range(60):
        m=(L+H)//2; fm=value(m)
        if fm.lo>0:L=m
        elif fm.hi<0:H=m
        else: break
    assert H-L<SCALE//10**29
    print(json.dumps({"root":nu,"left_sign":str(fl.lo),"right_sign":str(fh.hi),"refined_lo":str(L),"refined_hi":str(H),"scale":str(SCALE)}))
    return I(L,H)
alpha=bracket(2,"5.13562230184068255","5.13562230184068257")
beta=bracket(3,"6.38016189592398350","6.38016189592398352")
a=alpha*alpha;b=beta*beta
assert a.hi<41*SCALE and b.hi<41*SCALE and alpha.hi<2*I.rational(Fraction(314,100)).lo
assert beta.hi<alpha.lo+I.rational(Fraction(314,100)).lo
# Sturm: first zero and gaps >=pi; j_(3,1)>j_(2,1)
# by strict monotonicity of the radial Rayleigh quotient in the Bessel order.
s=Poly([ZERO,I.rational(1)],[0]*(ORD+1));o=1-s
A=bessel(2,a).divide_one_minus_s(); B=bessel(3,b).divide_one_minus_s()
A1=A.at_one(); B1=B.at_one()
C=A**2*Poly.const(B1*B1); E=s*B**2*Poly.const(A1*A1)
AB=A*B; A2B=A*AB
P0=C-E; P2=P0.divide_one_minus_s().divide_one_minus_s()
H=(AB+2*s*(B.derivative()*A-A.derivative()*B)).divide_one_minus_s()
Z=2*s*(A-o*A.derivative())
theta=Fraction(57,125)
for name,p in [('A',A),('B',B),('H',H),('P2-(3/4)C',P2-Fraction(3,4)*C)]:bernstein_positive(name,p)
def mode(l):
    f=bessel(2+l,a)
    D=A2B*f
    N=2*H*(o*A*(l*f+2*s*f.derivative())+Z*f)
    return f,N,D
for l,k in [(1,1),(2,2),(3,3),(4,Fraction(31,10))]:
    f,N,D=mode(l);bernstein_positive("positive f "+str(l),f)
    gap=N-2*k*D
    if l<=3:gap=gap.remove_s_power(1)
    bernstein_positive("Gamma "+str(l),gap)
def hardy(l,k):
    c=l*(l+4)
    return P2*((c-Poly.const(a)*s)*o**2-6*s*o-3*s**2)*A2B+2*E*H*Z-2*k*E*A2B+2*E*H*s*A
bernstein_positive("F Hardy 10",hardy(10,Fraction(17,5)))
f,N,D=mode(1); t=Fraction(39,25)*s**5
V=E*(N-2*D+2*o*H*t*A*f)-(P0+theta*C)*((16*f+4*s*f.derivative())*t+f*t**2)*A2B
bernstein_positive("V1 interior after s^2",V.remove_s_power(2))
high=2*E*H*Z+8*E*A2B-theta*Poly.const(a)*s*C*A2B
bernstein_positive("high angular residual after s",high.remove_s_power(1))
KN0=hardy(5,Fraction(3,100));KD=2*E*A2B
bernstein_positive("KN0",KN0)
for l in range(5,50):
    c=l*(l+4);f,N,D=mode(l)
    bernstein_positive("positive f "+str(l),f)
    slope=(f+f.derivative()).at_one()
    assert slope.lo>0
    m=max(2,(7*l+10)//20);T=Fraction(l,10)*s+Fraction(9*l,10)*s**m
    KN=KN0+(c-45)*P0*A2B
    Q=(P0+theta*C)*A2B*(f*((4+2*l)*T+2*s*T.derivative()-T**2)+4*s*f.derivative()*T)+E*(N-2*o*H*T*A*f)
    ED=E*D
    bernstein_positive("V cap "+str(l),(Q-2*l*ED).remove_s_power(1))
    bernstein_positive("V uncapped "+str(l),((Q+8*ED)*KN-2*c*ED*KD).remove_s_power(1))
    print(json.dumps({"endpoint_slope":l,"lower_scaled":str(slope.lo),"scale":str(SCALE)}))
# Exact scalar, vector, and two-ended high layer comparisons
delta=Fraction(b.lo-a.hi,SCALE); ah=Fraction(a.hi,SCALE)
assert delta-5>Fraction(93,10) and delta-theta*ah>0
for l,k in [(1,1),(2,2),(3,3),(4,Fraction(31,10))]:
    c=l*(l+4);j=Fraction(c)/k-4
    assert 0<k<=l and j>=l and theta*(c-5)-2*(j-1)>=0
assert 3*theta>(2*theta)**2
N=Fraction(10,17)-theta;Bi=theta-Fraction(4,11);Bo=theta-Fraction(40,93)
assert 0<N<Fraction(2,15) and Bi>0 and Bo>0
assert theta*Bi>Fraction(1,25) and Bi/theta>Fraction(9,64)
assert sum(Fraction(3**k,factorial(k)) for k in range(7))>19
assert Fraction(89,100)**5*Fraction(9,50)>Fraction(1,10)
assert theta*Bo>Fraction(1,100)
assert Fraction(3,4)*(1-Fraction(97,100)**2)**2>Fraction(21,5*2560)
assert Fraction(21,5)*Fraction(2700,2560)/(Fraction(3,4)*Fraction(197,100)**2)<Fraction(25,16)
assert Fraction(2700)*Fraction(11,100)**2>Fraction(21,4)**2
assert Fraction(2700)*Fraction(3,100)**2>Fraction(5,4)**2
assert Fraction(2,15)*Fraction(3,5)*Fraction(5,4)==Fraction(1,10)
assert Fraction(2,15)*Fraction(5,4)**2==Fraction(5,24)
assert theta*Fraction(97,100)**5>Fraction(5,24)
# Independent exact exterior comparison mesh 1/2000; floor on 10^50.
kappa=delta/theta-ah; FIFTY=10**50
for name,G,req in [('V',Fraction(7)/theta-5,Fraction(86,25)),('J',Fraction(5)/theta,Fraction(1))]:
    assert G>4
    lead=kappa-Fraction(11,5)**2
    assert lead>0 and lead*64+Fraction(15,4)-G>0
    k=Fraction(5,2)+Fraction(11,5)*8
    for n in range(16000,2000,-1):
        r=Fraction(n-1,2000);slope=max(Fraction(0),(G-4*k+k*k)/r-kappa*r)
        q=(k-slope/2000)*FIFTY;kL=Fraction(q.numerator//q.denominator,FIFTY)
        assert kL>=2 and (k-kL)*2000>=slope
        k=kL
    assert k>req
    print(json.dumps({"exterior":name,"steps":14000,"k1_lower":str(k),"required":str(req),"tail_lower":str(lead*64+Fraction(15,4)-G)}))
print("PASS: two refined first-root groups, 151 full-interval positivity tests, 45 endpoint slopes, all angular and two-ended high-layer constants, independently constructed exterior splines.")
