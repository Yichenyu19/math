"""Independent exact rational/fixed-point sign enclosure; no floating input.
Uses pi/4 = 2 atan(1/3)+atan(1/7), then reduce tau to a small
positive angle and use elementary Taylor inequalities at tau/p.
"""
from fractions import Fraction as F
from pathlib import Path
import sys
D=10**720
data=dict(line.strip().split("=") for line in Path(__file__).with_name("integers.txt").read_text().splitlines())
N,p=map(int,(data["N"],data["p"]))
assert p>10**200 and N>2
def enclosure(lo,hi=None):
    if hi is None: hi=lo
    lo,hi=F(lo),F(hi)
    return (lo.numerator*D//lo.denominator, -((-hi.numerator*D)//hi.denominator))
def add(x,y):return x[0]+y[0],x[1]+y[1]
def neg(x):return -x[1],-x[0]
def sub(x,y):return add(x,neg(y))
def mul(x,y):
    vals=[a*b for a in x for b in y]
    return min(vals)//D,-(-max(vals)//D)
def inverse(x):
    assert x[0]>0
    return D*D//x[1],-(-(D*D)//x[0])
def div(x,y):return mul(x,inverse(y))
def scale(x,k):
    return mul(x,enclosure(k))
def atan_bounds(q,m=1000):
    s=F(0)
    for j in range(m):
        s+=F((-1)**j,(2*j+1)*q**(2*j+1))
    next_=F((-1)**m,(2*m+1)*q**(2*m+1))
    return min(s,s+next_),max(s,s+next_)
a,b=atan_bounds(3);c,d=atan_bounds(7)
pi=enclosure(8*a+4*c,8*b+4*d)
tau=scale(pi,F(p,N))
u=sub(scale(pi,F(3,2)),tau)
assert 0<u[0]<u[1]<D//3
# Alternating Taylor series at u (u is positive and below 1/3).
def trig_small(x,sin):
    xx=mul(x,x)
    term=x if sin else enclosure(1)
    total=enclosure(0)
    for j in range(260):
        total=add(total,term if j%2==0 else neg(term))
        k=2*j+1 if sin else 2*j
        term=scale(mul(term,xx),F(1,(k+1)*(k+2)))
    assert term[0]>=0
    return total[0]-term[1],total[1]+term[1]
C=neg(trig_small(u,True)); S=neg(trig_small(u,False))
a=scale(tau,F(1,p))
a2=mul(a,a);a4=mul(a2,a2)
cos_lo=sub(enclosure(1),scale(a2,F(1,2)))
cos_hi=add(cos_lo,scale(a4,F(1,24)))
sinc_lo=sub(enclosure(1),scale(a2,F(1,6)))
sinc_hi=add(sinc_lo,scale(a4,F(1,120)))
A=div((cos_lo[0],cos_hi[1]),mul(tau,(sinc_lo[0],sinc_hi[1])))
Fv=scale(sub(mul(S,A),C),p*p)
delta=scale(mul(C,mul(S,S)),F(1,8))
def inside(x,l,h):
    assert F(x[0],D)>F(l) and F(x[1],D)<F(h)
inside(tau,"4.49","4.50")
inside(S,"-.977","-.975")
inside(Fv,".005775662442",".005775662443")
inside(delta,"-.025872784464","-.025872784463")
def rounded_out(x,digits):
    q=10**digits
    a=x[0]*q//D; b=-(-x[1]*q//D)
    def dec(k):
        sign="-" if k<0 else ""
        k=abs(k)
        return f"{sign}{k//q}.{k%q:0{digits}d}"
    return f"[{dec(a)}, {dec(b)}]"
print("PASS, independent exact arithmetic")
print("tau",rounded_out(tau,12))
print("p^2 F0",rounded_out(Fv,12))
print("C S^2/8",rounded_out(delta,12))
print("digits",len(str(N)),len(str(p)))
