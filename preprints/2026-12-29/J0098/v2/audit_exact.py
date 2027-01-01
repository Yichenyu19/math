"""Independent exact rational replay. No third-party Python packages."""
from fractions import Fraction as Q
from math import factorial
from functools import reduce
from collections import defaultdict
def rise(b,m):
    return reduce(lambda x,y:x*y,(b+j for j in range(m)),Q(1))
def S(nu,x,m):
    s=x*x/4
    return sum(((-1)**k*s**k/(factorial(k)*rise(nu+1,k)) for k in range(m+1)),Q(0))
def check(nu,x,m,sign):
    assert x*x/4 < 2*(nu+2)
    v=S(nu,x,m)
    assert sign*v>0
    if sign>0: assert m%2==1
    else: assert m%2==0
    return v
def lower(nu,x,m):
    check(nu,x,m,1)
    check(nu+1,x,3,1)
    # The cubic C_b is strictly decreasing because its derivative
    # is -1/b times a quadratic with min b/(2(b+1))>0.
    print(f'PASS first zero j_{{{nu},1}} > {x}')
def upper(nu,x,m):
    check(nu,x,m,-1)
    print(f'PASS first zero j_{{{nu},1}} < {x}')
lower(Q(1),Q(383,100),9); upper(Q(2),Q(257,50),10)
lower(Q(3,2),Q(22467,5000),11); upper(Q(5,2),Q(11527,2000),12)
assert Q(8,9)*Q(257,50)**4<3*Q(383,100)**4
assert Q(5,7)**5*Q(4,9)*Q(11527,2000)**10<Q(22467,5000)**10
# Optional auxiliary ground-to-angular ordering.
upper(Q(1),Q(4),8); lower(Q(2),Q(5),9)
upper(Q(3,2),Q(9,2),10); lower(Q(5,2),Q(11,2),11)
assert Q(18,16)*Q(4,5)**2<1
assert Q(28,25)*Q(9,11)**2<1
print('PASS n4/n5 comparisons, including ground trial')
P={(0,0):1000,(0,1):-1153,(0,2):565,(0,3):-151,(0,4):20,
   (1,0):-2311,(1,1):2295,(1,2):-917,(1,3):155,
   (2,0):2314,(2,1):-1847,(2,2):459,(3,0):-1232,(3,1):601,(4,0):293}
def mul(f,g):
    h=defaultdict(int)
    for (i,j),c in f.items():
        for (k,l),d in g.items():
            h[i+k,j+l]+=c*d
    return {ij:c for ij,c in h.items() if c}
def diff(f,i):
    out=defaultdict(int)
    for ij,c in f.items():
        if ij[i]:
            kl=list(ij);kl[i]-=1;out[tuple(kl)]+=c*ij[i]
    return out
def moment(i,j):
    return Q(6*factorial(i)*factorial(j+1),factorial(i+j+3))
def average(f,i=0,j=0):
    return sum((Q(c)*moment(k+i,l+j) for (k,l),c in f.items()),Q(0))
F=mul(P,{(0,0):1,(1,0):-1,(0,1):-1})
Ft,Fs=diff(F,0),diff(F,1)
A=average(mul(F,F),1,0)
X=average(mul(Ft,Ft),2,0)
Y=average(mul(Fs,Fs),1,1)
assert A>0
rq=4*(Q(9,16)*X+Q(4,3)*Y)/A
assert rq==Q(3727941649439,98229168453)
assert Q(775,24)<rq
lower(Q(2),Q(1027,200),11)
assert rq**3<3*Q(1027,200)**6
print('PASS n6 exact quotient',rq)
