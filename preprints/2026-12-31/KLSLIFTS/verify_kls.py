"""Exact rational audit of the finite witnesses and symmetric Bellman certificate.
The external analytic orbit/weighted Appell inequalities are not checked by this script.
"""
from fractions import Fraction as F
from math import factorial

# Exact moment bounds for tilted exponential or absolute Laplace.
k=10
a=F(1,10**20)
m=10**24
eps=F(1,10**4)
for r in range(21):
    bound=a*(F(factorial(r+k),factorial(r))+factorial(k))/(1-a*factorial(k))
    assert bound < eps

lo=lambda r: (1-eps)*factorial(r)
hi=lambda r: (1+eps)*factorial(r)
# Exponential: variance, covariance (monotone g), residual energy.
slo=lo(2)-hi(1)**2
shi=hi(2)-lo(1)**2
covhi=hi(11)+hi(10)*hi(1)
chi=covhi/slo
vlo=lo(20)-hi(10)**2-covhi**2/slo
Dhi=shi*(100*hi(18)+chi**2)
Rlo=vlo/Dhi
assert slo>0 and Rlo>F(37,10)
assert a*a*m*vlo>242
assert a*a*m*vlo/(1+a*a*m*vlo)>F(99,100)**2
# beta=1/R, quotient R+1-2R(1-eta)/(R+1)
assert Rlo+1-F(2,100)>F(468,100)
print("general witness: R > 3.7, eta > .99, C_P > 4.68")

# Symmetric odd polynomial residual.
slo=lo(2); shi=hi(2)
covhi=hi(11); chi=covhi/slo
vlo=lo(20)-covhi**2/slo
Dhi=shi*(100*hi(18)+chi**2)
Rlo=vlo/Dhi
assert Rlo>F(185,100)
assert a*a*m*vlo>242
assert a*a*m*vlo/(2+a*a*m*vlo)>F(99,100)**2
assert Rlo+1-F(2,100)>F(283,100)
print("symmetric witness: R > 1.85, eta > .99, C_P > 2.83")

# Exact donor t values in QuarticM48Profile20261020Data.lean,
# odd degrees d=3,5,...,47 and constant tail.
pairs=[
(314771609294857,50000000000000),
(136431053220889,25000000000000),
(41982563030853,10000000000000),
(45138000943411,12500000000000),
(19877542622767,6250000000000),
(142368284802563,50000000000000),
(258898515108441,100000000000000),
(14908762259003,6250000000000),
(13886739417639,6250000000000),
(208801112228601,100000000000000),
(197630177172593,100000000000000),
(47031422353803,25000000000000),
(35980066688253,20000000000000),
(10790868361169,6250000000000),
(83083644321913,50000000000000),
(40072358730117,25000000000000),
(154921710790449,100000000000000),
(149951297285469,100000000000000),
(145310986001539,100000000000000),
(140905592810501,100000000000000),
(138626849864259,100000000000000),
(67344739635293,50000000000000),
(131346497814977,100000000000000),
]
tail_fraction=(126653986822869,100000000000000)
H=100000
Q=1000000
S=10**12
N=4310
weights=[a*Q//b for a,b in pairs]
assert weights==[6295432,5457242,4198256,3611040,3180406,2847365,2588985,2385401,2221878,2088011,1976301,1881256,1799003,1726538,1661672,1602894,1549217,1499512,1453109,1409055,1386268,1346894,1313464]
tail=tail_fraction[0]*Q//tail_fraction[1]
assert tail==1266539
# Exact interval lower bound: floor S*r²*tail*(r-1); at each stage
# use left endpoint cost and right endpoint drop bound.
L=[S*tail*(H+i)**2*i//(Q*H**3) for i in range(N+1)]
assert S%(Q*H)==0
fac=S//(Q*H)
for w in reversed(weights):
    G=[]
    prefix=None
    for i in range(N+1):
        r=H+i
        if i:
            candidate=L[i-1]-fac*w*r
            prefix=candidate if prefix is None else min(prefix,candidate)
        value=L[i] if prefix is None else min(L[i], fac*w*r+prefix)
        G.append(r*r*value//(H*H))
    assert all(x>=0 for x in G)
    L=G
cost=F(L[-1],S)
B=F(889110106060429,5*10**15)
K=F(1216280801173157,10**14)
endpoint=1+K*F(10431,10000)
assert L[-1]==178369283473
assert cost>B
assert endpoint<F(136871,10000)
print("Bellman certificate:", cost, "> budget", B)
print("symmetric endpoint exact:", endpoint, "<", F(136871,10000))
