#!/usr/bin/env python3
"""Exact finite comparisons for 'The EHZ volume bound for affine products of Euclidean balls'.
No dependencies beyond Python 3.8+ stdlib. Do not run with -O.
All tests are strict inequalities; known/proved analytic exceptions are listed explicitly.
"""
from fractions import Fraction as Q
from math import factorial as fac, prod
if not __debug__: raise RuntimeError("Use Python without -O")
lo=Q(314159,100000); hi=Q(314160,100000)
# Machin identity pi/4=4 atan(1/5)-atan(1/239); alternating intervals.
def atan_bounds(x):
    t=sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(8))
    return t,t+x**17/17
u,v=atan_bounds(Q(1,5)); w,z=atan_bounds(Q(1,239))
assert lo<16*u-4*z<=16*v-4*w<hi
a=16/lo**2
def g(d): # upper bound for Gamma(1+d/2)^4
    if d%2==0:return fac(d//2)**4
    k=(d+1)//2;return (Q(fac(2*k),4**k*fac(k)))**4*hi**2
def parts(m,r=1):
    if m==0:yield ();return
    for i in range(r,m+1):
        for p in parts(m-i,i):yield(i,)+p
def automatic(n,D):
    l=D.count(1);ds=D[l:];k=len(ds);c=Q(21,32) if l>=6 else Q(2,3) if l>=3 else 1
    rhs=(a*(c*(l-1)+k))**l if l else 1
    for i,d in enumerate(ds):
        rhs*=(Q(2*(d//2),d)+a*(Q(l,d)+sum(min(1,Q(e,d)) for j,e in enumerate(ds) if i!=j)))**d
    return Q(fac(n)**4,prod(g(d) for d in D))>rhs
exceptions={
    2:[(1,)*4,(1,1,2),(2,2)],
    3:[(1,1,1,1,2),(1,1,2,2),(2,2,2),(3,3)],
    4:[(1,1,2,2,2),(2,2,2,2),(4,4)],
    5:[(1,1,2,2,2,2),(2,2,2,2,2)],
    6:[(2,)*6],7:[],8:[]}
for n,total in zip(range(2,9),[5,11,22,42,77,135,231]):
    ps=list(parts(2*n)); assert len(set(ps))==len(ps)==total
    bad=[d for d in ps if len(d)>1 and not automatic(n,d)]
    assert bad==exceptions[n],(n,bad)
    print(f'n={n}: {total} partitions, {len(bad)} residual rows.',bad)
for d in range(1,18):
    q=int(d>1)+a*(Q(18,d)-1)
    assert Q(fac(9)**(2*d),g(d)**9)>q**(9*d)
# derivative constant; log(10)<2.303 by positive exponential series
v=Q(2303,1000);assert sum(v**j/fac(j) for j in range(15))>10
assert 1-(v+Q(9,10))/18>Q(82,100)>a/2
p,P=lo**2,hi**2
# Taylor window for both arc tests
assert (2*hi)**2<Q(19,10)**2*(16-P/2)
assert Q(1,12)-Q(19,10)**2/180-Q(19,10)**4/20160>Q(1,16)
assert (2*hi)**2<Q(17,10)**2*(16-P/5)
assert Q(1,24)-Q(17,10)**2/240>Q(1,40)
for d in (3,4):
    bound=16+Q(3,4)*2*(d//2)*P/d
    assert bound**d<Q(fac(d)**2)*lo**(2*d)/g(d)
# Mixed disks / intervals: strict scalar bounds in the paper.
assert 48**2*(32+Q(3,5)*P)<(96*lo)**2
assert (48-p/5)*(32+Q(11,40)*P)**2<(24*p)**2
assert (52+Q(1,5)*3*P/8)**4<(24*4*lo**3)**2
assert Q(336,5)**5<(120*4*lo**4)**2
for k in [5,6]:assert (16*(k-1))**k<(fac(k)*lo**k)**2
assert (48+(P-Q(21,10)**2)/16)**2<24*p**2
assert (48+P/16-(16*Q(26,100)-Q(21,10)**2/2)/4)**2<24*p**2
# 1/(2sqrt(3))-1/48>13/50, endpoint bounds for the four-dimensional bidisc.
assert (Q(13,50)+Q(1,48))**2<Q(1,12)
assert Q(21,400)>1/(2*p)
assert Q(458,100)**2<21 and Q(1414,1000)**2<2
assert (2*(lo-2)+2*Q(458,100))/5>hi/Q(1414,1000)
# Final three-disk residual: exact rational bounds for simultaneous arcs.
Ahi=hi/4; Alo=lo/4; tmax=Q(786,1000)
assert Ahi<tmax and 2*tmax==Q(1572,1000)
# sqrt(1-u^2/8) >= 1-(7/100)u^2 on the entire u interval.
u2=(2*tmax)**2; v=Q(7,100)
assert 1-v*u2>0 and 2*v-Q(1,8)>=v*v*u2
assert 1-Ahi*Ahi/2>Q(83,100)**2
assert Q(866,1000)**2<Q(3,4)
assert v*v*Q(3,4)<Q(61,1000)**2
assert 3*Q(866,1000)-Q(9,4)==Q(348,1000)
assert Q(1,27)-Q(61,1000)*Q(4,3)>-Q(45,1000)
assert -Q(61,1000)*Q(2,3)>-Q(41,1000)
# After expansion and t^2 <= tmax*t.
assert Q(348,1000)-Q(45,1000)*(3*tmax)**2>Q(97,1000)
assert (Q(45,1000)*6-Q(86,1000))*tmax>Q(144,1000)
L0=Q(97,1000); L1=Q(144,1000)
assert 0<L0 and L0+L1*tmax<Q(211,1000)
assert Q(166,100)-Q(211,1000)>Q(14,10)
for t in [Q(0),tmax]:
    assert t*t-Q(28,10)*(L0+L1*t)<Q(30,1000)
# Compare the normalized squared trace to the exact gamma/volume target.
assert Q(33019,10000)**3<36
assert Q(6,16)*lo**2*Q(33019,10000)>Q(1222,100)
assert (Q(12030,1000)/Q(1222,100))**3<Q(977,1000)**2
assert hi**2<10 and 1-Q(20,30**2)>Q(977,1000)
# Independent chief route audit: rational bounds for its endpoint estimates,
# retained as an additional check but NOT used in the TeX proof.
B=Q(8316,10000); c=Q(866025,1000000)
assert 1-Ahi*Ahi/2>B**2
assert 1-(2*Ahi-Q(3,10))**2/8>Q(893,1000)**2
assert c*c<Q(3,4)
assert 9*Q(3,4)*(1-Alo*Alo/2)<Q(9,4)**2
assert c*(B+2*Q(893,1000))>Q(9,4)
assert Ahi*Ahi<Q(617,1000)
assert 1-Ahi*Ahi/8>Q(96067,100000)**2
assert c*(B+2*Q(96067,100000))-Q(9,4)>Q(134,1000)
assert Q(3,4)*9<(Q(9,4)+Q(35,100))**2 and Q(35,100)<B
assert Q(617,1000)-4*B*Q(134,1000)+2*Q(134,1000)**2<Q(208,1000)
print("PASS: all partitions, the independent three-disk endpoint checks, and p >= 30 rounding.")
