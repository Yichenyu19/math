#!/usr/bin/env python3
"""Exact independent arithmetic check, no numeric integration or floating tests."""
from fractions import Fraction as Q
from math import factorial, comb, isqrt
import json
M=2000
B=10**12
K=10**6
N=10*M
fact=[factorial(j) for j in range(13)]
def ceildiv(a,b):
    assert a>=0 and b>0
    return (a+b-1)//b
def r8(n):
    # floor eighth root from three nested floor square roots.
    r=isqrt(isqrt(isqrt(n)))
    assert r**8<=n<(r+1)**8
    return r
def enclosure8(num,den):
    x=r8(num//den)
    return x,x+int(x**8*den!=num)
# Check pi by Machin's formula with rigorous alternating sums.
def atanh_series(z,count):
    return 2*sum((z**(2*j+1)/(2*j+1) for j in range(count)),Q(0))
def atan_bounds(q,n):
    z=Q(1,q)
    s=sum(((-1)**j*z**(2*j+1)/(2*j+1) for j in range(n)),Q(0))
    t=s+(-1)**n*z**(2*n+1)/(2*n+1)
    return min(s,t),max(s,t)
a0,a1=atan_bounds(5,8)
b0,b1=atan_bounds(239,3)
pi0,pi1=16*a0-4*b1,16*a1-4*b0
assert Q(31415,10000)<pi0<pi1<Q(31416,10000)
assert Q(797,1000)**2<2/pi1 and 2/pi0<Q(798,1000)**2
# Independent exact high-order and logarithmic inequalities.
S9=sum((Q(comb(2*(9-k),9-k),4**(9-k))*Q(comb(2*k,k),4**k)*Q(1,3)**k for k in range(10)),Q(0))
assert S9==Q(290747,1259712)==Q(1190899712,5159780352)
assert 4*S9**2<3*Q(517,1000)**4
H20=sum((Q(1,j) for j in range(1,21)),Q(0))
assert H20<Q(3598,1000)
assert atanh_series(Q(19,21),40)>Q(2995,1000)
z=Q(1,3)
assert atanh_series(z,5)+2*z**11/(11*(1-z*z))<Q(694,1000)
assert Q(3598,1000)-Q(2995,1000)-Q(1,42)<Q(58,100)
assert sum(((-Q(637,1000))**j/factorial(j) for j in range(6)),Q(0))>Q(526,1000)
# Independent form of Hermite coefficients.
P={d:[0]*(d+1) for d in range(2,9)}
for d in P:
    for j in range(d//2+1):
        P[d][d-2*j]=(-1)**j*fact[d]//(2**j*fact[j]*fact[d-2*j])
    assert sum(map(abs,P[d]))<=764
# Rigorous exp bound using a direct rational truncated series,
# with weight scaling and each outward rounding checked.
def weight(i):
    u=i*i
    V=128*M*M
    assert 0<=u<=V
    powers_u=[u**k for k in range(13)]
    powers_v=[V**k for k in range(13)]
    def tay(m):
        n=sum((-1)**k*powers_u[k]*powers_v[m-k]*(fact[m]//fact[k]) for k in range(m+1))
        den=powers_v[m]*fact[m]
        return n,den
    n0,d0=tay(11)
    n1,d1=tay(12)
    assert n0>=0 and n0*d1<=n1*d0
    l,h=(B*n0)//d0,ceildiv(B*n1,d1)
    for _ in range(6):
        l,h=(l*l)//B,ceildiv(h*h,B)
    assert 0<=l<=h<=B
    return l,h
# Integer interval Horner using all four interval products.
def abs_poly_upper(d,i):
    a,b=i,i+1
    lo=hi=P[d][-1]
    den=1
    for c in reversed(P[d][:-1]):
        products=(lo*a,lo*b,hi*a,hi*b)
        den*=M
        lo,hi=min(products)+c*den,max(products)+c*den
        assert lo<=hi
    return max(abs(lo),abs(hi)),den
# Exactly N=20000 cells. Direct checks use signed integer arithmetic only.
S={d:[0]*4 for d in range(2,9)}
Sg=[0]*3
_,upper_weight=weight(0)
for i in range(N):
    lower_next,upper_next=weight(i+1)
    for d in range(2,9):
        a,den=abs_poly_upper(d,i)
        _,root=enclosure8(a*a*K**8,den*den*fact[d])
        for k in range(1,5):
            S[d][k-1]+=upper_weight*root**k
    root,_=enclosure8(i*i*K**8,M*M)
    for k in range(1,4):
        Sg[k-1]+=lower_next*root**k
    upper_weight=upper_next
assert Q(8,3)**50>10**21
assert Q(765*10**8,5*10**21)<Q(1,10**9)
threshold_u=[851,759,706,687]
threshold_l=[881,819,794]
U=[Q(t,1000) for t in threshold_u]
L=[Q(t,1000) for t in threshold_l]
for d in range(2,9):
    for k in range(1,5):
        bound=Q(798*S[d][k-1],1000*M*B*K**k)+Q(1,10**9)
        assert bound<U[k-1],('Hermite upper failed',d,k)
for k in range(1,4):
    bound=Q(797*Sg[k-1],1000*M*B*K**k)
    assert bound>L[k-1],('Gaussian lower failed',k)
assert U[0]**4<Q(526,1000)
assert U[1]**2<L[0]**4
assert U[2]**4<L[1]**6
assert U[3]**3<L[2]**4
print(json.dumps({"status":"PASS","cells":N,"hermite_upper_checks":28,
                  "gaussian_lower_checks":3,"elementary_bounds_pass":True,
                  "S9":str(S9),"sum": [[str(x) for x in S[d]] for d in range(2,9)],
                  "Sg":[str(x) for x in Sg]},indent=2))
