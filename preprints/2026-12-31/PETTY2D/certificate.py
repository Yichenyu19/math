from fractions import Fraction as F
from math import comb
from functools import lru_cache

def a4(p):
    return 2*p*(p-2)/((p+2)*(p+4))
def a6(p):
    return a4(p)*(p-4)/(p+6)
def b(p): return 1-2/p
def C0(p): return 2/p-32/p**3
def C1(p): return 32*b(p)/p**2
def C2(p): return 16*(1+b(p))/p**2

@lru_cache(None)
def U(q,R):
    c=F(1); total=F(1)
    for j in range(1,61):
        c *= (q+j-1)*R/j
        if j%2==0:
            total += c*F(comb(j,j//2),2**j)
        elif j>=3:
            total += c*F(comb(j,(j-3)//2),2**j)
    return total/2+F(1,10**6)

def Wub(pl,ph,rl,R,k):
    a0=C0(ph); a1=C1(ph); a2=C2(pl)*(1-rl**2)
    t0=t1=t2=F(1); total=F(0)
    for j in range(1,61):
        t0*=(b(ph)+j-1)/j
        t1*=(b(pl)+j)/j
        t2*=(b(ph)+j+1)/j
        if j>=k and (j-k)%2==0:
            total+=(a0*t0-a1*t1+a2*t2)*R**(j-2)*F(comb(j,(j-k)//2),2**j)
    return total+F(1,10**6)

def ceil_sqrt_100000(q):
    lo,hi=0,10000
    while lo<hi:
        z=(lo+hi)//2
        if F(z*z,10**10)>=q: hi=z
        else: lo=z+1
    return F(lo,100000)

assert F(3,2)*comb(66,5)*F(3,5)**61 < F(1,10**6)
assert 6*comb(63,2)*F(3,5)**59 < F(1,10**6)
maxE=maxO=maxS=maxW=F(0); ncell=0
for i in range(100):
    pl=F(200+i,50); ph=F(201+i,50)
    dl=pl*(pl-2); dh=ph*(ph-2)
    bl,bh=b(pl),b(ph)
    Alo,Ahi=1+16/dl,1+16/dh
    Blo=1+36/dl
    be=a6(ph)*(6-pl)/(pl+8)
    rmax=a4(ph)
    for j in range(30):
        rl,R=F(j,50),F(j+1,50)
        if rl>=rmax: break
        S=ceil_sqrt_100000(a6(ph)**2*(1-(rl/rmax)**2))
        c=1-R-S-F(3,2)*be
        v=1-(S+F(3,2)*be)/(1-R)
        L=4*R+6*S+14*be
        assert c>0 and v>0
        Ds=bh*((2*Blo-(1+bl)*Ahi)*U(F(5,3),R)/v**2
             + ((1+bh)*(Alo-1)+(1+bh)*20*S/dl
                +(1+bh)*168*be/dl)*U(F(8,3),R)/v**3)
        Nmax=1+Alo*R+Blo*S+(F(3,2)+144/dl)*be
        Dc2=F(2,7)*bh**2*((1+bh)**2*Nmax**2*U(F(16,3),R)/v**6
                    +(Blo+1+100/dl)**2*U(F(10,3),R)/v**4)
        k=F(5,3)*L/c
        def ratio(E1,E2,cs):
            return ph/2*be/c**2*(E1/4+2/pl**2*(E2+2*k*cs+k*k*E1))
        E=ratio(F(1,2),F(32),F(4))
        O=ratio(F(1,7),F(100,7),F(10,7))
        Sd=(ph/2*Ds+ph**2*Dc2*be/2)*a6(ph)
        assert E<=F(2,5) and O<=F(3,20) and Sd<=F(49,50)
        maxE=max(maxE,E); maxO=max(maxO,O); maxS=max(maxS,Sd)
        for kf in (2,3):
            W=Wub(pl,ph,rl,R,kf)
            assert W<=F(7,5)
            maxW=max(maxW,W)
        ncell+=1
assert ncell==2421
def c1000(x): return (1000*x.numerator+x.denominator-1)//x.denominator
assert tuple(map(c1000,(maxE,maxO,maxS,maxW)))==(393,141,971,1356)
print(ncell, "exact rational cells verified",(393,141,971,1356))

