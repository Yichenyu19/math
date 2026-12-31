"""Independent finite sanity check of the complete-period CRT identity.

The manuscript's asymptotic proof is analytical and does not depend on this
finite check. Python 3.10+, standard library only.
"""
from math import gcd, lcm, isqrt
from fractions import Fraction as F
from itertools import combinations_with_replacement
for z,P in [(5,30),(10,60),(12,90)]:
    L=lcm(*range(1,z+1))
    primes=[p for p in range(2,z+1)
            if all(p%d for d in range(2,isqrt(p)+1))]
    bad=set()
    for p in primes:
        r=p
        while r<=z:
            r*=p
        bad.update(range(r,P+1,r))
    rough=[s for s in range(1,P+1) if s not in bad and s//gcd(s,L)>1]
    ks={s:s//gcd(s,L) for s in rough}
    assert all(gcd(k,L)==1 for k in ks.values())
    for a in (0,1):
        for alpha in (F(1,3),F(2,5),F(9,10)):
            seq={s:[int(((L*m-a)%s)*alpha.denominator<s*alpha.numerator)
                    for m in range(ks[s])] for s in rough}
            mu={s:F(sum(seq[s]),ks[s]) for s in rough}
            assert all(abs(mu[s]-alpha)<=F(1,ks[s]) for s in rough)
            pairs=0
            for s,t in combinations_with_replacement(rough,2):
                if gcd(ks[s],ks[t])!=1:
                    continue
                p=ks[s]*ks[t]
                assert sum(seq[s][m%ks[s]]*seq[t][m%ks[t]] for m in range(p))==p*mu[s]*mu[t]
                pairs+=1
    print(z,P,L,len(bad),len(rough),'coprime pairs per test',pairs)

