#!/usr/bin/env python3
"""Exact finite sanity check of the signed identity and fractional weights.
This is not a substitute for the analytical proof."""
from fractions import Fraction as Q
from itertools import product
from math import prod
N=3
sets=list(range(1<<N))
def contained(u,s):return (u&s)==u
def card(s):return s.bit_count()
cases=0
exceptional=0
for p in [Q(1,10),Q(1,3),Q(1,2),Q(2,3),Q(9,10)]:
    mass=[p**card(s)*(1-p)**(N-card(s)) for s in sets]
    for fam in range(1,1<<len(sets)):
        D=[x for x in sets if fam>>x&1]
        mu=sum(mass[x] for x in D)
        # Independent formula for conditional means for all U, paired with alternating signs.
        b={}
        for U in sets:
            b[U]=(1-p)**card(U)*sum(
              (-1)**card(x&U)*p**card(x&~U)*(1-p)**(N-card(U)-card(x&~U))
              for x in D)
        assert b[0]==mu
        w={U:b[U]**2 for U in sets}
        assert sum(p**card(U)*w[U] for U in sets)<=mu
        assert sum(p**card(U)*w[U]/mu**2 for U in sets if U)<=(1-mu)/mu
        unions={x|y for x in D for y in D}
        for S in sets:
            if not any(contained(S,u) for u in unions):
                assert sum((-1)**card(U)*w[U] for U in sets if contained(U,S))==0
                assert sum(w[U]/mu**2 for U in sets if U and contained(U,S))>=1
                exceptional+=1
        cases+=1
print(f'PASS: N={N}, every nonempty family, five rational p values, {cases} family/density cases, {exceptional} exceptional subsets.')
