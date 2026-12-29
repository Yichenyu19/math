"""Independent exact replay: Counter decks, full 4x4 Leibniz determinants.
No JS code or floating point. The cyclotomic coefficients are constructed
from the quotient (X^135-1)(X^9-1)/((X^45-1)(X^27-1)).
"""
from itertools import product, combinations, permutations
from collections import Counter
from math import comb
N=135
A=set(i*27+l*3 for i in range(5) for l in range(3))
D=set(i*45+l*3 for i in range(3) for l in range(3))
E=A|{(x+1)%N for x in D}
F=A|{(x+4)%N for x in D}
def deck(S):
    return Counter((x%3,y%3,z%3,(y-x)%N,(z-x)%N) for x,y,z in product(S,repeat=3))
T=deck(E)
assert T==deck(F) and sum(T.values())==13824 and len(T)==6046
assert all({(sign*x+t)%N for x in E}!=F for sign in (-1,1) for t in range(N))
print('Counter: equal colored deck, draws',sum(T.values()),'nonzero',len(T),'max bin',max(T.values()),'no dihedral map',flush=True)
# Monic division over Z; also obtain the exact cyclotomic reduction.
def mul(P,Q):
    R=[0]*(len(P)+len(Q)-1)
    for i,a in enumerate(P):
        for j,b in enumerate(Q): R[i+j]+=a*b
    return R
def Xk_minus_1(k):
    return [-1]+[0]*(k-1)+[1]
P=mul(Xk_minus_1(135),Xk_minus_1(9))
Q=mul(Xk_minus_1(45),Xk_minus_1(27))
phi=[0]*(len(P)-len(Q)+1)
for i in range(len(P)-1,len(Q)-2,-1):
    a=P[i]; shift=i-(len(Q)-1);phi[shift]=a
    for j,b in enumerate(Q): P[shift+j]-=a*b
assert not any(P) and len(phi)==73
assert [(i,a) for i,a in enumerate(phi) if a]==[(0,1),(9,-1),(27,1),(36,-1),(45,1),(63,-1),(72,1)]
low=[(i,a) for i,a in enumerate(phi[:-1]) if a]
def rem(poly):
    # sparse exact polynomial reduction (not a precomputed power basis).
    poly={i:a for i,a in poly.items() if a}
    while poly and max(poly)>=72:
        e=max(poly);a=poly.pop(e)
        for i,b in low:
            k=e-72+i;val=poly.get(k,0)-a*b
            if val:poly[k]=val
            elif k in poly:del poly[k]
    return poly
basismax=max(max(map(abs,rem({e:1}).values()),default=0) for e in range(N))
print('Phi_135 coefficients',[(i,a) for i,a in enumerate(phi) if a],'max monomial reduction coefficient',basismax,flush=True)
# The row representation is [H X^j,H X^-j,V,1].
# Precompute permutation signs; full determinant, independently of JS's 2-row Laplace expansion.
terms=[]
for perm in permutations(range(4)):
    sign=(-1)**sum(perm[i]>perm[j] for i in range(4) for j in range(i+1,4))
    terms.append((perm.index(0),perm.index(1),perm.index(2),sign))
def zero(rows):
    P={}
    for i,j,k,s in terms:
        ci,xi,hi,vi=rows[i];cj,xj,hj,vj=rows[j];ck,xk,hk,vk=rows[k]
        e=(xi-xj)%N
        P[e]=P.get(e,0)+s*hi*hj*vk
    return not rem(P)
for word,S in enumerate((E,F)):
    rows=[(x%3,x,sign*(52 if x%3==0 else 60),sign*(39 if x%3==0 else 25)) for x in sorted(S) for sign in (-1,1)]
    n=m=0
    for R in combinations(rows,4):
        if len({v[0] for v in R})==1:continue
        n+=1
        cnt=Counter((v[0],v[1]) for v in R)
        target=len(cnt)==2 and set(cnt.values())=={2} and len({v[0] for v in R})==2
        found=zero(R)
        assert found==target,(word,R,found)
        m+=found
    assert n==164115 and m==135
    print('word',word,'marks',len(rows),'mixed four sets',n,'exact antipodal planar',m,flush=True)
print('PASS independent exact fixture',flush=True)
