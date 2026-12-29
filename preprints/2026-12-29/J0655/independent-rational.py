"""Third exact check: frozenset lattice, rational ranks, brute permutations of subposets."""
from itertools import combinations, permutations
from math import factorial
from fractions import Fraction
import json
V=set(range(6))
edges={frozenset(e) for e in [(0,2),(0,4),(0,5),(1,2),(1,4),(1,5),(2,4),(3,4)]}
complete={frozenset(e) for e in combinations(V,2)}
allsets=[frozenset(s) for k in range(7) for s in combinations(sorted(V),k)]
def stable(S,E): return not any(e<=S for e in E)
def cap(E,first,scale):
    pos=[(first,)+tuple(scale*int(v in S) for v in range(6)) for S in allsets if stable(S,E)]
    return pos+[tuple(-x for x in v) for v in pos]
A=cap(edges,1,1)
B=cap(complete-edges,-1,2)
def dot(a,b): return sum(x*y for x,y in zip(a,b))
assert len(A)==32 and len(B)==34
assert all(abs(dot(a,b))==1 for a in A for b in B)
def rank(rows):
    """Exact rational echelon basis; no modular assumption."""
    basis={}
    for row in rows:
        a=[Fraction(v) for v in row]
        for j,b in sorted(basis.items()):
            if a[j]:
                c=a[j]; a=[x-c*y for x,y in zip(a,b)]
        if any(a):
            j=next(i for i,v in enumerate(a) if v)
            c=a[j]; basis[j]=[x/c for x in a]
    return len(basis)
def affdim(X,S):
    if not S: return -1
    a=min(S)
    return rank([tuple(x-y for x,y in zip(X[i],X[a])) for i in S if i!=a])
def lattice(X,Y):
    full=frozenset(range(len(X)))
    facets=[frozenset(i for i,x in enumerate(X) if dot(x,y)==1) for y in Y]
    assert len(set(facets))==len(Y)
    assert all(affdim(X,S)==6 for S in facets)
    assert affdim(X,full)==7
    faces={full}
    for F in facets:
        faces|={S&F for S in faces}
    ranks=[[] for _ in range(9)]
    for S in faces:
        ranks[affdim(X,S)+1].append(S)
    assert ranks[0]==[frozenset()] and ranks[8]==[full]
    count={frozenset():1}
    for r in range(1,9):
        count={S:sum(c for T,c in count.items() if T<=S) for S in ranks[r]}
    out=[len(L) for L in ranks]
    return out,count[full]
p,fp=lattice(A,B); q,fq=lattice(B,A)
assert p==[1,32,216,592,820,604,224,34,1] and q==p[::-1]
assert fp==fq==696384
# Two transitive posets; count induced linear extensions by permutations, not recurrence.
pg={ (0,2),(1,2),(0,4),(1,4),(2,4),(3,4),(0,5),(1,5)}
ph={ (0,1),(5,2),(0,3),(1,3),(2,3),(5,3),(5,4)}
for R,E in [(pg,edges),(ph,complete-edges)]:
    assert {frozenset(x) for x in R}==E
    assert all((x,z) in R for x,y in R for y2,z in R if y==y2)
def extensions(S,R):
    constraints=[(i,j) for i,j in R if i in S and j in S]
    out=0
    for sigma in permutations(sorted(S)):
        idx={v:i for i,v in enumerate(sigma)}
        if all(idx[i]<idx[j] for i,j in constraints): out+=1
    return out
def volume(R):
    e={S:extensions(S,R) for S in allsets}
    beta=[sum(e[S]*e[frozenset(V-S)] for S in allsets if len(S)==k) for k in range(7)]
    return beta,2*sum(beta)
g,va=volume(pg); h,vb=volume(ph)
assert g==[28,70,112,132,112,70,28] and h==[26,72,126,148,126,72,26]
assert (va,vb)==(1104,1192)
b=64*vb
fn=Fraction(fp,2**7*factorial(7))-1
m=Fraction(va*b,4**7*factorial(7))-1
assert fn==Fraction(89,1120) and m==Fraction(67,3360)
assert fn-4*m==Fraction(-1,3360)
print(json.dumps({'primal_ranks':p,'polar_ranks':q,'primal_flags':fp,'polar_flags':fq,
                  'primal_beta':g,'complement_beta':h,'volume7_factorial':va,
                  'polar_volume7_factorial':b,'fn':str(fn),'m':str(m),'gap':str(fn-4*m)}))
