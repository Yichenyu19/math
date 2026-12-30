"""Exact six/eight-label tests for the marked pyramid alphabet.
Construct graph predicates from explicit induced degree/core criteria.
No random data, external package or graph database is used.
"""
from itertools import combinations, product
from collections import Counter
def masks(n,k):
    return [sum(1<<x for x in c) for c in combinations(range(n),k)]
def independent(N,S):
    return all(not(S&(1<<i)) or not(S&N[i]) for i in range(len(N)))
def net(N,S):
    deg=[(i,(S&N[i]).bit_count()) for i in range(len(N)) if S&(1<<i)]
    if sorted(d for i,d in deg)!=[1,1,1,3,3,3]:
        return False
    core = [i for i,d in deg if d==3]
    return all(N[i] & (1<<j) for i,j in combinations(core,2))
def pairings(xs):
    if not xs:
        yield ()
    else:
        a,*rest=xs
        for b in rest:
            for p in pairings([x for x in rest if x!=b]):
                yield ((1<<a)|(1<<b),)+p
def add(N,u,v):
    N[u] |= 1<<v
    N[v] |= 1<<u
def from_mask(n,g):
    N=[0]*n
    for i,(u,v) in enumerate(combinations(range(n),2)):
        if g&(1<<i):add(N,u,v)
    return N
def claw(N, triples):
    return any(t&n==t for n in N for t in triples)
def three(N):return {s for s in masks(len(N),3) if independent(N,s)}
pairs=list(pairings(list(range(6))))
assert len(pairs)==15
counts=Counter()
for g in range(1<<15):
    N=from_mask(6,g)
    if any(independent(N,s) for s in masks(6,4)):continue
    T=three(N)
    if not T or claw(N,T) or net(N,63):continue
    def good_pairing(P):
        if not all(independent(N,p) for p in P):return False
        return all(any(t&(a|b)==t for t in T) for a,b in combinations(P,2))
    counts[sum(63^t in T for t in T)-sum(good_pairing(P) for P in pairs)]+=1
assert counts=={0:7317,1:360,2:60},counts
print("six labels:",sorted(counts.items()),flush=True)
# Check all pairwise cross boards by constructing, not assuming, allowable masks.
local_edges=list(product((0,1),(2,3)))
boards=[]
for g in range(1,16):
    N=[0]*4
    for i,(a,b) in enumerate(local_edges):
        if g&(1<<i):add(N,a,b)
    if three(N):boards.append(g)
assert len(boards)==8
counts=Counter()
F4=masks(8,4); F6=masks(8,6)
for G in product(boards,repeat=6):
    N=[0]*8
    for (a,b),g in zip(combinations(range(4),2),G):
        for i,(u,v) in enumerate(product(range(2),repeat=2)):
            if g&(1<<i):add(N,2*a+u,2*b+v)
    if any(independent(N,s) for s in F4):
        counts['independent4']+=1
    elif claw(N,three(N)):
        counts['claw']+=1
    elif any(net(N,s) for s in F6):
        counts['net']+=1
    else:
        raise AssertionError(G)
assert counts=={'independent4':260256,'claw':1696,'net':192},counts
print("eight labels:",dict(counts),flush=True)
print("total boards:",sum(counts.values()),flush=True)
