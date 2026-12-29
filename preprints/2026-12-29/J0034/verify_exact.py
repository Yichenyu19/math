"""Finite checks supporting J0034; not a replacement for the analytic and geometric proof.
Run: python3 verify_exact.py
Arithmetic is exact (fractions, integers). All nonempty subsets of the 12-vertex
icosahedral link are tested, including every individual incoming simplex.
"""
from fractions import Fraction as Q
from itertools import combinations, permutations
from math import factorial
from collections import Counter
N,S = ("N",0), ("S",0)
A = [("A",i) for i in range(5)]
B = [("B",i) for i in range(5)]
V = [N,S] + A+B
edge = set()
def join(x,y):
    edge.add(frozenset((x,y)))
for i in range(5):
    join(N,A[i]); join(S,B[i])
    join(A[i],A[(i+1)%5]); join(B[i],B[(i+1)%5])
    join(A[i],B[i]); join(A[i],B[(i-1)%5])
adj = {x:{y for y in V if frozenset((x,y)) in edge} for x in V}
assert len(edge)==30 and all(len(a)==5 for a in adj.values())
cliques = []
tested=0
for j in range(1,13):
    for subset in combinations(V,j):
        tested+=1
        if all(frozenset(e) in edge for e in combinations(subset,2)):
            cliques.append(frozenset(subset))
assert tested==4095
assert Counter(map(len,cliques))=={1:12,2:30,3:20}
# Independent explicit face list, not merely number of cliques
faces=set()
for i in range(5):
    faces.update([frozenset((N,A[i],A[(i+1)%5])),
                  frozenset((S,B[i],B[(i+1)%5])),
                  frozenset((A[i],A[(i+1)%5],B[i])),
                  frozenset((A[i],B[i],B[(i-1)%5]))])
assert len(faces)==20
assert faces=={c for c in cliques if len(c)==3}
rows={1:(6,10,5),2:(8,15,8),3:(9,18,10)}
for I in cliques:
    # Star of incoming cube at vertex: directions in I or adjacent to EVERY direction of I
    coface=set(I).union(set.intersection(*(adj[x] for x in I)))
    C=Counter(len(J) for J in cliques if J.isdisjoint(coface))
    assert tuple(C[j] for j in (1,2,3))==rows[len(I)]
M=[rows[j] for j in (1,2,3)]
tr=sum(M[i][i] for i in range(3))
s2=sum(M[i][i]*M[j][j]-M[i][j]*M[j][i] for i,j in combinations(range(3),2))
def sgn(p):
    return (-1)**sum(p[i]>p[j] for i,j in combinations(range(3),2))
det=sum(sgn(p)*M[0][p[0]]*M[1][p[1]]*M[2][p[2]] for p in permutations(range(3)))
assert (tr,s2,det)==(31,31,1)
w=[Q(1),Q(3,2),Q(9,5)]
Mw=[sum(a*b for a,b in zip(row,w)) for row in M]
assert all(a<=30*b for a,b in zip(Mw,w))
a0,b0=Q(97,200),Q(59,250)
assert a0*a0<b0 and (2+b0)**2<5
Vbound=8*a0*b0*((1-b0)**(-2)+Q(4,5)*b0*b0)
assert Vbound>Q(8,5)
expLower=sum((Q(341,100)**j/Q(factorial(j))) for j in range(9))
assert expLower>30
piLower=16*(Q(1,5)-Q(1,3)*Q(1,5)**3)-4*Q(1,239)
assert piLower>Q(157,50)
entropyBound=Q(341,100)**3/(8*Q(157,50))
assert entropyBound<Q(8,5)
print("subsets tested:",tested,"clique count:",dict(sorted(Counter(map(len,cliques)).items())))
print("every incoming simplex verified:",len(cliques),"rows:",rows)
print("characteristic polynomial coefficients:",(1,-tr,s2,-det))
print("Aw:",Mw)
print("volume lower bound:",Vbound,"strict margin over 8/5:",Vbound-Q(8,5))
print("nine-term exponential minus 30:",expLower-30)
print("Machin lower bound for pi minus 157/50:",piLower-Q(157,50))
print("(341/100)^3 / (8*(157/50)):",entropyBound,"strict margin below 8/5:",Q(8,5)-entropyBound)
print("All finite assertions passed.")

