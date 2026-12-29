#!/usr/bin/env python3
"""Supplementary exact checks for the rational n=3 witness.
The manuscript's analytic argument, not this bounded check, establishes all-n
optimization and feasibility for every (real) direction.
"""
from fractions import Fraction as Q
from itertools import product, combinations

def require(ok, desc):
    if not ok:
        raise AssertionError(desc)

def det3(rows):
    a,b,c=rows
    return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])

def tetra_volume_ratio(v):
    # First three coordinates parameterize the affine hyperplane, with the
    # same Jacobian as the standard 3-simplex. Its determinant is one.
    return abs(det3([[v[i][j]-v[0][j] for j in range(3)] for i in (1,2,3)]))

t=Q(1,4); h=t/2; m=-t/8
# Chamber with all four y-coordinates >=h/2
U=[tuple(h/2+(1-t/2 if j==i else 0) for j in range(4)) for i in range(4)]
high=tetra_volume_ratio(U)
require(high==Q(343,512),'high chamber determinant')
allvertices=set(U)
low=[]
for i in range(4):
    other=[j for j in range(4) if j!=i]
    L=[tuple(0 if j==i else h+(1-t if j==k else 0) for j in range(4)) for k in other]
    T=[U[k] for k in other]
    allvertices.update(L)
    # Staircase tetrahedra in a triangular frustum (the two triangles
    # have parallel corresponding sides and the three lateral faces
    # are planar; this uses just their endpoints).
    cells=[(L[0],L[1],L[2],T[2]),
           (L[0],L[1],T[1],T[2]),
           (L[0],T[0],T[1],T[2])]
    vs=[tetra_volume_ratio(c) for c in cells]
    require(vs==[Q(9,256),Q(21,512),Q(49,1024)],'frustum determinant decomposition')
    low.append(sum(vs))
require(len(allvertices)==16,'chamber vertex count')
require(all(l==Q(127,1024) for l in low),'low chamber volume')
vtotal=high+sum(low)
require(vtotal==Q(597,512),'witness volume')
require(vtotal==3*(1-t/2)**3-2*(1-t)**3,'analytic formula')
X=[tuple(q+m for q in y) for y in allvertices]
for x in X:
    require(sum(x)==1 and min(x)>=m,'affine coordinate signs')
    require(all(x[i]+x[j]>=t/4 for i,j in combinations(range(4),2)),'pair inequalities')
# Finite sanity check of the explicit fitting vector; direction-independent
# proof in Lemma 3 is load-bearing instead of any such sampling.
tested=0
for u in product(range(-4,5),repeat=4):
    if sum(u)!=0 or not any(u): continue
    d=sum(abs(a) for a in u)
    v=[m+h*Q(abs(a),d) for a in u]
    require(sum(v)==0,'displacement sum')
    for x in X:
        z=[a-b for a,b in zip(x,v)]
        require(all(z[i]>=0 for i in range(4) if u[i]==0),'zero coordinate')
        require(all(z[i]/u[i]+z[j]/abs(u[j])>=0 for i in range(4) if u[i]>0 for j in range(4) if u[j]<0),'opposite-sign pair')
    tested+=1
require(14<Q(15,4)**2,'radical bound')
require(vtotal>Q(141,121),'strict conjecture comparison')
require(597*121-141*512==45,'integer strict margin')
print('PASS supplementary exact rational checks')
print('high chamber:',high,'each low chamber:',low[0])
print('total:',vtotal,'vertices:',len(X))
print('all integer zero-sum directions in [-4,4]^4, nonzero:',tested)
print('strict integer margin:',597*121-141*512)
