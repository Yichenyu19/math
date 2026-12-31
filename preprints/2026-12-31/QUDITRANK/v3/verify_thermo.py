"""Exact finite checks for new ingredients, not the infinite module proof."""
from collections import Counter, deque
from fractions import Fraction
from itertools import product
from math import prod

# Mixed onsite group G=Z4 x Z2, ambient of label order |G|^2=64.
moduli = (4, 2, 4, 2)
labels = tuple(product(*(range(m) for m in moduli)))
zero=(0,)*4

def add(a,b):
    return tuple((x+y)%m for x,y,m in zip(a,b,moduli))

def comm(a,b):
    # Weyl commutator, in units of 1/4.
    return (a[2]*b[0]-a[0]*b[2]+2*(a[3]*b[1]-a[1]*b[3]))%4

seen={frozenset((zero,))}; queue=deque(seen); counts=Counter(); max_types=Counter()
while queue:
    L=queue.popleft()
    P=frozenset(x for x in labels if all(comm(x,y)==0 for y in L))
    assert L <= P and len(L)*len(P)==64 and 8%len(L)==0
    counts[len(L)]+=1
    if L==P:
        assert len(L)==8
        max_types[max(len({zero,z,add(z,z),add(add(z,z),z)}) for z in L)]+=1
    for x in P-L:
        X={zero}; y=x
        while y!=zero:
            X.add(y); y=add(y,x)
        H=frozenset(add(y,z) for y in L for z in X)
        if H not in seen:
            seen.add(H); queue.append(H)
print('Mixed Z4 x Z2 isotropic subgroup cardinalities:',dict(sorted(counts.items())))
print('Maximal isotropic subgroup exponents:',dict(sorted(max_types.items())))
assert max_types[2]>0 and max_types[4]>0

# Explicit Bell+record contraction with integer Gaussian coordinates.
A=[[(1,2),(0,1),(3,-1)],[(0,-1),(2,0),(-1,1)],[(2,1),(1,0),(0,-2)],[(1,0),(2,1),(1,-1)]]

def z_mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])

def conj(a):return (a[0],-a[1])

def sums(zs):return tuple(map(sum,zip(*zs)))

D=[[(sums(z_mul(a,conj(b)) for a,b in zip(row,col))) for col in A] for row in A]
weights=[sum(a*a+b*b for a,b in row) for row in A]
assert [D[i][i] for i in range(4)]==[(x,0) for x in weights]
print('Exact probability contraction recorded masses:',weights)

# Six independent syndromes, alternating order 4 and order 2.
orders=(4,2)*3
pmfs=[tuple(Fraction(i+1,m*(m+1)//2) for i in range(m)) for m in orders]
count=Counter(); law=Counter()
for x in product(*(range(m) for m in orders)):
    k=sum(j!=0 for j in x); count[k]+=1
    law[k]+=prod(p[j] for p,j in zip(pmfs,x))
assert sum(count.values())==8**3 and sum(law.values())==1
mean=sum(k*p for k,p in law.items())
for k in range(7):
    assert sum(p for j,p in law.items() if j>k)<=mean/(k+1)
    from math import comb
    assert sum(c for j,c in count.items() if j<=k)<=sum(comb(6,j)*3**j for j in range(k+1))
print('Exact syndrome count:', [count[k] for k in range(7)])
print('Exact Markov and mixed-order count inequalities passed')
