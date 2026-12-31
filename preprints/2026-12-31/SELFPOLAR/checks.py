"""Exact diagnostic of the three-vertex switch, not a substitute for the proof."""
from fractions import Fraction as F
from itertools import product, combinations
from math import factorial, prod

T = [[F(1,2),0,0],[1,F(1,2),0],[1,1,F(1,2)]]
C = [[F(1,2),1,0],[0,F(1,2),1],[1,0,F(1,2)]]

def integral_coefficients(A):
    return [
        sum(
            prod(A[i][j] for i,j in zip(rows,cols)) *
            F(prod(factorial(cols.count(j)) for j in range(3)), factorial(r+2))
            for rows in combinations(range(3),r)
            for cols in product(range(3),repeat=r)
        )
        for r in range(4)
    ]

def vertices(A):
    n=len(A)
    out={(tuple(q), (0,)*n) for q in product((-1,1),repeat=n)}
    for j in range(n):
        intervals=[sorted({-(1-A[i][j]),1-A[i][j]}) for i in range(n)]
        for sign in (-1,1):
            p=tuple(sign if i==j else 0 for i in range(n))
            out.update((tuple(q),p) for q in product(*intervals))
    return out

def omega(x,y):
    return sum(a*b-c*d for a,b,c,d in zip(x[0],y[1],x[1],y[0]))

def cap_witness(A):
    n=len(A)
    out=[((1,)*n,(0,)*n)]
    for i in range(n):
        p=tuple(int(j==i) for j in range(n))
        for v in (F(1,2),F(-1,2)):
            q=tuple(v if j==i else (1-A[j][i])*(1 if j>i else -1)
                    for j in range(n))
            out.append((q,p))
    return out

expected=[F(1,2),F(3,4),F(11,32),F(3,64)]
for A,count in [(T,36),(C,32)]:
    coef=integral_coefficients(A)
    assert coef==expected
    vol=64*sum(F((-1)**r,r+3)*c for r,c in enumerate(coef))
    assert vol==F(77,30)
    V=vertices(A)
    assert len(V)==count
    assert all(abs(omega(x,y))<=1 for x,y in product(V,repeat=2))
    witness=cap_witness(A)
    assert set(witness)<=V and len(set(witness))==7
    assert all(omega(x,y)==1 for x,y in combinations(witness,2))
    for q,p in V:
        assert all(F(a)+b*F(1,2) in (-1,0,1) and
                   F(a)-b*F(1,2) in (-1,0,1) for a,b in zip(q,p))
    print(f"vertices={len(V)}, volume={vol}, capacity-witness=7 vertices: PASS")
print("All exact diagnostic checks passed.")
