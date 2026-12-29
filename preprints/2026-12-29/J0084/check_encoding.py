"""Integer-only finite sanity check of the paper's indexing and identities.

Exhaustive over all nonincreasing vectors in [0,n-1]^n for 1 <= n <= 8.
Not a proof of the asymptotic theorems. Run: python3 check_encoding.py.
"""
from itertools import combinations_with_replacement
from math import comb
from collections import Counter

def graphic(d):
    n=len(d)
    return sum(d)%2 == 0 and all(
        sum(d[:k]) <= k*(k-1)+sum(min(k,a) for a in d[k:])
        for k in range(1,n+1)
    )

def check(d):
    n=len(d); N=n-1
    steps=[]; x=0; y=n-1
    vertices=[(x,y)]
    for a in d:
        while y>a:
            y-=1; steps.append('D'); vertices.append((x,y))
        x+=1; steps.append('R'); vertices.append((x,y))
    while y>0:
        y-=1; steps.append('D'); vertices.append((x,y))
    assert (x,y)==(n,0) and len(steps)==2*n-1
    # Sign pair encoding: first n-1 original steps, final closing down,
    # reverse suffix and interchange D/R.
    z=[1 if q=='D' else -1 for q in steps[:N]]+[1]
    zp=[1 if q=='D' else -1 for q in steps[N:][::-1]]
    # For z', original D becomes reflected R, hence +1.
    assert len(z)==len(zp)==n
    U=[(a+b)//2 for a,b in zip(z,zp)]
    B=[(a-b)//2 for a,b in zip(z,zp)]
    Y=[0]; M=[0]; A=[0]
    for u,b in zip(U,B):
        Y.append(Y[-1]+u); M.append(M[-1]+b); A.append(A[-1]+Y[-1])
    assert Y[n]==0 and Y[N] in (0,-1)
    H=[x+y-N for x,y in vertices]
    assert all(H[k]==-Y[k]-M[k] for k in range(N+1))
    assert all(H[2*n-1-k]==1+Y[k]-M[k] for k in range(n+1))
    assert sum(d)-n*(n-1)//2==-sum(M[1:N+1])
    assert sum(d)-n*(n-1)//2==-sum((N-i)*B[i] for i in range(N))
    assert (sum(d)%2)==(A[N]%2)
    assert graphic(d)==(min(A[:N+1])>=0 and A[N]%2==0)
    return tuple(z[:N]),tuple(zp[:N])

total=0
for n in range(1,9):
    seen=set(); g=0
    for ascending in combinations_with_replacement(range(n), n):
        d=ascending[::-1]; key=check(d)
        assert key not in seen
        seen.add(key);g+=graphic(d)
    assert len(seen)==comb(2*n-1,n)
    print(f"n={n} vectors={len(seen)} graphical={g} all exact checks PASS")
    total+=len(seen)
print(f"total={total} vectors; no probabilistic/asymptotic claim tested")
