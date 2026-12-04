"""Independent executable audit of reversible column-colour insertion.
Ordinary proof in PROOF.md is universal; this is a finite implementation test.
Tables use short-to-long labeled rows, old symbols positive, new symbol 0.
No quotient of row, symbol, or column identities. Python standard library only.
"""
from itertools import permutations, combinations_with_replacement
from functools import lru_cache
from math import prod
from random import Random

@lru_cache(None)
def perms(n): return tuple(permutations(range(1,n+1)))

def tableaux(p):
    cols=[set() for _ in range(max(p, default=0))]
    def rec(i, rows):
        if i==len(p):
            yield tuple(rows); return
        m=p[i]; row=[]; used=set()
        def row_rec(c):
            if c==m:
                yield from rec(i+1,rows+[tuple(row)]);return
            for z in range(1,m+1):
                if z in used or z in cols[c]:continue
                used.add(z);cols[c].add(z);row.append(z)
                yield from row_rec(c+1)
                row.pop();cols[c].remove(z);used.remove(z)
        yield from row_rec(0)
    yield from rec(0,[])

def coloring(T,q):
    C={(i,z):c for i,row in enumerate(T) for c,z in enumerate(row,1)}
    if q: C[-1,0]=1
    return C

def check(C, degrees, q):
    r={};s={}
    for (i,z),c in C.items():
        assert c>=1
        a=r.setdefault(i,set());b=s.setdefault(z,set())
        assert c not in a and c not in b,(i,z,c)
        a.add(c);b.add(c)
    assert r.get(-1,set())==({1} if q else set())
    assert all(r.get(i,set())==set(range(1,d+1)) for i,d in enumerate(degrees))

def component(C,i,a,b):
    # Complete connected component of the two-color subgraph. Tagged
    # vertices prevent collision of physical row and symbol labels.
    adj={}
    for e,c in C.items():
        if c in (a,b):
            u=(0,e[0]);v=(1,e[1])
            adj.setdefault(u,[]).append((v,e))
            adj.setdefault(v,[]).append((u,e))
    start=(0,i);todo=[start];seen={start};edges=set()
    while todo:
        u=todo.pop()
        for v,e in adj.get(u,[]):
            edges.add(e)
            if v not in seen: seen.add(v);todo.append(v)
    return edges,seen,adj

def swap(C,edges,a,b):
    for e in edges:C[e]=b if C[e]==a else a

def choices(C,a):
    used={c for (i,z),c in C.items() if z==0}
    return tuple(b for b in range(1,a+1) if b not in used)

def insert(C,i,a,b):
    assert (i,0) not in C and b in choices(C,a)
    if b<a:
        E,V,adj=component(C,i,a,b)
        assert len(adj[(0,i)])==1 and (1,0) not in V
        assert all(len(adj[u])==2 for u in V if u[0]==0 and u!=(0,i))
        assert len(E)==len(V)-1 and len(E)%2==1
        swap(C,E,a,b)
    C[i,0]=b

def remove(C,i,a):
    b=C.pop((i,0)); assert 1<=b<=a
    if b<a:
        E,V,adj=component(C,i,a,b)
        assert (1,0) not in V and len(adj[(0,i)])==1
        swap(C,E,a,b)
    return b

def read_rows(C,r,q):
    return (((0,),) if q else ()) + tuple(tuple(z for (j,z),c in sorted(C.items(),key=lambda p:p[1]) if j==i) for i in range(r))

def inverse(U,p,q):
    C={(i,z):c for i,row in enumerate(U[q:]) for c,z in enumerate(row,1)}
    if q:
        assert U[0]==(0,);C[-1,0]=1
    check(C,[m+1 for m in p],q)
    seq=[]
    for i in reversed(range(len(p))):
        seq.append(remove(C,i,p[i]+1))
        check(C,[m+(j<i) for j,m in enumerate(p)],q)
    return read_rows(C,len(p),0),tuple(reversed(seq))

def expand_all(T,q):
    p=tuple(map(len,T));C=coloring(T,q); check(C,p,q)
    def rec(i,seq):
        if i==len(p):
            yield read_rows(C,len(p),q),seq;return
        a=p[i]+1
        bs=choices(C,a); assert len(bs)==p[i]-i+1-q
        # i is zero-based: factor m_i+1 - (i+q).
        for b in bs:
            old=C.copy();insert(C,i,a,b)
            check(C,[m+(j<=i) for j,m in enumerate(p)],q)
            yield from rec(i+1,seq+(b,))
            assert remove(C,i,a)==b and C==old
    yield from rec(0,())

def all_small():
    pset=[(1,), (1,2,3), (2,2), (2,3,3), (2,2,4,4),
          (1,2,3,5,5),(1,2,3,4,6,6),(1,2,3,4,6,6,7,8),
          (1,2,3,5,6,6),(1,2,3,4,5,7,7),
          (1,2,3,4,6,6,7,8,9),(1,2,3,4,6,6,7),
          (1,2,3,4,6,6,7,9)]
    # Limit the largest shapes to a representative prefix of source tables;
    # exhaustive branching for each selected actual source in q=1 mode.
    ns=nt=0
    for p in pset:
        q=1;seen=set();n=0;total=0;D=prod(m-i+1-q for i,m in enumerate(p))
        for T in tableaux(p):
            n+=1;k=0
            for U,seq in expand_all(T,q):
                assert U not in seen;seen.add(U);k+=1
                assert inverse(U,p,q)==(T,seq)
            assert k==D;total+=k
            if n>=1000:break
        print('ALL CHOICES q=1',p,'sources',n,'factor',D,'images',total,flush=True)
        ns+=n;nt+=total
    print('TOTAL q=1',ns,nt,flush=True)
    return ns,nt

def arbitrary_palettes():
    # Generate genuine arrays by assigning disjoint symbols within each
    # physical column, with no repeats within a row. Palettes need not nest.
    R=Random(20261204);tested=0;branches=0
    for _ in range(800):
        r=R.randint(1,9);q=R.randrange(2)
        p=sorted(R.randint(i+q,i+q+4) for i in range(r))
        # sorted lengths still satisfy p[i]>=i+q.
        assert all(m>=i+q for i,m in enumerate(p))
        C=[set() for _ in range(max(p,default=0))];T=[]
        for m in p:
            used=set();row=[]
            for j in range(m):
                pool=list(set(range(1,2*r+max(p)+1))-used-C[j]);z=R.choice(pool)
                used.add(z);C[j].add(z);row.append(z)
            T.append(tuple(row))
        T=tuple(T);col=coloring(T,q);check(col,p,q);seq=[]
        for i,m in enumerate(p):
            bs=choices(col,m+1);assert len(bs)==m-i+1-q
            b=R.choice(bs);seq.append(b);insert(col,i,m+1,b)
            check(col,[x+(j<=i) for j,x in enumerate(p)],q)
            branches+=1
        U=read_rows(col,r,q);assert inverse(U,tuple(p),q)==(T,tuple(seq));tested+=1
    print('ARBITRARY PALETTES random actual inputs',tested,'steps',branches,flush=True)
    return tested,branches

def all_without_singleton():
    ns=nt=0
    for p in [(1,),(1,2),(2,2),(1,2,3),(2,2,4,4),(2,3,3),(1,2,3,5,5)]:
        seen=set();D=prod(m-i+1 for i,m in enumerate(p));n=0
        for T in tableaux(p):
            n+=1;k=0
            for U,seq in expand_all(T,0):
                assert U not in seen;seen.add(U);k+=1
                assert inverse(U,p,0)==(T,seq)
            assert k==D
        assert len(seen)==n*D
        print('ALL CHOICES q=0',p,'sources',n,'factor',D,'images',len(seen),flush=True)
        ns+=n;nt+=len(seen)
    print('TOTAL q=0',ns,nt,flush=True)
    return ns,nt

if __name__=='__main__':
    all_small();all_without_singleton();arbitrary_palettes()
    print('PASS all checked reversible insertions.')
