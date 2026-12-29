#!/usr/bin/env python3
"""Finite graph construction checks; the analytic cover-time bounds are proved separately."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from sys import argv
def witness(L, d):
    Q=list(product(range(L),repeat=2))
    def m(x,y):
        p=(x,y)
        return ('M',)+min(p,((-x)%L,(-y)%L))
    def a(x,y):
        return ('A',x%L,y%L)
    def b(x,y):
        return a(-x,-y)
    graph=defaultdict(set)
    loops=0
    def add(x,y):
        nonlocal loops
        if x==y:
            loops+=1
        else:
            graph[x].add(y)
            graph[y].add(x)
    for x,y in Q:
        v=a(x,y)
        add(v,b(x-1,y))
        add(v,b(x,y-1))
        if d==3:
            add(v,m(x,y))
            add(m(x,y),b(x,y))
        else:
            add(v,b(x,y))
    if d==4:
        assert loops==4
        assert Counter(map(len,graph.values())) == {2:4,3:L*L-4}
        roots=[u for u in graph if len(graph[u])==3]
        length=3
        expected=4*L*L-12
        assert F(9,16)**2*3 < 1  # normalize all constants by multiplying by π
    else:
        assert loops==0
        assert all(len(graph[a(*q)])==3 for q in Q)
        assert Counter(len(graph[u]) for u in graph if u[0]=='M')=={1:4,2:(L*L-4)//2}
        roots=[u for u in graph if u[0]=='M' and len(graph[u])==2]
        length=4
        expected=7*L*L//2-6
        assert F(4,7)**2*5 < F(3,4)**2*3
    for u in roots:
        p=u
        for i in range(1,length+1):
            z=('P',)+u+(i,)
            add(p,z)
            p=z
    seen=set()
    queue=[a(0,0)]
    while queue:
        u=queue.pop()
        if u not in seen:
            seen.add(u)
            queue.extend(graph[u]-seen)
    assert len(seen)==len(graph)==expected
    assert max(map(len,graph.values()))==d and all(u not in a for u,a in graph.items())
    print(f'd={d}: L={L} vertices={expected} edges={sum(map(len,graph.values()))//2}')
if __name__=='__main__':
    for L in map(int,argv[1:] or [6,16,32,64]):
        assert L>=6 and L%2==0
        witness(L,3)
        witness(L,4)
