#!/usr/bin/env python3
"""Finite structural checks for the degree-6 witness, not the asymptotic proof."""
from collections import Counter
from itertools import product
from math import cos, pi, log
from sys import argv

def example(L):
    pts = list(product(range(L), repeat=2))
    def orb(a,b):
        p=(a%L,b%L)
        return min(p,((-a)%L,(-b)%L))
    base={orb(*x):set() for x in pts}
    for a,b in pts:
        v=orb(a,b)
        for u in [orb(a+1,b),orb(a-1,b),orb(a,b+1),orb(a,b-1)]:
            assert v!=u
            base[v].add(u)
    assert Counter(map(len,base.values()))=={2: 4,4: L*L//2-2}
    assert all(v in base[u] for v, nb in base.items() for u in nb)
    n=len(base)+sum(len(nb)//2 for nb in base.values())
    edges=sum(map(len,base.values()))
    assert n==3*L*L//2+2 and edges==2*L*L
    # Direct finite Fourier g on selected centered displacements, for illustration.
    def g(a,b):
        return sum(cos(2*pi*(k*a+j*b)/L)/(1-(cos(2*pi*k/L)+cos(2*pi*j/L))/2)
                   for k,j in pts if (k,j)!=(0,0))/(L*L)
    print(f'L={L}: vertices={n}, edges={edges}, degree 6, '
          f'g(0)−(2/π)log L={g(0,0)-(2/pi)*log(L):.7f}')
if __name__=='__main__':
    for L in map(int, argv[1:] or [6,16,32,64]):
        assert L>=6 and L%2==0
        example(L)
