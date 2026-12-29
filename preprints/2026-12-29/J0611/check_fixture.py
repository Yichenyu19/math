"""Exact integer and rational checks, separate from the analytic proof."""
from fractions import Fraction
from itertools import combinations
from math import factorial, comb
from collections import Counter
from functools import reduce
from operator import mul
u=[(1,0),(1,3),(-2,1),(-2,-1),(1,-3)]
def det(a,b): return a[0]*b[1]-a[1]*b[0]
d1=[det(u[i],u[(i+1)%5]) for i in range(5)]
d2=[det(u[i],u[(i+2)%5]) for i in range(5)]
assert d1==[3,7,4,7,3] and d2==[1,5,5,1,6]
print('one-step determinants:',d1)
print('two-step determinants:',d2)
eligible=[]
for tri in combinations(range(5),3):
    ds=[det(u[tri[i]],u[tri[(i+1)%3]]) for i in range(3)]
    if all(x>0 for x in ds) or all(x<0 for x in ds):
        eligible.append(tri)
expected=sorted(tuple(sorted((i,(i+1)%5,(i+3)%5))) for i in range(5))
assert eligible==expected
print('eligible triples:',eligible)
W=[[int(j in tri) for tri in expected] for j in range(5)]
# Exact row reduction, showing unique multiplicities.
A=[[Fraction(x) for x in row]+[Fraction(21)] for row in W]
for j in range(5):
    pivot=next(i for i in range(j,5) if A[i][j])
    A[j],A[pivot]=A[pivot],A[j]
    v=A[j][j]
    A[j]=[x/v for x in A[j]]
    for i in range(5):
        if i!=j:
            t=A[i][j]
            A[i]=[x-t*y for x,y in zip(A[i],A[j])]
assert all(A[i][5]==7 for i in range(5))
print('unique type counts:',[str(A[i][5]) for i in range(5)])
ratio=Fraction(factorial(21)**5,factorial(7)**5*factorial(35)**2)
assert ratio==Fraction(23574328128,23514608095)
assert ratio.numerator-ratio.denominator==59720033
print('normalized ratio:',ratio)
print('margin:',ratio.numerator-ratio.denominator)
check=0
for n in range(2,17):
    for M in range(n,101):
        D=M-n
        if D%2==0:
            U=comb((M+n)//2,n)+comb((M+n)//2-1,n)
            num=2*M*reduce(mul,(M+n-2*j for j in range(1,n)),1)
        else:
            U=2*comb((M+n-1)//2,n)
            num=2*reduce(mul,(M+n-1-2*j for j in range(n)),1)
        assert U*2**n*factorial(n)==num
        assert 2**(n-1)*factorial(n)*U <= M**n
        check+=1
print('finite U(M) expression and upper bound cases:',check)
print('PASS')
