"""Exact finite arithmetic checks only; the analytic estimates remain in the paper."""
from fractions import Fraction as F
from itertools import permutations, product
from math import comb
D=F(1,10**80)
tau=F(1,10**30)
sqtau=F(1,10**15)
# Bounds used uniformly for 0<delta<=D, including convexity and width.
assert F(81,1000)<4
assert F(9,10)**4*F(1007,1000)<1
assert F(4)*F(140,3)<=200
assert F(1,3)+F(101,100)*4*80/3<110
assert sum(F(comb(4,j))*110**j*D**(j-1) for j in range(1,5))<500
assert (12+F(81,1000))*4**4*9<10**5
assert 3**2*8 < (F(9,5)*5)**2
assert 700+F(10**5,2)<10**5
assert 10**5+2000*F(1,10**40) < 2*10**5
assert 2*9*6*10**5 <= 11*10**6
assert 11*10**6*5**4 <= 10**10
assert 164**2 > F(5000)*4/F(3,4)
assert 2*F(3,2)*164 + sqtau < 500 # sqrt(2)<3/2; largest coord diff + offaxis distance
assert (3**2)*500**2 < 1000**2*3 # sqrt(3)*500<1000
assert 1000*sqtau*(1+tau)<1
assert (4+F(27,1000))*8 < 33
assert tau+33000*sqtau < F(1,9000)
# The three parity matrices (all are row/column permutations of the base).
def det(A):
    return sum(((-1)**sum(p[i]>p[j] for i in range(3) for j in range(i+1,3)))*
               A[0][p[0]]*A[1][p[1]]*A[2][p[2]] for p in permutations(range(3)))
exp=[(a,b,4-a-b) for a in range(5) for b in range(5-a)]
for beta in ((1,1,0),(1,0,1),(0,1,1)):
    cols=[e for e in exp if tuple(x%2 for x in e)==beta]
    assert len(cols)==3
    A=list(map(list,zip(*cols)))
    d=det(A); assert abs(d)==16
    for i in range(3):
        for j in range(3):
            rows=[r for r in range(3) if r!=i]
            cs=[c for c in range(3) if c!=j]
            co= A[rows[0]][cs[0]]*A[rows[1]][cs[1]]-A[rows[0]][cs[1]]*A[rows[1]][cs[0]]
            assert abs(F(co,d))<=1
# Quartic sampled on unnormalized integer vectors: divide by squared Euclidean norm^2.
def P(x):
    a,b,c=x;u,v,w=a*b,a*c,b*c
    return F((a*a+b*b+c*c)**2)+F(u*u+2*v*v+3*w*w,1000)+F(u*v+u*w+v*w,4000)
for perm in permutations(range(3)):
    for signs in product((-1,1),repeat=3):
        def U(x):return tuple(signs[i]*x[perm[i]] for i in range(3))
        if perm==(0,1,2):
            if len(set(signs))==1:continue
            x=(1,1,1);assert abs(P(U(x))-P(x))/9==F(1,9000)
        else:
            diffs=[]
            for i in range(3):
                x=tuple(0 if j==i else 1 for j in range(3))
                diffs.append(abs(P(U(x))-P(x))/4)
            assert max(diffs)>=F(1,4000)
print("Exact rational inequalities and all 48 signed-permutation cases: PASS.")
