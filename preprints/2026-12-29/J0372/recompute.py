"""Exact finite audit of the Brannen comparison; uses Python standard library.

Finite assertions: formulas and printed ratios for n=3,...,8; direct
determinant enumerations in those dimensions; product inequality for n=10,...,19.
The monotonicity argument in the paper, not finite computation, covers the tail.
"""
from fractions import Fraction
from itertools import combinations, product
from math import comb, factorial
from platform import python_version

F = Fraction

def density(m):
    return sum(((-1)**j * comb(m,j) * (F(m,2)-j)**(m-1)
                for j in range(m//2+1)), F(0)) / factorial(m-1)

def r(n):
    return (n+1)*F(n,n+1)**n*density(n+1)

def sign_expectation(n):
    # Independent enumeration of all 2^n sign vectors.
    return F(sum(abs(sum(s)) for s in product((-1,1), repeat=n)), 2**n)

def b(n):
    return density(n)*(F(n-1,2)+sign_expectation(n)/n)

def bareiss(matrix):
    """Exact determinant of an integer square matrix, with pivot exchanges."""
    a=[list(row) for row in matrix]
    m=len(a)
    if m==1:
        return a[0][0]
    prior=1
    sign=1
    for k in range(m-1):
        pivotrow=next((i for i in range(k,m) if a[i][k]!=0), None)
        if pivotrow is None:
            return 0
        if pivotrow!=k:
            sign=-sign
            a[k],a[pivotrow]=a[pivotrow],a[k]
        pivot=a[k][k]
        for i in range(k+1,m):
            for j in range(k+1,m):
                q, rem = divmod(a[i][j]*pivot-a[i][k]*a[k][j], prior)
                assert rem==0
                a[i][j]=q
            a[i][k]=0
        prior=pivot
    return sign*a[-1][-1]

def projection_coords(N,index):
    # e_j-e_N (j<N) basis: projected e_i has jth coefficient delta_ij - 1/N.
    # Multiply coordinates by N to keep all entries integral.
    return tuple(N*(index==j)-1 for j in range(N-1))

def determinant_sum(cols,size):
    return sum(abs(bareiss(list(zip(*selection))))
               for selection in combinations(cols,size))

def r_det(n):
    """Independent exact facet enumeration; no case partition from the paper."""
    N=n+1
    cols=[projection_coords(N,i) for i in range(N)]
    total=determinant_sum(cols,n)
    # Physical determinant = sqrt(N) / N^n times each integer determinant.
    # Uniform signed facet law has same absolute determinants as index law.
    # Substitute |C_n| = 2^n sqrt(N) d_N into eq. (3).
    ans=n**n * N * density(N) * F(total, N**(2*n))
    return ans,total,comb(N,n)

def b_det(n):
    """Enumerate the 2n distinct normalized sign/index columns directly."""
    cols=[(eps,)+projection_coords(n,i)
          for eps in (-1,1) for i in range(n)]
    total=determinant_sum(cols,n)
    # Basis volume sqrt(n), bottom rows multiplied by n.
    # Physical determinant = sqrt(n)/n^(n-1) times the integer determinant.
    # Eq. (3) and |B_n| = 2^n d_n/sqrt(n), with ordered draws n! per subset:
    ans=density(n)*F(total, (2**n)*n**(n-1))
    return ans,total,comb(2*n,n)

assert bareiss([[1,2],[3,4]])==-2
assert bareiss([[0,1],[1,0]])==-1
assert bareiss([[1,2],[2,4]])==0
assert (density(3),density(4),density(5),density(6))==(F(3,4),F(2,3),F(115,192),F(11,20))
assert F(2,5)>F(9,10)**9
assert F(21,16)<r(5)
print("Python",python_version())
print("n density d_n r_n b_n ratio b/r factor-gap direct C sum/count direct B sum/count")
for n in range(3,9):
    rd,rc,rcount=r_det(n)
    bd,bc,bcount=b_det(n)
    assert rd==r(n), (n,rd,r(n))
    assert bd==b(n), (n,bd,b(n))
    assert sign_expectation(n)/n==F(comb(n-1,(n-1)//2),2**(n-1))
    gap=F(n-1,2)+sign_expectation(n)/n-(n+1)*F(n,n+1)**n
    assert b(n)>r(n) if n>=4 else b(n)==r(n)==F(9,8)
    if n==4:
        assert (r(n),b(n),b(n)/r(n))==(F(92,75),F(5,4),F(375,368))
    if n==5:
        assert (r(n),b(n),b(n)/r(n))==(F(6875,5184),F(2185,1536),F(11799,11000))
    if n>=6:
        assert gap=={6:F(9819,268912),7:F(44809,262144),8:F(162690379,612220032)}[n]>0
    print(n,density(n),r(n),b(n),b(n)/r(n),gap,f"{rc}/{rcount}",f"{bc}/{bcount}")
print("product n ratio floor(1000 ratio)")
expected={10:1009,11:1036,12:1059,13:1079,14:1096,15:1111,16:1124,17:1136,18:1146,19:1155}
for n in range(10,20):
    q=r(5)*r(n-5)/r(n)
    assert q>1
    if n==10:
        assert q==F(181561972207,179919258048)
    floor=(1000*q.numerator)//q.denominator
    assert floor==expected[n]
    print(n,q,floor)
print("PASS: all stated finite assertions; no floating-point arithmetic")
