from itertools import combinations
from functools import cache
from fractions import Fraction
from math import factorial

n=6
V=range(n)
E={(0,2),(0,4),(0,5),(1,2),(1,4),(1,5),(2,4),(3,4)}
pairs=list(combinations(V,2))
vec=lambda S: tuple(int(i in S) for i in V)
subsets=[set(T) for k in range(n+1) for T in combinations(V,k)]
A=[(1,)+vec(S) for S in subsets if all(not set(e)<=S for e in E)]
B=[(-1,)+tuple(2*v for v in vec(C)) for C in subsets if all(not set(e)<=C for e in pairs if e not in E)]
A+= [tuple(-v for v in x) for x in A[:]]
B+= [tuple(-v for v in x) for x in B[:]]
assert (len(A),len(B))==(32,34)
def dot(a,b): return sum(x*y for x,y in zip(a,b))
assert all(abs(dot(a,b))==1 for a in A for b in B)

def det(q):
    a=[list(x) for x in q]; sign=d=1
    for i in range(len(a)-1):
        p=next((j for j in range(i,len(a)) if a[j][i]),None)
        if p is None: return 0
        if p!=i: a[i],a[p]=a[p],a[i];sign=-sign
        b=a[i][i]
        for j in range(i+1,len(a)):
            for k in range(i+1,len(a)):
                q,r=divmod(b*a[j][k]-a[j][i]*a[i][k],d)
                assert r==0
                a[j][k]=q
            a[j][i]=0
        d=b
    return sign*a[-1][-1]

def rank(rows):
    a=[[Fraction(x) for x in r] for r in rows]
    k=0
    for col in range(len(a[0])):
        i=next((j for j in range(k,len(a)) if a[j][col]),None)
        if i is None: continue
        a[k],a[i]=a[i],a[k]
        for j in range(k+1,len(a)):
            c=a[j][col]/a[k][col]
            a[j]=[z-c*w for z,w in zip(a[j],a[k])]
        k+=1
        if k==len(a): break
    return k

def affine_rank(vs): return rank([(1,)+tuple(v) for v in vs])-1
assert affine_rank(A)==affine_rank(B)==n+1

def data(A,B):
    f=[sum(1<<i for i,a in enumerate(A) if dot(a,b)==1) for b in B]
    assert len(set(f))==len(f)
    assert all(affine_rank([a for i,a in enumerate(A) if bit>>i&1])==n for bit in f)
    F=(1<<len(A))-1
    def inds(m): return tuple(i for i in range(len(A)) if m>>i&1)
    @cache
    def facets(m):
        ff=sorted(set(m&j for j in f)-{m},key=int.bit_count,reverse=True)
        out=[]
        for q in ff:
            if not any(p&q==q for p in out): out.append(q)
        return out
    @cache
    def flags(m):
        if m.bit_count()==1: return 1
        return sum(flags(q) for q in facets(m))
    @cache
    def pull(m):
        if m.bit_count()==1: return (inds(m),)
        i=inds(m)[0]
        return tuple((i,)+s for q in facets(m) if not q>>i&1 for s in pull(q))
    tri=[s for q in facets(F) for s in pull(q)]
    assert all(len(s)==n+1 for s in tri)
    ds=[abs(det([A[i] for i in s])) for s in tri]
    assert min(ds)>0
    fsets={F}
    for q in f:fsets|={q&k for k in fsets}
    return flags(F),sum(ds),len(tri),len(fsets)-1

D=n+1
a=data(A,B);b=data(B,A)
assert a==(696384,1104,1104,2523)
assert b==(696384,76288,1192,2523)
fn=Fraction(a[0],2**D*factorial(D))-1
mm=Fraction(a[1]*b[1],4**D*factorial(D))-1
assert fn==Fraction(89,1120) and mm==Fraction(67,3360)
assert fn-4*mm==Fraction(-1,3360)
assert fn/mm==Fraction(267,67)
print('PASS',a,b,fn,mm,fn-4*mm)
