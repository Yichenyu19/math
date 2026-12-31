"""Exact finite sanity checks for the algebra of the prime-dimensional proof.

No floating point and no external dependencies. These checks are supplementary;
the asymptotic proof does not rely on finite cases.
"""
from itertools import product
from collections import Counter

def rotate(x,row,p):
    out=[]
    for i,a in enumerate(row):
        group=x[i*p:(i+1)*p]
        out.extend(group[j-a] for j in range(p))
    return tuple(out)

def trace_check(p,G):
    m,h=len(G),len(G[0])
    zs=list(product(range(p),repeat=h))
    xs=list(product(range(p),repeat=p*m))
    def Gz(z):
        return tuple(sum(i*j for i,j in zip(g,z))%p for g in G)
    # Directly contract the (unnormalized) witness with its transpose.
    lhs=Counter()
    for x in xs:
        inds=[(z,rotate(x,Gz(z),p)) for z in zs]
        lhs.update(product(inds,repeat=2))
    rhs=Counter()
    for z,u in product(zs,repeat=2):
        a=Gz(u)
        out=tuple((i+j)%p for i,j in zip(z,u))
        for x in xs:
            rhs[(out,rotate(x,a,p)),(z,x)]+=1
    assert lhs==rhs
    for u in zs:
        a=Gz(u)
        crossing=sum((j==0)!=((j+t)%p==0) for t in a for j in range(p))
        assert crossing==2*sum(t!=0 for t in a)
    print("coded trace/crossing",p,m,h,"entries",len(lhs))

for p,G in [(2,[[1,0],[0,1],[1,1]]),(3,[[1],[2]]),(5,[[1]])]:
    trace_check(p,G)

# Cyclotomic integer ring Z[omega], omega^2=-1-omega.
omega=[(1,0),(0,1),(-1,-1)]
def add(x,y):
    return x[0]+y[0],x[1]+y[1]
def scale(x,a):
    return x[0]*a,x[1]*a
def sumz(terms):
    out=(0,0)
    for term in terms:
        out=add(out,term)
    return out
# Two copies of (0,1,1)/sqrt(2).
# SUM 1->2, then SUM 2->1; Fourier on first, outcome 1.
pairs=[]
for a,b in product((1,2),repeat=2):
    b=(b+a)%3
    a=(a+b)%3
    pairs.append((a,b))
out=[sumz(omega[a] for a,b in pairs if b==j) for j in range(3)]
assert out==[(-1,0),(1,0),(1,0)]
print("Norrell conversion: raw coefficients",out,"prefactor 1/(2 sqrt(3))")

for d in range(1,5):
    points=list(product(range(3),repeat=d))
    normals=[a for a in points if any(a) and next(x for x in a if x)==1]
    signs=[(-1)**sum(sum(i*j for i,j in zip(a,x))%3==0 for a in normals)
           for x in points]
    assert all(s==signs[1] for s in signs[1:]) and signs[0]==-signs[1]
    print("point reflection",d,"projective normals",len(normals))
for a,b,c in product(range(3),repeat=3):
    s=sumz(scale(omega[-y%3],(-1)**(y==(a*b*c)%3)) for y in range(3))
    assert s==scale(omega[-a*b*c%3],-2)
print("qutrit Fourier phase multipliers: all 27 passed")

for p in (2,3,5,7):
    for b,x,y in product(range(2),range(p),range(p)):
        s=(y-x)%p
        xx=(x+b*s)%p
        yy=(y-b*s)%p
        rr=(s-(1-2*b)*(yy-xx))%p
        assert (xx,yy,rr)==((y,x,0) if b else (x,y,0))
    for e in product(range(p),repeat=6):
        reject=sum(t!=0 for t in e)
        assert (reject==0)==(not any(e))
        assert reject>=1 if any(e) else reject==0
    for a,b,c,tx,ty,tz in product(range(p),repeat=6):
        diff=((a+tx)*(b+ty)*(c+tz)-a*b*c)%p
        expanded=(tx*b*c+ty*a*c+tz*a*b+tx*ty*c+tx*tz*b+ty*tz*a+tx*ty*tz)%p
        assert diff==expanded
    print("controlled swap, pair-test rejection and cubic first difference",p)
for p in (5,7,11):
    for x,y,z in product(range(p),repeat=3):
        assert (6*x*y*z-((x+y+z)**3-(x+y)**3-(x+z)**3-(y+z)**3+x**3+y**3+z**3))%p==0
    print("cubic polarization",p)

