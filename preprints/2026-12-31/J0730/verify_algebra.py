"""Exact finite path algebra only: does not verify analytic estimates or limits."""
from fractions import Fraction as Q
from itertools import product
from random import Random
rng=Random(730)

def add(a,b):return tuple(x+y for x,y in zip(a,b))
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def mul(s,a):return tuple(s*x for x in a)
def wedge(a,b):return (a[0]*b[1]-a[1]*b[0])/Q(2)
def zero():return (Q(0),Q(0))
def v():return tuple(Q(rng.randint(-5,5),rng.randint(1,5)) for _ in range(2))

count=0
for _ in range(50):
    d=[v() for _ in range(8)]
    # Unit-length intervals each with a jump at midpoint; independent constant
    # forward and reverse compensator drift on each of its two half-intervals.
    b=[(v(),v()) for _ in d]; h=[(v(),v()) for _ in d]
    for s in range(len(d)):
        for t in range(s+1,len(d)+1):
            # Compute forward area and integral against compensated path.
            j=zero(); A=Q(0); Iplus=Q(0); mismatch=Q(0)
            total_h=zero()
            for i in range(s,t):
                jnext=add(j,d[i]); A+=wedge(j,d[i])
                Iplus+=wedge(j,d[i])-Q(1,2)*(wedge(j,b[i][0])+wedge(jnext,b[i][1]))
                mismatch+=Q(1,2)*(wedge(j,sub(b[i][0],h[i][0]))+wedge(jnext,sub(b[i][1],h[i][1])))
                total_h=add(total_h,mul(Q(1,2),add(*h[i])))
                j=jnext
            # Independently compute the reversed stochastic integral and its
            # martingale increment by traversing the opposite jump sequence.
            jr=zero(); revA=Q(0); Iminus=Q(0)
            for i in reversed(range(s,t)):
                di=mul(Q(-1),d[i]); jrnext=add(jr,di); revA+=wedge(jr,di)
                Iminus+=wedge(jr,di)-Q(1,2)*(wedge(jr,h[i][1])+wedge(jrnext,h[i][0]))
                jr=jrnext
            Lminus=sub(jr,total_h)
            assert revA==-A
            assert 2*A==Iplus-Iminus+mismatch-wedge(j,Lminus)
            assert jr==mul(Q(-1),j)
            count+=1
print(f'Exact nonstationary reverse-area identity: {count} rational subintervals passed.')

# Geometric mixed shuffle and correction of the symmetric part.
for _ in range(100):
    xs=[v() for _ in range(7)]; ys=[v() for _ in range(7)]
    for i,k in product(range(2),repeat=2):
        X=sum(x[i] for x in xs); Y=sum(y[k] for y in ys)
        A=sum(sum(x[i] for x in xs[:j])*ys[j][k] for j in range(7))
        B=sum(sum(y[k] for y in ys[:j])*xs[j][i] for j in range(7))
        bracket=sum(x[i]*y[k] for x,y in zip(xs,ys))
        assert A+B+bracket==X*Y
print('Geometric mixed shuffle: 400 exact matrix entries passed.')
