#!/usr/bin/env python3
"""Independent literal checker for the mathematical inequalities in the paper.
No search, floating point, or third-party packages. Run without Python -O.
"""
from fractions import Fraction as F
from math import comb
from pathlib import Path
from collections import Counter
import json
M = F(303, 50)
# A polynomial in x is a sparse dict power -> rational coefficient.
def constant(a): return {0:F(a)}
def plus(*args):
    p={}
    for a in args:
        for i,v in a.items(): p[i]=p.get(i,F(0))+v
    return {i:v for i,v in p.items() if v}
def scale(p,s): return {i:s*v for i,v in p.items() if s*v}
def minus(a,b): return plus(a,scale(b,-1))
def times(a,b):
    p={}
    for i,v in a.items():
        for j,w in b.items(): p[i+j]=p.get(i+j,F(0))+v*w
    return {i:v for i,v in p.items() if v}
ONE=constant(1)
X={1:F(1)}
def at(p,x): return sum((v*x**k for k,v in p.items()),F(0))
def upper(p):
    n=max(p,default=0)
    if n<2: return max(at(p,F(0)),at(p,F(1)))
    if n==2:
        candidates=[F(0),F(1)]
        if p[2]<0:
            v=-p.get(1,F(0))/(2*p[2])
            if 0<v<1:candidates.append(v)
        return max(at(p,x) for x in candidates)
    b=tuple(sum((p.get(k,F(0))*F(comb(i,k),comb(n,k)) for k in range(i+1)),F(0)) for i in range(n+1))
    def rec(b,depth):
        if not depth:return max(b)
        # Bernstein restriction to [0,1/2] and [1/2,1].
        left=tuple(sum((F(comb(i,j),2**i)*b[j] for j in range(i+1)),F(0)) for i in range(n+1))
        right=tuple(sum((F(comb(n-i,j-i),2**(n-i))*b[j] for j in range(i,n+1)),F(0)) for i in range(n+1))
        return max(rec(left,depth-1),rec(right,depth-1))
    return rec(b,9)
def theta(a):
    t=min(F(1),max(F(0),a))
    if t in (0,1):return t
    c=-(-t.denominator//t.numerator)
    assert c>=2 and F(c-1)<1/t<=c
    return F(2,c*(c+1))*(2*c-1/t)
def lower(t):
    th=theta(t)
    return (1-th)*M-(3-th)
def base(r,w,m):
    t=scale(X,r);s=X
    h=times(times(t,s),plus(ONE,scale(minus(ONE,t),w)))
    return minus(t,scale(h,1/m)),minus(s,h)
def bonus(c,edges,L=300):
    T=F(1,c-1)
    prob=[(1-T)**c]
    for k in range(2,L+1):
        prob.append(F(c,k-1)*comb((c-1)*k,k-2)*T**(k-1)*(1-T)**((c-2)*k+2))
    ans=F(0)
    for a,b in zip(edges,edges[1:]):
        a,b=F(a,1000),F(b,1000)
        unoccupied=sum((p*((1-a)**k-(1-b)**k)/k for k,p in enumerate(prob,1)),F(0))/(b-a)
        ans+=F(2,c)*(b-a)*max(F(0),lower(1-unoccupied))
    return ans
B6=F(253,10000);B4=F(246,10000)
assert bonus(6,[0,6,19,101,106])>=B6
assert bonus(4,[0,5,13,65,68])>=B4
rows=json.loads(Path(__file__).with_name('certificate.json').read_text())
last=F(0); worst=None; counts=Counter()
for a,b,choices,spl in rows:
    a,b=F(a),F(b)
    assert a==last and a<b<=F(1,2) and len(choices)==1 and spl is None
    last=b;lo=a/(1-a);hi=b/(1-b)
    c=choices[0];mode,*args=c;counts[mode]+=1
    assert all(type(j)==int for j in c)
    if mode==0:
        i,j=args;assert 0<=i<=40 and j==0
        lam=F(i,40)
        # Both extrema in u; the worst complement deficit is 2(1-lambda).
        margin=lower(max(1-lam,lam*hi))-2*(1-lam)
    elif mode in (1,7,10,12,13):
        if mode in (1,7):
            assert args==[40,40]
            w=F(0) if mode==1 else F(1);m=1+w
        elif mode==10:
            i,j=args;assert 0<=i<=100 and j==0
            w=F(i,100);m=1+w
        else:
            assert len(args)==(4 if mode==12 else 2)
            w=F(args[0],10**6);m=F(args[1],10**6)
        assert 0<=w<=1 and m>=1+w
        p_hi,_=base(hi,w,m);_,s_lo=base(lo,w,m)
        Tp,Ts=upper(p_hi),upper(s_lo)
        if mode in (1,7,10):
            margin=m*lower(Tp)+lower(Ts)-2*(1+w)
        else:
            assert Tp<=F(1,5) and Ts<=F(1,3)
            budget=2*(1+w)+m*F(8,3)+F(5,2)-(m*F(2,3)+F(1,2))*M
            if mode==13:
                margin=m*B6+B4-budget
            else:
                lam,mu=F(args[2],100),F(args[3],100)
                assert 0<=lam<=1 and 0<=mu<=1
                def second(r):
                    p,s=base(r,w,m)
                    return plus(scale(X,lam*r),scale(p,3*(1-lam))),plus(scale(X,mu),scale(s,2*(1-mu)))
                p,s=second(hi);T2=upper(times(p,minus(ONE,s)))
                p,s=second(lo);S2=upper(times(s,minus(ONE,p)))
                R=max(3*(1-lam)/m,2*(1-mu))
                margin=lower(T2)+lower(S2)-2-R*budget
    else:raise AssertionError('Unsupported certificate mode')
    assert margin>0,(a,b,margin)
    worst=margin if worst is None else min(worst,margin)
assert last==F(1,2) and len(rows)==200
assert worst==F(222143,6000000000)
print('PASS independent exact',len(rows),'cells; modes',dict(sorted(counts.items())))
print('minimum strict margin =',worst,'at M =',M)
