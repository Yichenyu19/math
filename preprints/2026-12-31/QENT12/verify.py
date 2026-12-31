"""Exact arithmetic checks for the segmented twelve-register construction.
Usage: python3 verify.py . No third-party dependencies.
"""
from fractions import Fraction as F
from itertools import combinations, permutations
def cm(h,a,b,c=0): return h(a|c)+h(b|c)-h(c)-h(a|b|c)
def label(s): return sum(1<<('abcd'.index(x)) for x in s)
def proj(mask):
    p=0
    for i in range(12):
        if mask>>i&1:p |= (1<<(i//2)) if i<8 else 15 if i<10 else 6
    return p
def physical(mask,sign):return sum(1<<(2*j+sign) for j in range(4) if mask>>j&1)
def rows(s):
    U=F(1,s); z=1-U; al=F(s+1,2); be=F(s-1,2)
    return [(label(x),label(y),w) for x,y,w in (
      ('a','b',al-U),('b','a',U),('ab','cd',z),('d','a',z),
      ('ad','bc',F((s-1)*(s-2),s)),('a','c',be),('ac','',1),
      ('d','abc',s),('bd','',z),('c','abd',z))]
def Ms(t,h):
    P,Q,R=cm(h,1,2,4),cm(h,1,4,2),cm(h,2,4,1)
    D=cm(h,1,2)-cm(h,1,2,8)-cm(h,4,8)
    return -t*D+F(t*(t+3),2)*P+F(t*(t+1),2)*Q+R
def form(s,h):
    mu={};mu0={}
    for J,idx in ((15,8),(6,10)):
        minus,plus=1<<idx,1<<(idx+1)
        mu[J]=cm(h,physical(J,0)|minus,physical(J,1)|plus)
        mu0[J]=cm(h,minus,plus)
    gamma=3*s*(mu[15]-mu0[15])+(s-1)*(mu[6]-mu0[6])
    G=4*s*h(255)-3*s*mu[15]-(s-1)*mu[6]
    total=0
    for S,T,w in rows(s):
        b=h(physical(S|T,0))-h(physical(T,0))+gamma
        for j in range(4):
            if not (S>>j&1): continue
            k=4*s if j in (1,2) else 4
            m,p=1<<(2*j),1<<(2*j+1)
            b+=(2*k-1)*h(m|p)-k*h(m)-(k-1)*h(p)+(k-1)*gamma
        total+=w*b
    return s*total-(2*s-1)*G
def q(which,K):return int(bool(K&which))
def vs(K):
    r=K.bit_count()
    return 0 if not K else 2 if r==1 else 3 if r==2 and K!=12 else 4
for i in range(16):
    for j in range(16):
        assert vs(i)+vs(j)>=vs(i|j)+vs(i&j)
for s in range(2,26):
    for L in range(1,16):
        def f(K):return int(K==L)
        phi=sum(w*(f(S|T)-f(T)) for S,T,w in rows(s))
        assert phi==(2*s-1)*(f(15)-F(s-1,s)*f(6))+Ms(s-1,f)/F(s)
        assert form(s,lambda K:f(proj(K)))==Ms(s-1,f)
    for i in range(12):
        assert form(s,lambda K: int(bool(K&(1<<i))))==0
    for t in range(1,25):
        def ft(K):return (2*t+1)*vs(K)+2*q(5,K)+(t*t-F(1,2))*q(6,K)
        assert Ms(s-1,ft)==(s-1-t)**2-F(1,2)
    for k in (4,4*s):
        for m,p,d,gam in [(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1)]:
            def hz(l):return m if l==0 else p if l==k else d
            for j in range(1,k+1):
                v=d-m+hz(j-1)-m+hz(j)-p
                for l in range(j+1,k+1):v+=d-m+hz(l)-p+gam
                for l in range(j-2,-1,-1):v+=d-p+hz(l)-m+gam
                assert v==(2*k-1)*d-k*m-(k-1)*p+(k-1)*gam
print("s=2..25: 360 four-label basis restrictions; 360 arithmetic identities;")
print("288 physical modular basis tests; 576 exact separators;")
print("all component root positions and coefficient directions; 256 submodularity pairs: PASS.")
print("These are algebra checks, not a finite test of arbitrary quantum states.")
