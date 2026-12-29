"""Repeat the rational calculations. The text proves all n; samples here are checks."""
from fractions import Fraction as Q

for n in range(3,101):
    for k in (1,2,7,19):
        e = Q(1,10*n*n*k)
        b = e + (1-e)/n
        q = n*e
        M = (2*b-b*b-3*e/2)/(1-b)**2
        I = -b+b*b/2+M*(1-b)**2/2
        mu = (I+e*e/2)/(1-e)
        l,L = b-e,M*(1-b)
        C = max(Q(0),-b+M*(1-b))
        assert 0<q<b/2 and b<Q(1,2) and M>0
        assert I==-3*e/4
        assert mu==I-e*e/(4*(1-e)) and -e<mu<I<0
        assert (L-l)*(1-b)==b-e/2-b*e and L>l>0
        assert (b-e)/(1-e)==Q(1,n)
        assert mu==-b+(l+(n-1)*L)/(2*n)
        assert (n-1)*b+e>2*q
        assert -b<-q<n*mu and 0<=(C-I)/(C-mu)<1
print("392 exact parameter samples: all inequalities verified (not exhaustive).")

e,a,N=Q(1,36),Q(25,36),40000
p=lambda x:x*x-a*x
for n in (4,6):
    q=n*e
    tail=n*(1+e+e*e)/3-a*n*(1+e)/2
    T=-Q(217*n,15552)
    I=Q(1,3)-a/2
    C=1-a
    assert tail==-Q(109*n,7776) and n*I==-Q(n,72)
    assert tail+Q(2*n,N)<T<n*I
    assert n*(1+e)/2-Q(n,N)>q
    assert p(Q(1,2))==-Q(7,72)<T
    assert n*p(e)==-Q(n,54)<T
    assert p(q)==Q(n*(n-25),1296)<T
    assert N%2==0 and N%q.denominator!=0
    w=(n*C-n*I)/(n*C-T)
    assert w==Q(4968,4969)<1
    print(f"n={n}: F_tail={tail}, threshold={T}, mean={n*I}, width={w}")
