from fractions import Fraction as F
from math import factorial
def bin_exp(x,n=70):
    l=sum((x**k/F(factorial(k)) for k in range(n+1)),F(0))
    t=x**(n+1)/F(factorial(n+1))
    assert x<n+2
    return l,l+t/(1-x/F(n+2))
def atanh_arc(x,n):
    s=sum(((-1)**k*x**(2*k+1)/F(2*k+1) for k in range(n)),F(0))
    t=(-1)**n*x**(2*n+1)/F(2*n+1)
    return min(s,s+t),max(s,s+t)
lo,hi=atanh_arc(F(1,5),12); l2,h2=atanh_arc(F(1,239),5)
pilo,pihi=16*lo-4*h2,16*hi-4*l2
assert F('3.1415')<pilo<pihi<F('3.1416')
assert sum((F(1,k) for k in range(1,21)),F(0))<F('3.598')
assert sum((F(1,k) for k in range(1,101)),F(0))>F('5.1873')
assert bin_exp(F('2.995'))[1]<20
assert bin_exp(F('4.606'))[0]>100
assert bin_exp(F('0.69'))[1]<2<bin_exp(F('0.70'))[0]
assert bin_exp(F('0.64'))[1]<1/F('.526')
assert F('.685')**2*bin_exp(F('.75'))[1]<1
assert 2*F(5,42)*F(97,89)<F('.510')**2
assert F('3.14')*24>F(42,5)**2
assert F('2.7')**8*5>1/F('.009')**2
assert F('2.7')**32>10**12
assert bin_exp(F(1))[0]>F('2.7')
assert F('0.7978')**2*pihi<2<F('0.7980')**2*pilo
print('PASS rational analytic constants (including Machin pi enclosure)')
