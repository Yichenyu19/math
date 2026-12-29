"""Exact rational arithmetic only: reproduce the two pivot gaps."""
from fractions import Fraction as F
g=F(771561,8000000)
T=F(1,64)+g/8
p=F(899,2000)
a=p**6+g*p**2-T
b=(1-p)**6-T
common=64_000_000_000_000_000_000
threshold=F(1,20000)
assert 0<g<1 and 0<p<1
assert T==F(11,20)**6==F(1771561,64000000)
assert a==F(3499630454144601,common)
assert b==F(9685048138156601,common)
assert a>threshold and b>threshold
assert p**6+g*p**2>T and (1-p)**6>T
assert 2*F(1,80000)==F(1,40000)
print("g =",g,"T =",T,"p0 =",p)
print("First gap =",a,"second gap =",b)
print("Common denominator =",common)
print("Gap numerators =",a*common,b*common,"threshold numerator =",threshold*common)
print("Strict margins in numerator units =", (a-threshold)*common,(b-threshold)*common)
print("PASS: all exact rational comparisons.")
