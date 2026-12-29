# Exact rational enclosure for the illustrative constant; not a proof of the geometric theorem.
from fractions import Fraction as Q
from math import factorial

def partial(x,k):
    return sum(((-1)**j*x**(2*j)/factorial(2*j) for j in range(k+1)),Q(0))
lo=Q(739085133215160,10**15)
hi=Q(739085133215162,10**15)
# For x in [0,1], odd partial sums are lower, even upper.
assert partial(lo,9)>lo and partial(hi,10)<hi
assert Q(676512051899764,10**15)<1/(2*hi)<1/(2*lo)<Q(676512051899768,10**15)
print('PASS: rational root and reciprocal enclosure')
