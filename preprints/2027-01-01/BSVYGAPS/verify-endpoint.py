"""Exact rational checks for the finite enclosures in Section 5.
Analytic implications, phase averages, angular estimates, and Gamma-convergence
are proved/cited in the paper; this script is not a substitute for them.
"""
from fractions import Fraction as F
def lt_power(x,a,y):  # x^a < y; all arguments positive
    return x**a.numerator < y**a.denominator
def ug_lt(g,y):
    m,n=g.numerator,g.denominator
    return (2*g/(g+1))**m*(2/(g+1))**n<y**n
def rat(n,d=1):return F(n,d)
checks=[
 ug_lt(rat(61,50),rat(253,250)),
 ug_lt(rat(5,4),rat(203,200)),
 lt_power(rat(146,1000),rat(4,9),rat(427,1000)),
 lt_power(rat(427,1000),rat(11,5),rat(154,1000)),
 ug_lt(rat(4,3),rat(103,100)),
 lt_power(rat(1,10),rat(2,5),rat(45,100)),
 lt_power(rat(45,100),rat(9,4),rat(167,1000)),
 ug_lt(rat(3,2),rat(263,250)),
 lt_power(rat(1,2),rat(7,3),rat(199,1000)),
 ug_lt(rat(5,2),rat(3,2)),
 288<289,
 rat(253,250)*(rat(5,6)+rat(154,1000))<1,
 rat(203,200)*(rat(50,61)+rat(154,1000))<1,
 rat(103,100)*(rat(4,5)+rat(167,1000))<1,
 rat(263,250)*(rat(3,4)+rat(199,1000))<1,
 rat(15,16)<1, rat(567,640)<1, rat(19,24)<1,
 2*(rat(1,3)+rat(1,81))>rat(11,16), # lower for log 2; gives log 4>11/8
 1+1+rat(1,2)+rat(1,6)+rat(1,24)>rat(8,3) # e^-1<3/8
]
assert all(checks),[i for i,x in enumerate(checks,1) if not x]
print(f'{len(checks)} exact finite checks passed.')

