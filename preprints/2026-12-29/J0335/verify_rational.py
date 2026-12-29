"""Independent exact arithmetic for the nine-node and smoothing margins.

This does not enumerate loops or numerically approximate a Riemannian metric.
The analytic proof reduces the metric theorem to these rational comparisons.
"""
from fractions import Fraction as Q

def alternating_atan(x, n):
    return sum(((-1)**k*x**(2*k+1)/Q(2*k+1) for k in range(n)), Q(0))

# For even n the alternating sum is a lower bound; one extra term is upper.
pi_lo = 16*alternating_atan(Q(1,5),16) - 4*alternating_atan(Q(1,239),9)
pi_hi = 16*alternating_atan(Q(1,5),17) - 4*alternating_atan(Q(1,239),8)
assert Q(333,106)<pi_lo<pi_hi<Q(355,113)<4
p=Q(8,15)
d=Q(56,125)
L=Q(1,3)+d
a_lower=Q(707106,10**6)
sqrt3_upper=Q(1732051,10**6)
assert 2*(a_lower**2)<1 and sqrt3_upper**2>3
assert Q(1,2)<L<1
assert 1-2*p*p>0 and 12*p**4<4*(1-2*p*p)
r_num = [9002,8912,8797,8650,8459,8202,7849,7342,6565]
c_num = [866025,831469,793352,751837,707103,659339,608749,555548,499964]
for j in range(9):
    x = Q(355*(8+j),113*48)
    c = 1-x*x/2+x**4/24-x**6/720
    # Certify x in [0, pi/2] and decreasing Taylor terms.
    assert 0 < x < Q(333,212) < pi_lo/2
    assert x*x < 2 
    c_l=Q(c_num[j], 10**6)
    r=Q(r_num[j], 10**4)
    assert 0<c_l<=c
    assert 0<r<1 and 2*c_l*c_l*(1-r*r)>p*p
    # Positive integer numerators after clearing denominators.
    integer_margin=2*225*c_num[j]**2*(10**8-r_num[j]**2)-64*10**20
    assert integer_margin>0
    print(f'node {j}: PASS; integer slack = {integer_margin}')
trap=Q(r_num[0]+r_num[-1]+2*sum(r_num[1:-1]),160000)
assert trap == Q(131989,160000)
lower=p*a_lower+trap/3+d*Q(r_num[0]+r_num[-1],20000)
upper=Q(106,333)+d*sqrt3_upper/2
epsilon=Q(1,100000)
error=8*epsilon
assert lower>Q(100080,100000)
assert upper<Q(70630,100000)
assert lower-error>1
assert upper+error<Q(7064,10000)<a_lower
print(f'Machin bounds: PASS')
print(f'period and derivative bounds: PASS')
print(f'trapezoid average lower = {trap}')
print(f'unsmoothed calibration lower = {lower}')
print(f'unsmoothed volume upper = {upper}')
print(f'post-smoothing calibration lower = {lower-error}')
print(f'post-smoothing volume upper = {upper+error}')
print('ALL EXACT ASSERTIONS PASS')
