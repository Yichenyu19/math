from fractions import Fraction
import math
def gamma_half_num(i):
    if i % 2 == 0:
        return Fraction(math.factorial(i//2-1)),0
    j=(i-1)//2
    return Fraction(math.factorial(2*j),4**j*math.factorial(j)),1
def r(n):
    a,ea=gamma_half_num(n+2)
    b,eb=gamma_half_num(3)
    c,ec=gamma_half_num(n+3)
    return (2*a/b/c)**2*Fraction(n+2,12),ea-eb-ec
for n in (8,9,10,11):
    print(n,r(n))
assert r(8)==(Fraction(2621440,297675),-2)
assert r(9)==(Fraction(14553,16384),0)
assert r(10)==(Fraction(4194304,480249),-2)
assert 2621440*49*7>6*297675*484
assert 4194304*2500*9<8*480249*24649
assert Fraction(14553,16384)>Fraction(7,8)
assert Fraction(14553,16384)<Fraction(9,10)
print("PASS")
