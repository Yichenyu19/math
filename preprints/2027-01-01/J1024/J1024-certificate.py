"""Exact rational checks for the worked example gamma=pi (Python 3)."""
from fractions import Fraction as Q

def atan_iv(q):
    # Alternating partial sums with 40 and 41 terms, respectively.
    lo=sum((-1)**i*Q(1,(2*i+1)*q**(2*i+1)) for i in range(40))
    return lo,lo+Q(1,81*q**81)
u,v=atan_iv(5); w,x=atan_iv(239)
P=Q("3.14159265358979323846264338327950288")
T=P+Q(1,10**35)
assert P < 16*u-4*x <= 16*v-4*w < T  # Machin

def pos_series(first,ratio,N=28):
    # Ratios of consecutive terms are nonnegative and decreasing.
    term=first
    total=term
    for k in range(N):
        term*=ratio(k)
        total+=term
    rho=ratio(N)
    assert 0<=rho<1
    return total,total+term*rho/(1-rho)

def H(s):
    # H=exp(a)G. S=(sinh(s)-s)/s^2; B=int_0^1 exp(a*(1-t^2))dt.
    S=pos_series(s/6,lambda k:s*s/((2*k+4)*(2*k+5)))
    def B(a):
        return pos_series(Q(1),lambda k:2*a/(2*k+3))
    b0=B(s*s/(4*T))[0]
    b1=B(s*s/(4*P))[1]
    return S[0]-s*b1/(2*P), S[1]-s*b0/(2*T)

def exp_iv(a):
    return pos_series(Q(1),lambda k:a/(k+1),N=38)

def coshm1_iv(s):
    return pos_series(s*s/2,lambda k:s*s/((2*k+3)*(2*k+4)))
L=Q("2.83008358278248")
U=Q("2.83008358278249")
assert H(L)[0]>0 and H(U)[1]<0
cl=L*L*exp_iv(L*L/(4*T))[0]/(2*coshm1_iv(U)[1])
cu=U*U*exp_iv(U*U/(4*P))[1]/(2*coshm1_iv(L)[0])
assert Q("1.0095812920858")<cl<=cu<Q("1.0095812920859")
print("PASS (exact fractions): 2.83008358278248 < s_pi < 2.83008358278249")
print("PASS (exact fractions): 1.0095812920858 < C_pi < 1.0095812920859")
