"""Non-rigorous numerical cross-check of divided-difference Fourier formulas.

The character Laurent polynomial is computed with exact rational
coefficients, then each genuine Fourier mode is evaluated with the
sine-power beta identity using mpmath (70 decimal digits). This check
does not replace the analytic proof or certify any infinite series.
"""
from fractions import Fraction
from math import comb, factorial
import mpmath as m
m.mp.dps = 70

def coeffs(lam):
    N = len(lam)
    l0 = min(lam)
    a = [Fraction(0)] * (max(lam)-l0+1)
    for x in lam:
        p = 1
        for y in lam:
            if x != y:
                p *= x-y
        a[x-l0] = Fraction(factorial(N-1), p)
    for _ in range(N-1):
        q = [Fraction(0)] * (len(a)-1)
        q[-1] = a[-1]
        for j in range(len(q)-2, -1, -1):
            q[j] = a[j+1] + q[j+1]
        assert a[0] == -q[0]
        a = q
    return [(l0+i, m.mpf(c.numerator)/c.denominator)
            for i,c in enumerate(a) if c]

def r_char(lam, alpha):
    return sum(c*(-1 if j%2 else 1)*m.gamma(1+alpha/2)**2
               *m.rgamma(1+alpha/2+j)*m.rgamma(1+alpha/2-j)
               for j,c in coeffs(lam))

def phi(x, N, alpha):
    b = alpha+1
    d = N-1-b
    if alpha == int(alpha) and int(alpha)%2 == 0:
        a = int(alpha)//2
        if d >= 0:
            return m.mpf(comb(N-2-a-x,int(d))) if x <= a else m.mpf(0)
        h = int(-d-1)
        t = a-x
        return m.mpf((-1)**(h-t)*comb(h,t)) if 0 <= t <= h else m.mpf(0)
    z = x+alpha/2-N+2
    if alpha == int(alpha) and int(alpha)%2 and d >= 0:
        return m.rf(z,d)*(m.digamma(z)+m.digamma(z+d))
    return m.gamma(z+d)/m.gamma(z)

def F(lam, alpha):
    N = len(lam)
    return sum(phi(x,N,alpha)/m.fprod(x-y for y in lam if y != x)
               for x in lam)

count = 0
maxerr = m.mpf(0)
for N in range(1,6):
    for alpha in map(m.mpf,['-.75','-.2','0','.25','1','2','3','4','7.5']):
        l0 = tuple(range(N))
        f0 = F(l0,alpha)
        assert abs(f0)>m.mpf('1e-20')
        for lam in [l0,tuple(range(-N,0)),tuple(2*i-N for i in range(N)),
                    tuple(3*i-2 for i in range(N))]:
            err = abs(r_char(lam,alpha)-F(lam,alpha)/f0)
            maxerr = max(maxerr,err)
            assert err < m.mpf('1e-55'), (N,alpha,lam,err)
            count += 1
print('Numerical cross-check (not proof):',count,
      'exact Laurent-character tuples vs normalized phi divisions; max error',
      m.nstr(maxerr,5))
