"""Independent exact checks; the Laplace limit and integration by parts are analytic."""
import sympy as s
a,x=s.symbols('alpha x',positive=True);v=s.symbols('v')
curv=(a+1)/(2*a**2)+(a-1)*x**2/((1+x)*a**2)-(a-1)*(1+2*x)/(2*a**2)
L=2*(1+(2-a)*x)/(1+x)
assert s.factor(2*a**2*curv-L)==0
assert s.factor(s.diff(L,x)+2*(a-1)/(1+x)**2)==0
assert s.simplify(L.subs(x,-s.Rational(1,2))-2*a)==0
assert s.limit(L,x,s.oo)==2*(2-a)
assert s.expand((v*(1+x*(v-1)-x*(v-1)**2)-1)-(v-1)*(1+x-x*(v-1)**2))==0
# Independent direct radial Laplacian evaluated at a symbolic potential; Gaussian check.
d=s.symbols('d',positive=True)
S=s.symbols('S',positive=True); V=S/(2*a); f=s.exp(-d*V)
def lap(g): return 2*s.diff(g,S)+4*S/d*s.diff(g,S,2)
r1=s.expand(lap(f)/f/2);r2=s.expand(lap(lap(f))/f/4)
# Under the Gaussian escort S is gamma(shape=d/2,scale=2/d).
def E(g):
 return s.factor(sum(c*s.rf(d/2,k[0])*(2/d)**k[0] for k,c in s.Poly(g,S).terms()))
M1=a*E(r1);M2=a*(a-1)*E(r1**2)+a*E(r2)
assert s.factor(M1/(1-a)-d/(2*a))==0
assert s.factor(-d*(1-a)*(M2-M1**2)/M1**2-2)==0
print('PASS: radial limit, monotonicity, two boundary limits, cubic critical point, independent heat/Gaussian moment calibration.')

