"""Checks the Bell/moment computations exactly, independently of LaTeX transcription."""
import sympy as S
q=S.Rational
t,x,n=S.symbols('t x n')
r3,r4,r5=S.symbols('r3 r4 r5')
b0,b1,b2,b12,c0,c1,D,X,W=S.symbols('B0 B1 B2 B12 C0 C1 D X W')
# Scale theta=1 by homogeneity. Bell recursion through degree five.
g=[0,1,-(1+n),2*r3+b0,-6*r4-12*b1-c0,24*r5+60*b2+60*b12+20*c1+30*X+D]
B=[S.Integer(1)]
for j in range(1,6): B.append(S.expand(sum(S.binomial(j-1,k-1)*g[k]*B[j-k] for k in range(1,j+1))))
D4=6*r4-8*r3-3*(1+n)**2+6*(1+n)-1+c0+12*b1-4*b0
assert S.expand(-B[4]-D4)==0
M=24*r5-30*r4-20*n*r3+6+20*n+15*n**2
assert S.expand(B[5]-(M+D+20*c1+30*X-5*c0+60*b2+60*b12-60*b1-10*n*b0))==0
k=q(22,3);u=q(315,176);v=-q(15,11);w=-q(15,22);z=-q(75,176)
J2=D+9*c1+8*X-5*c0+q(16,3)*b2+q(32,3)*b12-20*b1+q(25,4)*b0
grad=u*(2*b2+b12)+2*v*b1+(w*n+z)*b0
eq18=J2+k*((c1+3*X+b12)+2*grad)+q(11,3)*c1+q(13,6)*b2+q(63,4)*b12+M
assert S.expand(B[5]-eq18)==0
mu=[1,1,1+n,r3,r4,r5]
def expect(poly):return S.expand(sum(c*mu[j[0]] for j,c in S.Poly(poly,x).terms()))
base=1408*(M-k*expect(x*(u*x*x+v*x+w*n+z)**2))
assert S.expand(base-(717*r5+8160*r4-(2960*n+3450)*r3-2880*n*n-9040*n-5427))==0
end=base.subs({r3:(1+n)**2,r4:(1+n)**3,r5:(1+n)**4})
assert S.expand(end-(717*n**4+8068*n**3+16532*n*n+8448*n))==0
assert S.expand(2*(r4-(1+n)**2)+3*n*n+4*expect((x*x-x-n)**2)-(6*r4-8*r3-3*(1+n)**2+6*(1+n)-1))==0
print('PASS: exponential Bell derivatives 4/5, both square remainders, slot square algebra, scalar moment bound and coefficients (exact rationals).')

