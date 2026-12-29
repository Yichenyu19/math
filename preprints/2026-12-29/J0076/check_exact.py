from fractions import Fraction as Q
import sympy as s
for k,L in enumerate([640,184,101,67,49],1):
 a=Q(k+1,(2*k+1)*(2*k-1))*Q(99,100)**(4*k)
 assert a>Q(L,1000)
 print(f"{k}: {a} > {Q(L,1000)}")
assert sum([640,184,101,67,49])==1041
x,n=s.symbols('x n')
P=2*x*x+2*(n+2)*x
D=2*x*x+3*(n+1)*x+2*n*(n+2)
r=s.expand(D**2-P**2-(n-1)*P*D/x-(s.diff(P,x)*D-P*s.diff(D,x)))
assert s.expand(r-(2*(n+1)*(n+2)*(n+3)*x+3*(n+1)*(n+3)*x*x))==0
print("Riccati residual:",s.factor(r))
