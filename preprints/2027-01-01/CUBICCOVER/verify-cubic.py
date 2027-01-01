"""Exact polynomial check of the four-parameter multiplication; requires sympy."""
import sympy as s
a,b,c,d,X=s.symbols('a b c d X')
A=s.Matrix([[0,2*(a*a-b*d),b*c-a*d],[1,a,-d],[0,b,-a]])
B=s.Matrix([[0,b*c-a*d,2*(d*d-a*c)],[0,-d,c],[1,-a,d]])
I=s.eye(3)
pairs=[(A*B,B*A),(A*A,2*(a*a-b*d)*I+a*A+b*B),
       (B*B,2*(d*d-a*c)*I+c*A+d*B),(A*B,(b*c-a*d)*I-d*A-a*B)]
for left,right in pairs:
    assert (left-right).applyfunc(s.expand)==s.zeros(3)
G=s.Matrix([[(L*R).trace() for R in [I,A,B]] for L in [I,A,B]])
assert s.expand(G.det()-s.discriminant(b*X**3+3*a*X**2+3*d*X+c,X))==0
print('PASS: commutation, all three multiplication identities, and trace determinant.')
