"""Symbolic checks of the scalar derivative formulas; not a proof of geometry."""
import sympy as s

w,b,g=s.symbols("w b g", positive=True)
phi=w*(1-w**g)**b
phi1=(1-w**g)**(b-1)*(1-(1+b*g)*w**g)
phi2=-b*g*w**(g-1)*(1-w**g)**(b-2)*(1+g-(1+b*g)*w**g)
for name,expr,common in [("phi prime",s.diff(phi,w)-phi1,(1-w**g)**(b-1)),("phi second",s.diff(phi,w,2)-phi2,(1-w**g)**(b-2))]:
    # All power bases w and 1-w**g are strictly positive on 0<w<1.
    assert s.simplify(s.powsimp(expr/common, force=True))==0
    print(f"PASS: {name}")

# Treat x=t^(1/m) as independent: t x'=x/m.
m,x=s.symbols("m x", positive=True)
a=(m+1)/(m+2)
b=m/(m+2)
assert s.simplify(a+b/m-1)==0
assert s.simplify(1/(1+b/(m*a))-a)==0
assert s.simplify(a-(1-1/m))==2/(m*(m+2))
# Derivative after taking out t^(a-1)(1-x)^(b-1).
p1=a*(1-x)-b*x/m
assert s.simplify(p1-(a-x))==0
# Differentiate psi' once and take out t^(a-2)(1-x)^(b-2).
p2=(a-1)*(1-x)*(a-x)-(b-1)*x/m*(a-x)-(1-x)*x/m
expected=-(a-(1-1/m)*x)/(m+2)
assert s.factor(p2-expected)==0
print("PASS: psi prime, psi second and the two threshold identities")
print("Symbolic checks complete; signs and endpoint analysis are argued in Lemma 3.")
