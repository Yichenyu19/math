"""Independent de Moivre/formal-series division check, exact integers and Fractions."""
import json
from fractions import Fraction
from math import comb, factorial
from pathlib import Path
K=100
witness=[0]*K
for n in range(2,22):
    m=n-1
    h=[Fraction(1)]
    moment=1
    for k in range(1,K+1):
        a=(-1)**k*sum((-1)**j*comb(m,j)*(m-2*j)**(2*k+m) for j in range(m+1))
        assert a%2**m==0
        S=a//2**m
        moment*=2*(n+2*k-2)
        h.append(Fraction(moment*S,factorial(2*k+m)))
    # Taylor coefficients of h'/h, rather than logarithmic derivative recursion.
    q=[]
    for k in range(1,K+1):
        coeff=k*h[k]-sum(h[j]*q[k-1-j] for j in range(1,k))
        q.append(coeff)
        if witness[k-1]==0 and ((k%2==1 and coeff<0) or (k%2==0 and coeff>0)):
            witness[k-1]=n
    if all(witness):
        break
assert all(witness)
expected=json.loads((Path(__file__).with_name('low-orders-replay.json')).read_text())
assert expected==witness
print(json.dumps({"witness":witness,"matched":True,"count":len(witness)}))
