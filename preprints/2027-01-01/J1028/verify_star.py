"""Exact checks of phase endpoints for d=5,6,7. Python 3: python verify_star.py.
No floats are used in assertions. Candidate roots are fixed decimal rationals.
The analytic reduction, first-crossing guards and maximal inequality are in the paper.
"""
from fractions import Fraction as Q
from math import factorial

ROOTS = {
5:["2.03527263297436001620093890645439240302757757026182693564772998200973972","0.841017102958019013358327215053315912339661188239843175224194383254773322","0.798667720728367952928135793881065405146514103360281201240941453132022376","0.939994409596016818284849653363678106019275977538395023129467994846381327"],
6:["2.1588266533083903512408945616968608593053900214394885779817330456239404","0.857329079664304064636420634995875090464693115163349089139230849610920142","0.769065133740261285492168872175729229468777953014799602584185728304033933","0.77139249383888201963972836752995089720336728762062872357238937636865888","0.927705612249626132861619036530472474976116363923857410817083610698850361"],
7:["2.27328911539001692640003640882851080249460547789106597598063598628118256","0.885683009236376594863678455649700045591441761000095409529651209949813014","0.775098551520926917197910389959676242756523016506763795790872701774284687","0.736019472675568660241020205930024368423257122114119759919174329973152561","0.755680218155526928721731973755701532942434153530328989220914687850975409","0.919784863934883423644739332970689215997765573107342373123925138472296996"]
}
ORDER=100
ROUND=10**60

def matrix(d,k):
    # Construct rows directly from the ode instead of updating columns.
    q=d-k
    B=[[Q(0) for j in range(d+2)] for i in range(d+2)]
    for j in range(k,d):
        B[k][j]=-Q(1,q)
        B[d+1][j]=Q(1,q)
    B[k][k]-=1
    for i in range(k+1,d+1):
        B[i][i-1]=1
        if i<d: B[i][i]=-1
    assert max(sum(abs(x) for x in row) for row in B)<=2
    return [[(j,x) for j,x in enumerate(row) if x] for row in B]

def mul(B,u):
    return [sum((c*u[j] for j,c in row),Q(0)) for row in B]

def approx(B,y,s):
    # Horner evaluation of the Taylor sum, structurally independent of term recurrence.
    z=y[:]
    for j in range(ORDER,0,-1):
        z=[v+s*w/j for v,w in zip(y,mul(B,z))]
    return z

def log_enclosure(x):
    z=(x-1)/(x+1)
    s=Q(0)
    for j in range(ORDER,-1,-1):
        s=Q(1,2*j+1)+z*z*s
    mid=2*z*s
    err=2*abs(z)**(2*ORDER+3)/((2*ORDER+3)*(1-z*z))
    return mid,err

def signed_logs(terms):
    mid=err=Q(0)
    for c,x in terms:
        L,E=log_enclosure(x)
        mid+=c*L;err+=abs(c)*E
    return mid-err,mid+err

def verify(d):
    y=[Q(1)]+[Q(0)]*(d+1); E=Q(0)
    for k,S in enumerate(ROOTS[d]):
        q=d-k; b=3 if k==0 else 1; C=3**(2*b)
        s=Q(S); h=Q(1,10**(12+7*(d-2-k)))
        assert 0<s-h<s+h<b and (k!=0 or s+h<Q(d,2))
        assert max(map(abs,y))+E<2 and y[k]>E and sum(y[k:d])>q*E
        if q==2:
            assert s+h<Q(19,20) and 3*(y[k]-E)>sum(y[k:d])+q*E
        B=matrix(d,k)
        bound=C*E+Q(2*C*(2*b)**(ORDER+1),factorial(ORDER+1))
        assert approx(B,y,s-h)[k]>bound
        assert approx(B,y,s+h)[k]<-bound
        y=[Q(round(v*ROUND),ROUND) for v in approx(B,y,s)]
        y[k]=Q(0);E=bound+4*C*h+Q(1,ROUND)
        print(f'd={d} phase={k} certified signs; midpoint physical time={float(y[d+1]):.12f}; error={float(E):.4g}')
    f=1-y[d+1]-y[d-1]/2
    low=f-Q(3,2)*E; high=f+Q(3,2)*E
    if d==7:
        assert low>Q('.34270') and high<Q('.34271')
        a=Q('.342')
        lowrate,highrate=signed_logs([(Q(d,2)*(1-2*a),1-2*a),(-(d-1)*(1-a),1-a),(a,a)])
        assert lowrate>Q('.01')
        print('first moment exponent margin',float(lowrate))
    else:
        beta,p,a,cut={5:(Q('12.9'),Q('.4879'),Q('.37935'),Q('.3794')),6:(Q('13.96'),Q('.4426'),Q('.356'),Q('.35967'))}[d]
        assert low>cut>a
        L,U=signed_logs([(Q(1),1+(beta-1)*(1-p)**d),(-Q(d,2),1-p*p*(1-1/beta)),(-a,beta)])
        assert U<0
        print('replica certificate upper',float(U))
    print(f'PASS d={d}, lower={float(low):.12f}, upper={float(high):.12f}')
for d in (5,6,7): verify(d)
