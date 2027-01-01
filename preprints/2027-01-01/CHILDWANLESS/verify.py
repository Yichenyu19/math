"""Exact reproducibility check; Python 3 standard library. All enumerations here have 3 <= n <= 11."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from math import factorial,prod
from itertools import permutations
from argparse import ArgumentParser
p=ArgumentParser();p.add_argument("--both",action="store_true",help="also run direct enumeration, a slower independent check");args=p.parse_args()
def dp(n):
    stride=(n+1).bit_length(); inc=[1<<(stride*a) for a in range(n)]; mask=(1<<stride)-1
    states={0:Counter({0:1})}
    for i in range(n):
        nxt=defaultdict(Counter)
        for used,row in states.items():
            for j in range(n):
                if (used>>j)&1:continue
                dest=nxt[used|1<<j]; step=inc[(i+j)%n]
                for h,v in row.items(): dest[h+step]+=v
        states=nxt
    return Counter({tuple((h>>(stride*j))&mask for j in range(n)):v for h,v in next(iter(states.values())).items()})
def direct(n):
    H=Counter()
    for p in permutations(range(1,n)):
        m=[0]*n; m[0]=1
        for i,j in enumerate(p,1):m[(i+j)%n]+=1
        H[tuple(m)]+=1
    L=Counter()
    for m,v in H.items():
        for j in range(n):L[m[j:]+m[:j]]+=v
    return L
known=[27,256,3325,57024,1252783,35061760,1216835865,51558016000,2612630771971]
for n,k in enumerate(known,3):
    L=dp(n)
    if args.both:assert L==direct(n)
    assert sum(L.values())==factorial(n)
    P=sum(v*v*prod(factorial(j) for j in m) for m,v in L.items())
    margin=2**(n-1)*factorial(n)**3-n**n*P
    assert P==k and margin>0
    print(n,len(L),P,margin,flush=True)
def expint(x):
    x=Q(x)
    assert 0<=x<42
    lo=sum(x**j/factorial(j) for j in range(41))
    return lo,lo+x**41/factorial(41)/(1-x/42)
def lo(x):return expint(Q(x))[0]
def hi(x):return expint(Q(x))[1]
upper=[61499,69374,41906,18251,6525,2070,614,177,51,15,5]
for k,v in enumerate(upper,2):assert (hi(Q(29,500)*k*(k-1))-1)/factorial(k)<Q(v,10**6)
assert sum(upper)==200487 and Q(".44")**13/(1-Q(".44"))<Q(".00005")
# 3.14 < pi < 22/7 can for instance be obtained from Machin and alternating series:
def atan1inv(m):
    x=Q(1,m); n=8
    s=sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(n))
    return s,s+x**(2*n+1)/(2*n+1)
l5,u5=atan1inv(5);l239,u239=atan1inv(239)
assert Q("3.14")<16*l5-4*u239<16*u5-4*l239<Q(22,7)
assert Q("3.316")**2<11<Q("3.317")**2
assert Q("3.464")**2<12 and Q("3.6")**2<13
assert Q(11,7)/Q("3.316")-Q(1,11)+Q(1,363)<Q(".386")
assert lo("2.485")>12 and (Q("2.485")/2-1+Q(".386"))/11<Q(".058")
assert Q(11,7)/Q("3.464")<Q(".454") and hi(".454")<Q("1.58") and Q("1.58")/Q("3.6")<Q(".44")
assert lo(".185")>Q("1.202")
assert Q("3.14")/2-1/Q("3.316")-Q("3.317")/12>Q(".989")
assert lo("4.324")>24*Q(22,7) and (Q("4.324")-1)/Q("3.464")<Q(".960")
assert hi("4.27")<72 and Q(".772")-Q("4.27")/12<Q(".417")
assert hi(".69")<2 and Q(11,12)*Q(".69")>Q(".602")
print("All histogram and rational analytic checks passed.")

