"""Independent exact verification of the 7-to-3 cube projection certificate.
Python stdlib only. Sign filtering uses bitsets of assignments, catalogue
normalization uses topological elimination, and positivity uses rational
quadratic-field Schur complements, not JS Bareiss elimination.
"""
from itertools import combinations, permutations, product
from fractions import Fraction
from functools import reduce

TYPES=[
"+++++++++++++++++++-++++++++-----+-",
"+++++++++++++++++++-++++++++--+----",
"+++++++++++++++++++-+++++++++-+----",
"++++++++++++++++++++++++++--++--+++",
"++++++++++++++++++++++++++-+++--+++",
"+++++++++++++++++++++++++++++-+----",
"+++++++++++++++++++++++++++++-++---",
"+++++++++++++++++++++++++++++-+++--",
"+++++++++++++++++++++++++++++++++--",
"++++++++++++++++++++++++++++++++++-",
"+++++++++++++++++++++++++++++++++++",
]
U=[[-14295,2399,64057],[-3891,-56415,-33401],[58837,-12920,-27017],
   [26576,-32544,48859],[52459,23137,32732],[30671,-55692,10501],
   [-43816,-44144,21963]]
I=tuple(sorted(combinations(range(7),3),key=lambda a:a[::-1]))
REST=tuple(a for a in I if 0 not in a)
IX={a:i for i,a in enumerate(I)}
RI={a:i for i,a in enumerate(REST)}
def parity(t):
    return (-1)**sum(a>b for j,a in enumerate(t) for b in t[j+1:])
def det(A):
    n=len(A)
    return sum(parity(perm)*reduce(lambda a,b:a*b,(A[i][j] for i,j in enumerate(perm)),1)
               for perm in permutations(range(n)))
gram=[[sum(row[i]*row[j] for row in U) for j in range(3)] for i in range(3)]
detG=det(gram)
sumM=sum(abs(det([U[i] for i in t])) for t in I)
diff=10_000**2*sumM**2-56038**2*detG
assert detG>0 and diff>0
assert (detG,sumM,diff)==(1000019457489179337051782643100,5603939593731370,95351493774262352126749225229763600)
a=3*10**16-7*65465367**2
b=173205081**2-3*10**16
c=2*56038*65465367-19535*373205081-465*10**8
assert min(a,b,c)>0
print("witness",detG,sumM,diff,"radical margins",a,b,c,flush=True)

# Simultaneous bit operations: bit m indicates normalized sign mask m.
N=1<<20
full=(1<<N)-1
variables=[]
for j in range(20):
    if j<3:
        v=bytes([0xaa,0xcc,0xf0][j:j+1])*(N//8)
    else:
        r=1<<(j-3)
        v=(bytes(r)+bytes([255])*r)*(N//(16*r))
    variables.append(int.from_bytes(v,'little'))
def maskneg(*t):
    key=tuple(sorted(t))
    b=0 if 0 in key else variables[RI[key]]
    return b if parity(t)>0 else b^full
good=full
tested=0
for h in range(7):
    for a,b,c,d in combinations([i for i in range(7) if i!=h],4):
        x=maskneg(h,a,b)^maskneg(h,c,d)
        y=maskneg(h,a,c)^maskneg(h,b,d)^full
        z=maskneg(h,a,d)^maskneg(h,b,c)
        good &= (x^y)|(x^z)
        tested+=1
assert tested==105
gbytes=good.to_bytes(N//8,'little')
goodset={i*8+j for i,v in enumerate(gbytes) if v for j in range(8) if (v>>j)&1}
assert len(goodset)==908
def chi(s,i,j,k):
    if len({i,j,k})<3:return 0
    t=(i,j,k)
    return parity(t)*(1 if s[IX[tuple(sorted(t))]]=='+' else -1)
orbits=[]
for s in TYPES:
    own=set()
    for h in range(7):
        old=[i for i in range(7) if i!=h]
        for e in product((1,-1),repeat=7):
            # Remove a source with positive oriented pairs to all remaining.
            rem=set(old); order=[]
            while rem:
                sources=[i for i in rem if all(i==j or chi(s,h,i,j)*e[h]*e[i]*e[j]==1
                                               for j in rem)]
                if len(sources)!=1:break
                order.append(sources[0]);rem.remove(sources[0])
            if rem:continue
            mp=[h]+order
            ans=sum(1<<r for r,(i,j,k) in enumerate(REST)
                    if chi(s,mp[i],mp[j],mp[k])*e[mp[i]]*e[mp[j]]*e[mp[k]]==-1)
            own.add(ans)
    orbits.append(own)
assert set.union(*orbits)==goodset
assert sum(map(len,orbits))==len(goodset)
print("sign checks",tested,"survivors",len(goodset),"orbit sizes",list(map(len,orbits)),flush=True)

# Exact Q(sqrt(3)) pairs of Fraction; Schur complement positive pivots.
def add(x,y):return (x[0]+y[0],x[1]+y[1])
def sub(x,y):return (x[0]-y[0],x[1]-y[1])
def mul(x,y):return (x[0]*y[0]+3*x[1]*y[1],x[0]*y[1]+x[1]*y[0])
def sc(x,q):return (x[0]*q,x[1]*q)
def inv(x):
    n=x[0]*x[0]-3*x[1]*x[1];assert n!=0
    return (x[0]/n,-x[1]/n)
def pos(x):
    a,b=x
    if a==0:return b>0
    if b==0:return a>0
    if a>0 and b>0:return True
    if a<0 and b<0:return False
    return (a*a>3*b*b) if a>0 else (3*b*b>a*a)
ZERO=(0,0); D=(96,48)
def mat(f):return [[f(i,j) for j in range(7)] for i in range(7)]
def mm(A,B):return mat(lambda i,j:sum(A[i][k]*B[k][j] for k in range(7)))
def projector(s,h):
    A=mat(lambda i,j:chi(s,h,i,j))
    assert all(A[i][j]==-A[j][i] for i in range(7) for j in range(7))
    S=mat(lambda i,j:sum(A[i][k]*A[j][k] for k in range(7)))
    J=mat(lambda i,j:int(i==j and i!=h))
    F=mat(lambda i,j:S[i][j]-J[i][j])
    S2=mm(S,S)
    test=mm(F,mat(lambda i,j:S2[i][j]-14*S[i][j]+J[i][j]))
    assert not any(x for r in test for x in r)
    assert sum(S[i][i] for i in range(7))==30
    X=mm(F,mat(lambda i,j:S[i][j]-7*J[i][j]))
    return mat(lambda i,j:(X[i][j],4*F[i][j]))
def compound_entry(M,R,C):
    # R=row wedge, C=column wedge; replace only one index.
    if R==C:return reduce(add,(M[i][i] for i in R),ZERO)
    x=set(R)-set(C);y=set(C)-set(R)
    if len(x)!=1:return ZERO
    a=x.pop();b=y.pop()
    return sc(M[a][b],(-1)**(R.index(a)+C.index(b)))

pivots=0;spectra=0
for h,s in enumerate(TYPES):
    E=[projector(s,i) for i in range(7)];spectra+=7
    w=[0,0,13,13,0,0,2] if h==4 else [1]*7
    d=[1,1,-3,-3,1,1,2] if h==4 else [0]*7
    W=sum(w);assert min(w)>=0 and W>0 and sum(d)==0
    M=mat(lambda i,j:reduce(add,(sc(E[r][i][j],w[r]) for r in range(7)),
                            sc(D,d[i]) if i==j else ZERO))
    H=[[tuple(map(Fraction,sub(sc(D,19535*W) if R==C else ZERO,
                              sc(compound_entry(M,R,C),10000))))
         for C in I] for R in I]
    assert all(H[i][j]==H[j][i] for i in range(35) for j in range(35))
    for k in range(35):
        pivot=H[k][k];assert pos(pivot),(h,k,pivot)
        pivots+=1
        ip=inv(pivot)
        for i in range(k+1,35):
            fac=mul(H[i][k],ip)
            if fac==ZERO:continue
            for j in range(i,35):
                H[i][j]=sub(H[i][j],mul(fac,H[k][j]));H[j][i]=H[i][j]
    print("type",h+1,"positive Schur pivots",35,"spectra checked",7,flush=True)
assert pivots==385 and spectra==77
print("PASS all independent exact checks",pivots,spectra,flush=True)
