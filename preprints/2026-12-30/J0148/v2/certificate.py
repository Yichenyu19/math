from fractions import Fraction as F
from math import factorial as fac, comb
# Explicit exact coefficients, no numerical generation.
ci=[[(-7009724785731397873065029605,0),
(350074627172937611963355807,148641178474127129635892047),
(-317980628489707344181336886,-68865405509843812004221545),
(-75072676722840174838804927,-24727008935185879501401915),
(42425730642733323980290058,22590232418335446240771053)],
[(-65139081741560098712159004,0),
(21840623739991568985657792,-478363692216345901633460),
(5182863716330896798549183,2662266193088989241391041),
(-190419793737296831550736,181788765230147439515783),
(28660149629320195889473,-48013701510499361431),
(-5175731049155419571621,-3906782223380014432547),
(971961932060155769840,1446274492085574925538),
(-44232518529004613611,90647500901358690765),
(8042520919435460010,49283117062790152142)],
[(375043995154270796585191,0),
(-107138793444234032483863,209900159180704841274957),
(37413890551188958776248,6551371842488793007468),
(2507084409292503838167,-328150082998999301751),
(-217312733333937372942,-356367528339174917851),
(-51183859603976055336,-24627073771660886839),
(1828218912622408388,509777705496097985),
(160679164230575487,155479667480270660),
(-4376519788887877,14633611691262997),
(-1719731954894804,925046657011003),
(-129930644945127,433654444046198),
(-41159509116227,48722828059006),
(-2857740424120,3216516071908)]]
pm=[{} for _ in range(13)]
for l,row in zip((4,8,12),ci):
 for m,(r,i) in enumerate(row):
  # 2^l P_l(z), m-th derivative
  for j in range((l-m)//2+1):
   e=l-2*j;k=e-m
   v=(-1)**j*comb(l,j)*comb(2*l-2*j,l)*(fac(e)//fac(k))
   a,b=pm[m].get(k,(0,0));pm[m][k]=a+r*v,b-i*v
# Exact Laurent operations, exponent shifts stored in array positions.
def mul(A,B):
 C=[(0,0)]*(len(A)+len(B)-1)
 for i,(a,b) in enumerate(A):
  if not(a or b):continue
  for j,(c,d) in enumerate(B):
   if not(c or d):continue
   e,f=C[i+j]; C[i+j]=(e+a*c-b*d,f+a*d+b*c)
 return C
def powlist(A):
 P=[[(1,0)]]
 for k in range(12):P.append(mul(P[-1],A))
 return P
def add(C,A,off=0,cr=1,ci=0):
 for j,(a,b) in enumerate(A):
  u,v=C[off+j];C[off+j]=(u+cr*a-ci*b,v+cr*b+ci*a)
def times(A,r,i):
 return [(r*a-i*b,r*b+i*a) for a,b in A]
# coefficients for Q: multiply by 120 (all denominators divide120)
W=[]
for m in range(-12,13):
 if m%2==0:
  c=F(3*m*m,2) if m%4==0 else F(2)-F(m*m,2)
  W.append((int(120*c),0))
 elif abs(m)>1:
  s=(-1)**((abs(m)-1)//2)
  c=F(abs(m)-s,2*(abs(m)+s))
  assert (120*c).denominator==1
  W.append((0,int(120*c)))
 else: W.append((0,0))
def evalq(s,t):
 # normal n=(2a,2b,1-a²-b²)/d; real chart a=2s-1,b=2t-1
 a=2*s-1;b=2*t-1;d=1+a*a+b*b
 e=(1-a*a+b*b,-2*a*b,-2*a);v=(-2*a*b,1+a*a-b*b,-2*b);n=(2*a,2*b,1-a*a-b*b)
 Z=[(e[2],v[2]),(0,0),(e[2],-v[2])]
 # x+iy from two coordinate Laurent polys
 C=[(e[0]-v[1],v[0]+e[1]),(0,0),(e[0]+v[1],-v[0]+e[1])]
 ZP=powlist(Z);CP=powlist(C)
 powers=[(2*d)**k for k in range(13)]
 H=[(0,0)]*25;G=[(0,0)]*25
 for m,pol in enumerate(pm):
  N=12-m;P=[(0,0)]*(2*N+1);DP=[(0,0)]*(2*N+1)
  for k,(r,i) in pol.items():
   s=powers[N-k]
   add(P,ZP[k],N-k,r*s,i*s)
   if k:add(DP,ZP[k-1],N-k+1,r*s*k*2*n[2],i*s*k*2*n[2])
  add(H,mul(P,CP[m]))
  add(G,mul(DP,CP[m]))
  if m:add(G,mul(P,times(CP[m-1],2*m*n[0],2*m*n[1])),1)
 # H+conj(H reverse), G likewise => twice physical f.
 Q=0
 for j,(wa,wb) in enumerate(W):
  r,i=H[j];rr,ii=H[24-j];u,v=G[j];uu,vv=G[24-j]
  Q+=wa*((r+rr)**2+(i-ii)**2)-wb*((u+uu)**2+(v-vv)**2)
 return Q
assert evalq(F(1,2),F(1,2))==700453143885238474078598137982519330635073746848103203854610333696000
N=48
A=[]
for i in range(N+1):
 A.append([evalq(i,j) for j in range(N+1)])
 if i%8==0:print("eval row",i,flush=True)
# convert integer grid values to integer-scaled Bernstein coeffs degree48.
# falling polynomials and power-to-Bernstein map; D=(48!)²
FF=fac(N);P=[1];T=[]
for j in range(N+1):
 f=[x*(FF//fac(j)) for x in P]
 T.append([sum(f[k]*comb(i,k)*(FF//comb(N,k)) for k in range(min(i,j)+1)) for i in range(N+1)])
 if j<N:
  R=[0]*(len(P)+1)
  for k,c in enumerate(P):R[k]-=j*c;R[k+1]+=c
  P=R
def trans(vals):
 # exact forward differences at0
 dif=[];v=list(vals)
 while v:
  dif.append(v[0]);v=[v[i+1]-v[i] for i in range(len(v)-1)]
 return [sum(dif[j]*T[j][i] for j in range(N+1)) for i in range(N+1)]
B=[trans(row) for row in A];B=list(zip(*[trans(col) for col in zip(*B)]))
# B transpose orientation irrelevant. Check independent grid points via direct exact values/analytic degree; optional evaluation at zero corner.
assert B[0][0]==A[0][0]*FF**4
print("Bernstein ready",flush=True)
def split(P,axis):
 if axis:P=list(zip(*P))
 Q=[list(x) for x in P];left=[None]*(N+1);right=[None]*(N+1)
 for j in range(N+1):
  left[j]=tuple(x<<(N-j) for x in Q[0]);right[N-j]=tuple(x<<(N-j) for x in Q[-1])
  Q=[[a+b for a,b in zip(Q[k],Q[k+1])] for k in range(len(Q)-1)]
 if axis:return list(zip(*left)),list(zip(*right))
 return left,right
stack=[(B,0)];nodes=leaves=depthmax=0
while stack:
 P,k=stack.pop();nodes+=1;lo=min(map(min,P));hi=max(map(max,P))
 if lo>0:
  leaves+=1;depthmax=max(depthmax,k);continue
 if hi<=0:
  print("FAIL nonpositive entire cell",nodes,k,flush=True);break
 if k>=28:
  print("UNRESOLVED depth limit",nodes,k,flush=True);break
 P1,P2=split(P,k%2);stack.append((P1,k+1));stack.append((P2,k+1))
 if nodes%100==0:print("subdivide",nodes,leaves,k,flush=True)
else:print("ALL EXACT GIRTH BERNSTEIN PASS",nodes,leaves,depthmax,flush=True)
