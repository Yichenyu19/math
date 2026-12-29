COEFF = [-31174,-65818,241081,517884,-506314,-1015558,-257128,763594,423948,52624,-63679,-68187,-193886,-898230,-1997847,-1460032,-499890,3062690,-467180,47765,9042,284323,-703342,-95790,-2417006,3272250,-587665,-1984848,483168,444984,362324,-549798,-395176,-4072140,2181764,2163075,-3013884,-433544,-453002,-165971,3982070,3311241,-3266240,-1084198,3241,-1797747,1171388,-64266,-1680665,908230,423326,-904880,1492866,1386204,-771665,90980,1304177,115989,1093025,756928,269619,-666359,155141,-102735,25651,-37699]
from math import comb,lcm
from collections import defaultdict
from fractions import Fraction

E=[(i,j,10-i-j) for i in range(11) for j in range(11-i)]
assert len(E)==len(COEFF)==66
A=({(0,0):1,(2,0):1,(0,2):-1},{(1,1):2},{(0,1):-2})
B=({(1,1):2},{(0,0):1,(2,0):-1,(0,2):1},{(1,0):2})
N=({(0,1):2},{(1,0):-2},{(0,0):1,(2,0):-1,(0,2):-1})
W=[]
for a,b in zip(A,B):
 w={}
 for i,j in a.keys()|b.keys():
  c,d=a.get((i,j),0),b.get((i,j),0)
  w[i,j,1]=(c,-d)
  w[i,j,-1]=(c,d)
 W.append(w)
def accum(p,key,a,b):
 c,d=p.get(key,(0,0))
 p[key]=(a+c,b+d)
def mult(p,q):
 ans={}
 for (i,j,k),(a,b) in p.items():
  for (s,t,u),(c,d) in q.items():
   accum(ans,(i+s,j+t,k+u),a*c-b*d,a*d+b*c)
 return {key:v for key,v in ans.items() if v!=(0,0)}
memo={(0,0,0):{(0,0,0):(1,0)}}
def mono(ex):
 if ex not in memo:
  r=next(i for i in range(3) if ex[i])
  prev=list(ex);prev[r]-=1
  memo[ex]=mult(mono(tuple(prev)),W[r])
 return memo[ex]
F={};G={}
for c,ex in zip(COEFF,E):
 for key,(a,b) in mono(ex).items(): accum(F,key,c*a,c*b)
 for r,k in enumerate(ex):
  if k:
   prev=list(ex); prev[r]-=1
   for (i,j,u),(a,b) in mono(tuple(prev)).items():
    for (s,t),d in N[r].items():
     accum(G,(i+s,j+t,u),2*c*k*d*a,2*c*k*d*b)
def part(M,freq,l):
 return {(i,j):v[l] for (i,j,t),v in M.items() if t==freq and v[l]}
Q=defaultdict(int)
def addsq(k,p):
 for (i,j),a in p.items():
  for (t,u),b in p.items():
   Q[i+t,j+u]+=k*a*b
for k in range(2,11,2):
 s=(-1)**(k//2); weight=15*(2*(1-s)+(1+2*s)*k*k)
 for l in (0,1): addsq(weight,part(F,k,l))
for k in range(3,10,2):
 z=Fraction(-15*(1+(-1)**((k+1)//2)*k)**2,k*k-1)
 assert z.denominator==1
 for l in (0,1): addsq(z.numerator,part(G,k,l))
Q={key:v for key,v in Q.items() if v}
print('numerator:',len(Q),'monomials',max(i+j for i,j in Q),'constant',Q[0,0],flush=True)
assert all(i+j<=40 for i,j in Q)
d=40
H=defaultdict(int)
for (i,j),v in Q.items():
 for k in range(i+1): H[k,j]+=v*comb(i,k)*2**k*(-1)**(i-k)
J=defaultdict(int)
for (i,j),v in H.items():
 for k in range(j+1): J[i,k]+=v*comb(j,k)*2**k*(-1)**(j-k)
D=lcm(*(comb(d,i) for i in range(d+1)))
T=[[sum(J.get((i,j),0)*comb(k,i)*(D//comb(d,i)) for i in range(k+1)) for j in range(d+1)] for k in range(d+1)]
M=[[sum(T[i][j]*comb(k,j)*(D//comb(d,j)) for j in range(k+1)) for k in range(d+1)] for i in range(d+1)]
def row_split(r):
 left,right=[],[]
 for k in range(d+1):
  left.append(r[0]<<(d-k));right.append(r[-1]<<(d-k))
  r=[a+b for a,b in zip(r,r[1:])]
 return left,right[::-1]
def trans(M):return [list(r) for r in zip(*M)]
def split(M,direction):
 if direction==0: M=trans(M)
 L,R=zip(*[row_split(r) for r in M])
 return (trans(L),trans(R)) if direction==0 else (list(L),list(R))
stack=[(M,0)]
nodes=leaves=depth=0
while stack:
 M,dep=stack.pop()
 nodes+=1
 depth=max(depth,dep)
 if all(min(r)>0 for r in M):
  leaves+=1
 else:
  assert dep<32, ('too deep',nodes,leaves,dep)
  for child in split(M,dep%2): stack.append((child,dep+1))
print('positive certificate:',nodes,'nodes',leaves,'leaves','depth',depth,flush=True)

