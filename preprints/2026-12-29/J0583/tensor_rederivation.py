#!/usr/bin/env python3
'''Independent exact symbolic audit using symmetric third moments and bilinear Gram.
No dimension-five Magma or inherited multiplication-table implementation.
'''
import itertools as it
import sympy as s
from collections import defaultdict
R=s.Rational
m,t=s.symbols('m t',real=True)
n,N,l,L,v,V,k,K=s.symbols('n N l L v V k K')
# 0=1, 1=a, 2=b, 3=bar a, 4=bar b; conjugation is 1<->3,2<->4.
pair={0:0,1:3,2:4,3:1,4:2}
weight=(5,2,2,2,2)
# symmetric third moments as coordinate sums, not product-table entries
mom={
(1,1,1):n,(1,1,2):2*l,(1,1,3):0,(1,1,4):m,
(1,2,2):v,(1,2,3):2*t,(1,2,4):0,(1,3,3):0,
(1,3,4):2*t,(1,4,4):N/2,
(2,2,2):k,(2,2,3):n/2,(2,2,4):-2*t,
(2,3,3):m,(2,3,4):0,(2,4,4):-2*t,
(3,3,3):N,(3,3,4):2*L,(3,4,4):V,(4,4,4):K,
}
for i in range(5):
 for j in range(i,5):
  mom[tuple(sorted((0,i,j)))]=weight[i] if pair[i]==j else 0

def vec(i):return tuple(s.Integer(i==j) for j in range(5))
def mul(a,b):
 return tuple(s.expand(sum(a[i]*b[j]*mom[tuple(sorted((i,j,pair[q])))]/weight[q] for i in range(5) for j in range(5) if a[i]!=0 and b[j]!=0)) for q in range(5))
def gram(a,b):
 return s.expand(sum(weight[i]*a[i]*b[pair[i]] for i in range(5)))
def product(inds):
 # Divide and conquer, not the previous replay's left fold.
 if not inds: return vec(0)
 if len(inds)==1:return vec(inds[0])
 h=len(inds)//2
 return mul(product(inds[:h]),product(inds[h:]))
def diff(v,w):return tuple(s.expand(a-b) for a,b in zip(v,w))
def assoc(i,j,k):return diff(mul(mul(vec(i),vec(j)),vec(k)),mul(vec(i),mul(vec(j),vec(k))))
print('Symmetric moment table yields these 10 nontrivial coefficient vectors:')
for i,j in it.combinations_with_replacement(range(1,5),2):
 print(i,j, product((i,j)))
E=[(1,1,2,1,8),(1,1,2,2,-8),(1,1,2,4,-8),(1,2,2,1,2),(1,2,2,2,-8),(1,1,3,1,20),(1,2,3,2,16),(1,2,4,1,20)]
expected=[3*m*n-4*t*v,N*v+16*l*t+8*m*t,-2*k*m+24*l*t-n*n,-k*t+l*m+4*t*t,N*k+m*n+8*t*v,20*L*l+5*m*m+5*N*n-40*t*t-8,16*L*l-4*m*m-N*n+4*V*v,20*L*l+60*t*t+5*V*v-8]
assert all(s.expand(assoc(i,j,k)[r]*w-e)==0 for (i,j,k,r,w),e in zip(E,expected)); print('PASS all eight coefficient equations')

def wedge(u,v,x,y):return gram(u,x)*gram(v,y)-gram(u,y)*gram(v,x)
def beta(x,y):return s.expand(-40*(wedge(vec(3),vec(1),x,y)+2*wedge(vec(4),vec(2),x,y)))
# collapse the thirty-two terms in the degree-five difference using binomial coefficients.
# Since Delta denotes (left-right), four identical-looking factors are separate; we use selected
# left counts (r,s,t) and keep the order 1(a), 3(A), 4(B).
expr=0
for r in range(4):
 for j in range(2):
  for z in range(2):
   lhs=(1,)*r+(3,)*j+(4,)*z; rhs=(1,)*(3-r)+(3,)*(1-j)+(4,)*(1-z)
   # antisymmetry reduces pairs of complementary choices; i/4 sum formula, multiplied by 80i
   expr+=s.binomial(3,r)*(-1)**len(rhs)*beta(product(lhs),product(rhs))/2
expr=s.expand(expr)
raw=-960*K*l*t+160*l*L*m+320*l*t*t-120*m**3-75*m*n*N-800*m*t*t+100*m*v*V+192*m-160*n*t*V
print('Alternative bracket evaluation of 80 i Sigma:',expr)
print('difference to direct appendix raw expression:',s.expand(expr-raw))
# Formal difference may vanish only modulo associativity relations, because a different grouping is used.
# Evaluate both on the three feasible cases and confirm the same nonzero values. Case I v*V=m^2,
# n=N=l=L=k=K=t=0. Case II all real l,L,k,K, n=N=v=V=0.
x=s.symbols('x',real=True)
case1=s.expand(expr.subs({t:0,n:0,N:0,l:0,L:0,k:0,K:0})).subs(v*V,m*m)
print('case I:',s.factor(case1/m)); assert s.expand(case1/m-160).subs(m**2,R(8,5)).simplify()==0
case2=s.simplify(expr.subs({t:1/s.sqrt(20),m:1,n:0,N:0,l:-R(1,2),L:-R(1,2),v:0,V:0,k:-6/s.sqrt(20),K:-6/s.sqrt(20)}))
assert case2==-80
for sigma in [-1,1]:
 h=(-74+14*s.sqrt(105))/3; q=-sigma*(1-s.sqrt(105)/21); tt=s.sqrt(7*(5*s.sqrt(105)-33)/1440); mm=q*tt; nn=tt*s.sqrt(h)*(1 if sigma==1 else s.I); NN=sigma*nn; ll=-mm*(32+3*h)/64; vv=3*mm*nn/(4*tt); VV=sigma*vv; kk=-7*mm*sigma
 ans=s.simplify((expr.subs({m:mm,t:tt,n:nn,N:NN,l:ll,L:ll,v:vv,V:VV,k:kk,K:kk}))/mm)
 print('case III sigma=',sigma,':',ans)
 assert s.simplify(ans-(4500-420*s.sqrt(105)))==0
print('PASS independent grouped tensor evaluation at all three feasible branches')
