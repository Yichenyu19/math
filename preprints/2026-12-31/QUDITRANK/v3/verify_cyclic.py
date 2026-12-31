"""Exact finite checks for the cyclic-Weyl extension (no floating point).
The mathematical proofs are general; these checks are supplementary.
"""
from itertools import product
from fractions import Fraction
from math import prod

def pair(a,b,D):
    d=len(a)//2
    return sum(a[d+i]*b[i]-a[i]*b[d+i] for i in range(d))%D

def add(a,b,D):
    return tuple((x+y)%D for x,y in zip(a,b))

def scale(a,t,D):
    return tuple(t*x%D for x in a)

def space(D,d):
    return tuple(product(range(D),repeat=2*d))

def extend(L,w,D):
    return frozenset(add(v,scale(w,t,D),D) for v in L for t in range(D))

def span(gens,D,d):
    L=frozenset([(0,)*(2*d)])
    for g in gens:
        L=extend(L,g,D)
    return L

def perp(L,V,D):
    return frozenset(v for v in V if all(pair(v,w,D)==0 for w in L))

def all_isotropic(D,d):
    V=space(D,d)
    zero=frozenset([(0,)*(2*d)])
    seen={zero}
    todo=[zero]
    while todo:
        L=todo.pop()
        for w in perp(L,V,D)-L:
            M=extend(L,w,D)
            if M not in seen:
                assert len(M)<=D**d
                todo.append(M); seen.add(M)
    return seen

def check_case(p,s,d,maximal,subgroups):
    D=p**s; V=space(D,d); F=space(p,d)
    E=frozenset(scale(v,D//p,D) for v in F)
    assert all(pair(u,v,D)==0 for u in E for v in E)
    count=0
    for L in maximal:
        assert L==perp(L,V,D)
        Lp=frozenset(tuple(t%p for t in v) for v in L)
        assert all(pair(a,b,p)==0 for a in Lp for b in Lp)
        top_intersection=frozenset(w for w in F if scale(w,D//p,D) in L)
        assert top_intersection==perp(Lp,F,p)
        assert len(Lp)*len(top_intersection)==p**(2*d)
        for K in subgroups:
            assert all(pair(a,b,D)==0 for a in K for b in K)
            L0=L & perp(K,V,D)
            Lnew=frozenset(add(a,b,D) for a in K for b in L0)
            assert len(Lnew)==D**d
            assert Lnew==perp(Lnew,V,D)
            assert len(L0)*len(K)==len(L)*len(K & L)
            count+=1
    print('cyclic top annihilator and measurement cardinalities',
          D,d,'Lagrangians',len(maximal),'K tests',count)

for p,s in ((2,2),(2,3),(3,2),(5,2)):
    D=p**s
    Is=all_isotropic(D,1)
    Max=sorted((L for L in Is if len(L)==D),key=lambda L:sorted(L))
    check_case(p,s,1,Max,Is)

# Include nonfree and entangled maximal isotropic examples on two ququarts;
# use every subgroup of the order-two Pauli layer as measurement subgroup.
D,p,d=4,2,2
F=space(p,d)
all_F=all_isotropic(p,d)
# Add ALL additive field subspaces (not only isotropic) before scaling into E,
# since E is totally commuting; dimension is at most four here.
zero=frozenset([(0,)*4]); fields={zero}; todo=[zero]
while todo:
    L=todo.pop()
    for w in set(F)-L:
        M=extend(L,w,p)
        if M not in fields: fields.add(M); todo.append(M)
Ks={frozenset(scale(w,2,D) for w in W) for W in fields}
Ls={
    span([(1,0,0,0),(0,1,0,0)],D,d),
    span([(0,0,1,0),(0,0,0,1)],D,d),
    span([(2,0,0,0),(0,2,0,0),(0,0,2,0),(0,0,0,2)],D,d),
    span([(1,1,0,0),(0,0,1,3)],D,d), # entangled EPR-like
    span([(1,0,0,0),(0,2,0,0),(0,0,0,2)],D,d), # mixed free/nonfree
    span([(1,1,1,0),(0,0,1,3)],D,d), # entangled, chirped
}
check_case(2,2,2,Ls,Ks)

# Check every divisor embedding: exact cyclic shift and clock on code support,
# and the exact centralizer restriction kernel (not merely cardinality).
for D in (4,8,9,12,16,18,20,25,27,30):
    V=space(D,1)
    for b in (b for b in range(1,D+1) if D%b==0):
        K=span([(0,b%D)],D,1)
        C=perp(K,V,D)
        assert C==frozenset((x,z) for x,z in V if x%(D//b)==0)
        kernel=frozenset((x,z) for x,z in C if x==0 and z%b==0)
        assert kernel==K
        for t in range(b):
            raw=D//b*t
            assert (raw+D//b)%D==D//b*((t+1)%b)
            # Z_D clock phase is exactly t/b modulo one.
            assert Fraction(raw,D)==Fraction(t,b)
        assert len(C)//len(K)==b*b
print('all divisor code embeddings and kernels: exact')

# Double-constraint cyclic p^(s-2) isometry.
for p,s in ((2,2),(2,3),(2,4),(3,2),(3,3),(5,2)):
    D=p**s; b=p**(s-2); V=space(D,1)
    K=span([(D//p,0),(0,D//p)],D,1)
    C=perp(K,V,D)
    assert C==frozenset((x,z) for x,z in V if x%p==z%p==0)
    assert len(C)//len(K)==b*b
    supp=lambda t:{(p*t+j*(D//p))%D for j in range(p)}
    for t in range(b):
        S=supp(t)
        assert len(S)==p
        assert {(a+p)%D for a in S}==supp((t+1)%b)
        assert all(Fraction(p*a,D)%1==Fraction(t,b) for a in S)
        assert {(a+D//p)%D for a in S}==S
        assert all(Fraction((D//p)*a,D)%1==0 for a in S)
    kernel=frozenset((x,z) for x,z in C if x%(D//p)==z%(D//p)==0)
    assert kernel==K
print('double-constraint cyclic reductions: exact')

# CRT character rescaling and primary splitting for composite D.
for D,moduli in ((12,(4,3)),(18,(2,9)),(20,(4,5)),(36,(4,9)),(60,(4,3,5))):
    e=[(D//q)*pow(D//q,-1,q) for q in moduli]
    assert len({tuple(x%q for q in moduli) for x in range(D)})==D
    for x,z in product(range(D),repeat=2):
        assert sum(ei*(x%q) for ei,q in zip(e,moduli))%D==x
        # Standard clock character factors across primary species.
        assert (Fraction(x*z,D)-sum((Fraction((x%q)*(z%q)*ei,D) for ei,q in zip(e,moduli)),Fraction(0)))%1==0
print('CRT Weyl clock factorization: exact')

# Verify the success-record generating function and residual Bernoulli law.
qs=(Fraction(1,3),Fraction(1,2),Fraction(3,4),Fraction(1))
rho=Fraction(4,5)
lhs=sum(prod(t if bit else 1-t for bit,t in zip(bs,qs))*rho**sum(bs)
        for bs in product((0,1),repeat=len(qs)))
assert lhs==prod(1-t+t*rho for t in qs)
law=[sum(prod(t if bit else 1-t for bit,t in zip(bs,qs))
         for bs in product((0,1),repeat=len(qs)) if sum(bs)==k)
     for k in range(len(qs)+1)]
assert sum(law)==1 and sum(k*x for k,x in enumerate(law))==sum(qs)
print('heterogeneous success generating function and orthogonal residual mass: exact')
