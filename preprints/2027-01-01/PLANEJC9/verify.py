#!/usr/bin/env python3
"""Independent finite verification of pole-shape congruences and inverse-tree states."""
from itertools import combinations_with_replacement
from math import gcd
from fractions import Fraction as F
from pathlib import Path
import json

def div_up(a,b): return (a+b-1)//b

def pole_shapes(d):
    out=set()
    for beta in range(3,d+1):
        for alpha in range(2,beta):
            if gcd(alpha,beta)!=1: continue
            vertices=[]
            for t in range(1,d+1):
                for s in range(1,d+1):
                    for nu in range(1,beta+1):
                        if nu>1:
                            if gcd(nu,s)!=1 or (alpha%nu!=0 and beta%nu!=0): continue
                            if not ((s*alpha%nu==0 and s*beta%nu==1) or
                                    (s*beta%nu==0 and s*alpha%nu==1)): continue
                        m=F(t*s*alpha*beta,nu)
                        if m.denominator==1 and beta<=m<=d:
                            vertices.append(((alpha,beta,t,s,nu),int(m)))
            for count in range(1,d//beta+1):
                for shape in combinations_with_replacement(vertices,count):
                    if sum(m for _,m in shape)!=d: continue
                    if count==1 and shape[0][0][3]<2: continue
                    out.add(tuple(sorted(v for v,_ in shape)))
    return out

def enumerate_states(root,alpha,cap):
    todo=[root]; seen={root}; term=set(); edges=set()
    while todo:
        j,M,z,D=todo.pop(); A,B=z.numerator,z.denominator; C=cap-D
        for q in range(2,M+1):
            if M%q or j%q: continue
            i=j//q
            if i%alpha: continue
            # Independently bound K, nu globally; reconstruct a,b from integer Delta.
            Kmax=int(max(F(C,i),z+F(2*C,i*q),z*(1+cap//D),z*(2*A-1)))
            numax=max(cap//D,A-1,int(F(Kmax*(q-1),1)/(z*q)),Kmax*(2*q-1),1)
            for K in range(1,Kmax+1):
                for nu in range(1,numax+1):
                    if gcd(K,nu)!=1: continue
                    for eps in set((1,nu)):
                        gamma=K*q-eps*z*q
                        if gamma.denominator!=1 or gamma<=0: continue
                        gamma=int(gamma)
                        for DD in range(D+1,cap+1):
                            a=F(nu*DD,i*K)+F(gamma,K)
                            if a.denominator!=1: continue
                            a=int(a)
                            b=F(K*a,gamma)
                            if b.denominator!=1 or b<2: continue
                            b=int(b); MM=gcd(a,b)
                            if MM<2 or (nu>1 and b%nu!=1): continue
                            tau=a-(nu//eps)*q
                            if tau<0: continue
                            if tau==0:
                                if not(nu>=2 and eps==1 and a==q*nu and b>=nu+1): continue
                            else:
                                if not(gamma>K and K>F(eps,1)*z*q/(q-1)): continue
                                rmax=(gamma-1)//K
                                if eps==nu:
                                    if tau%nu: continue
                                    n=tau//nu
                                    if b<1+nu*div_up(n,rmax): continue
                                else:
                                    # The zero-side multiplicity need not be less than nu.
                                    valid=False
                                    for h in range(0,q):
                                        if h>rmax or tau<h or (tau-h)%nu: continue
                                        n=(tau-h)//nu
                                        nr=nu+bool(h)+nu*div_up(n,rmax)+int(h==0)
                                        if b>=nr: valid=True
                                    if not valid: continue
                            if DD-D!=F(i,nu)*(K*tau+gamma*(nu//eps-1)): continue
                            J=i*a; parent=J,MM,F(DD,J),DD
                            edges.add((parent,(j,M,z,D)))
                            if DD<J and K<=nu and (J-DD)%alpha==0:
                                term.add((J,J-DD))
                            if parent not in seen:
                                todo.append(parent); seen.add(parent)
    return seen,edges,term

if __name__=='__main__':
    A=(2,3,1,1,2); C=(2,3,1,1,1); D=(2,3,2,1,2)
    U=(2,3,1,3,2); V=(3,4,1,3,4); W=(3,8,1,3,8)
    expected={tuple(sorted(sh)) for sh in [(A,C),(A,D),(A,A,A),(U,),(V,),(W,)]}
    shapes=pole_shapes(9)
    assert shapes==expected
    print("Six pole shapes:", sorted(shapes))
    original=json.loads((Path(__file__).parent/'archived-output.json').read_text())
    for label,root,alpha,cap in [('U',(6,3,F(7,3),14),2,48),
                                 ('V',(9,3,F(5,3),15),3,36),
                                 ('W',(9,3,F(4,3),12),3,18)]:
        ss,ee,tt=enumerate_states(root,alpha,cap)
        old=original[label]
        old_s={(int(j),int(M),F(z),int(delta)) for j,M,z,delta in old['allStates']}
        old_t={(int(r[0]),int(r[1])) for r in old['terminals']}
        assert ss==old_s and len(ee)==old['edgeCount'] and tt==old_t
        print(label,len(ss),'states',len(ee),'edges; terminals',sorted(tt))
        print(sorted(ss,key=lambda t:(t[3],t[0],t[1])))
    print('Independent rational calculation matches every archived state and terminal.')
