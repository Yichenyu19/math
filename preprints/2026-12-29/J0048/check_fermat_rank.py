#!/usr/bin/env python3
"""Recheck classical line-incidence certificate without external packages."""
from itertools import product
L = list(product(range(3), (1,3,5,7), (1,3,5,7)))
I = (0,1,2,3,4,5,6,8,9,10,16,17,18,20,21,22,32,33,34,36)
def inter(x,y):
    j,a,b=x; k,c,d=y
    if x==y: return -2
    if j==k: return int(a==c or b==d)
    if j>k: return inter(y,x)
    if (j,k)==(0,1): return int((a+d-c-b)%8==0)
    if (j,k)==(0,2): return int((a+b+d-c)%8==0)
    return int((a+b-c-d)%8==0)

def rank_mod(A,p):
    A=[list(map(lambda x:x%p,row)) for row in A]
    i=0
    for j in range(len(A[0])):
        k=next((k for k in range(i,len(A)) if A[k][j]),None)
        if k is None: continue
        A[i],A[k]=A[k],A[i]
        q=pow(A[i][j],-1,p)
        A[i]=[(q*x)%p for x in A[i]]
        for k in range(i+1,len(A)):
            f=A[k][j]
            A[k]=[(x-f*y)%p for x,y in zip(A[k],A[i])]
        i+=1
        if i==len(A): break
    return i

# Independent incidence test of the displayed defining equations
# over F_17. Primitive eighth roots have exactly the same
# exponents/orders, and the monomial consistency criteria are
# justified symbolically in the paper.
z=2
assert pow(z,8,17)==1 and pow(z,4,17)==16
def line_eq(x):
    j,a,b=x
    pairs=[((0,1),(2,3)),((0,2),(1,3)),((0,3),(1,2))][j]
    out=[]
    for (i,k),exp in zip(pairs,(a,b)):
        row=[0]*4; row[i]=1; row[k]=-pow(z,exp,17)
        out.append(row)
    return out

checks=0
for i in range(48):
    for j in range(i+1,48):
        r=rank_mod(line_eq(L[i])+line_eq(L[j]),17)
        assert r in (3,4)
        assert inter(L[i],L[j])==int(r==3), (L[i], L[j],r)
        checks+=1
print('distinct line pairs independently checked:', checks)

A=[[inter(L[i],L[j]) for j in I] for i in I]
for row in A: print(' '.join('%2d'%x for x in row))
B=[[x%3 for x in row] for row in A]
sign=1; pivots=[]; swapped=[]
for k in range(20):
    j=next(i for i in range(k,20) if B[i][k])
    if j!=k: B[k],B[j]=B[j],B[k]; sign=-sign; swapped.append((k,j))
    pivot=B[k][k]; pivots.append(pivot)
    inv=pow(pivot,-1,3)
    for j in range(k,20): B[k][j]=B[k][j]*inv%3
    for i in range(k+1,20):
        f=B[i][k]
        for j in range(k,20): B[i][j]=(B[i][j]-f*B[k][j])%3
det3=sign
for q in pivots: det3=det3*q%3
assert det3%3==2
print('mod 3 pivots:',pivots,'swaps:',swapped,'sign:',sign,'det:',det3%3)

# Bareiss fraction-free integer elimination independently computes the determinant.
B=[row[:] for row in A]; sign=1; d=1
for k in range(19):
    j=next(i for i in range(k,20) if B[i][k])
    if j!=k: B[k],B[j]=B[j],B[k]; sign=-sign
    p=B[k][k]
    for i in range(k+1,20):
        for j in range(k+1,20):
            v=B[i][j]*p-B[i][k]*B[k][j]
            assert v%d==0
            B[i][j]=v//d
        B[i][k]=0
    d=p
det=sign*B[19][19]
assert det==-64,det
print('integer determinant:',det)
print('PASS: 20 independent classes; geometric rank upper bound 20.')
