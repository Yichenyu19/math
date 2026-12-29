#!/usr/bin/env python3
"""Exact certificate replay, independent physical-cell assembly.
No eigensolver or floating arithmetic is used for proof decisions.
Python 3, NumPy, SciPy sparse integer operations after exact overflow bounds.
Run: python verify.py [trial_coefficients.npz] [minors.json]
"""
import os
for k in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[k]="1"
from pathlib import Path
from fractions import Fraction
import numpy as np
import scipy
from scipy.sparse import coo_matrix
import sys, json, hashlib, time

def demand(b,msg):
    if not b:
        raise ValueError(msg)
t0=time.monotonic()
N=240; x=81; y=153; den=185; bound=1596; d=44; q=2048
nodes=[(i,s-i) for s in range(2,N) for i in range(1,s)]
idx={p:k for k,p in enumerate(nodes)}
n=len(nodes)
demand(n==(N-1)*(N-2)//2==28441,"node count")
p=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name("trial_coefficients.npz")
with np.load(p,allow_pickle=False) as pack:
    raw=pack["Z"]
    demand(raw.shape==(n,d) and raw.dtype.kind in "iu","unexpected array")
    demand(raw.dtype.itemsize<=8,"oversized integer type")
    demand(int(raw.min())>=-q and int(raw.max())<=q,"entry bound")
    Z=raw.astype(np.int64)
# Physical metric numerator from A inverse, cell gradients in prescribed order.
metric=((x*x+y*y,-x*den),(-x*den,den*den))
g=((-1,-1),(1,0),(0,1))
Kloc=[[sum(g[i][u]*metric[u][v]*g[j][v] for u in range(2) for v in range(2)) for j in range(3)]for i in range(3)]
Mloc=[[1+int(i==j) for j in range(3)]for i in range(3)]
demand(Kloc==[[34225,-14985,-19240],[-14985,29970,-14985],[-19240,-14985,34225]],"local metric")
# Actual triangulation, rather than assuming a six-neighbor stencil.
rows=[]; cols=[]; kd=[];md=[]; cells=0
for i in range(N):
    for j in range(N-i):
        tri=[((i,j),(i+1,j),(i,j+1))]
        if i+j+1<N:
            tri.append(((i+1,j+1),(i,j+1),(i+1,j)))
        for T in tri:
            cells+=1
            for l,P in enumerate(T):
                if P not in idx: continue
                for m,Q in enumerate(T):
                    if Q not in idx: continue
                    rows.append(idx[P]); cols.append(idx[Q]); kd.append(Kloc[l][m]); md.append(Mloc[l][m])
demand(cells==N*N,"cell count")
K=coo_matrix((np.array(kd,dtype=np.int64),(rows,cols)),shape=(n,n)).tocsr()
M=coo_matrix((np.array(md,dtype=np.int64),(rows,cols)),shape=(n,n)).tocsr()
demand(K.nnz==M.nnz==197659,"sparse count")
demand((K-K.T).nnz==0 and (M-M.T).nnz==0,"symmetry")
# Independent stencil consistency on every row; local assembly sum safely <= 6*34225.
for k,(i,j) in enumerate(nodes):
    expK={k:196840}; expM={k:12}
    for di,dj,v in ((1,0,-29970),(-1,0,-29970),(0,1,-38480),(0,-1,-38480),(1,-1,-29970),(-1,1,-29970)):
        t=idx.get((i+di,j+dj))
        if t is not None: expK[t]=v; expM[t]=2
    obsK={int(t):int(v) for t,v in zip(K.indices[K.indptr[k]:K.indptr[k+1]],K.data[K.indptr[k]:K.indptr[k+1]])}
    obsM={int(t):int(v) for t,v in zip(M.indices[M.indptr[k]:M.indptr[k+1]],M.data[M.indptr[k]:M.indptr[k+1]])}
    demand(obsK==expK and obsM==expM,"stencil mismatch")
bounds=[]
for H in (K,M):
    # Each product entry and any signed partial sum bounded by l1 row norm times q;
    # each Gram entry and partial sum then bounded by n*q^2*b.
    b=max(sum(abs(int(v)) for v in H.data[H.indptr[k]:H.indptr[k+1]]) for k in range(n))
    bnd=n*q*q*b
    demand(bnd<2**63,"signed-int64 overflow risk")
    bounds.append(bnd)
S=Z.T@(K@Z); G=Z.T@(M@Z)
demand(np.array_equal(S,S.T) and np.array_equal(G,G.T),"Gram symmetry")
D=[[bound*y*y*int(G[i,j])-12*N*N*int(S[i,j]) for j in range(d)]for i in range(d)]
A=[r[:] for r in D]
prev=1; minors=[]
for k in range(d):
    pivot=A[k][k]
    demand(pivot>0,"nonpositive leading minor at "+str(k+1))
    minors.append(pivot)
    for i in range(k+1,d):
        for j in range(k+1,d):
            num=A[i][j]*pivot-A[i][k]*A[k][j]
            A[i][j],rem=divmod(num,prev)
            demand(rem==0,"non-exact Bareiss division")
    prev=pivot
# Orthogonal exact check: rational symmetric Gaussian/Schur complements.
C=[[Fraction(v) for v in row] for row in D]; cumulative=Fraction(1)
for k in range(d):
    pivot=C[k][k]
    demand(pivot>0,"nonpositive rational Schur pivot")
    cumulative*=pivot
    demand(cumulative==minors[k],"Schur-Bareiss mismatch")
    for i in range(k+1,d):
        for j in range(i,d):
            C[i][j]-=C[i][k]*C[k][j]/pivot
            C[j][i]=C[i][j]
# Exact diameter and equilateral multiplicities and rational Machin bound.
demand((den-x)**2+y*y==den**2 and x*x+y*y<den**2,"wrong diameter")
orders=[i*i+i*j+j*j for i in range(1,10) for j in range(1,10)]
demand(sum(v<91 for v in orders)==43 and sum(v==91 for v in orders)==4,"wrong indexing")
demand(10*10+10+1>91,"truncation")
pi_lb=16*sum(((-1)**k)*Fraction(1,(2*k+1)*5**(2*k+1)) for k in range(4))-Fraction(4,239)
demand(pi_lb>Fraction(3141,1000),"Machin lower bound")
margin=16*91*3141**2-9*bound*1000**2
demand(margin>0,"equilateral strict comparison")
receipt={
 "N":N,"dimension":d,"interior_nodes":n,"cells":cells,"sparse_nnz":K.nnz,
 "shape":[[0,0],[1,0],["81/185","153/185"]],"target":bound,
 "coefficient_max":int(np.abs(Z).max()),"gram_int64_bounds":bounds,
 "trial_file_sha256":hashlib.sha256(p.read_bytes()).hexdigest(),
 "determinants":[str(v) for v in minors],"determinant_bit_lengths":[v.bit_length() for v in minors],
 "matrix_D":D,"minor_signs":[1]*d,
 "equilateral_pairs_below_91":43,"equilateral_pairs_at_91":4,
 "pi_lower_minus_3_141":str(pi_lb-Fraction(3141,1000)),"strict_integer_margin":margin,
 "versions":{"python":sys.version.split()[0],"numpy":np.__version__,"scipy":scipy.__version__},
 "status":"PASS exact integer Gram, Bareiss 44 positive leading minors, independent exact rational Schur checks, diameter and Lamé count"
}
dest=Path(sys.argv[2]) if len(sys.argv)>2 else Path(__file__).with_name("minors.json")
dest.write_text(json.dumps(receipt,indent=2)+"\n",encoding="utf-8")
print(receipt["status"])
print("interior nodes / cells / nnz:",n,cells,K.nnz)
print("exact safe partial sums for K,M:",bounds)
print("positive minor bit lengths:",receipt["determinant_bit_lengths"])
print("trial SHA256:",receipt["trial_file_sha256"])
print("Machin difference:",receipt["pi_lower_minus_3_141"],"strict margin:",margin)
print("Software:",receipt["versions"])
print("Wall seconds:",time.monotonic()-t0)
