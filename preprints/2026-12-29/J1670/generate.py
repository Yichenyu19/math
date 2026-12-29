#!/usr/bin/env python3
"""Optional floating-point proposal only. Run verify.py on the resulting frozen Z.
The actual proof consumes only integer nodal coefficients and exact arithmetic."""
import os
for k in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[k] = "1"
import numpy as np
import scipy
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import eigsh
from pathlib import Path
import sys, time
N=240
Q=2048
D=44
# Independent order by increasing total coordinate; then increasing first coordinate.
nodes=[(i,s-i) for s in range(2,N) for i in range(1,s)]
lookup={u:k for k,u in enumerate(nodes)}
n=len(nodes)
assert n==28441
# Direct six-neighbor stencil instead of cell-by-cell assembly.
stencil=[(0,0,196840,12),(1,0,-29970,2),(-1,0,-29970,2),
         (0,1,-38480,2),(0,-1,-38480,2),(1,-1,-29970,2),(-1,1,-29970,2)]
rows=[]; cols=[]; kdata=[]; mdata=[]
for k,(i,j) in enumerate(nodes):
    for di,dj,sk,sm in stencil:
        other=lookup.get((i+di,j+dj))
        if other is not None:
            rows.append(k); cols.append(other); kdata.append(sk); mdata.append(sm)
K=coo_matrix((np.array(kdata,dtype=np.int64),(rows,cols)),shape=(n,n)).tocsr()
M=coo_matrix((np.array(mdata,dtype=np.int64),(rows,cols)),shape=(n,n)).tocsr()
assert K.nnz==M.nnz==197659
rng=np.random.default_rng(20261229)
start=rng.standard_normal(n)
t=time.monotonic()
vals,vecs=eigsh(K.astype(np.float64)*(12*N*N/(153.0**2)),k=D,M=M.astype(np.float64),sigma=0,which="LM",tol=1e-11,v0=start)
order=np.argsort(vals); vals=vals[order]; vecs=vecs[:,order]
Z=np.rint(vecs*Q/np.max(np.abs(vecs),axis=0)).astype('<i2')
assert Z.shape==(n,D) and int(np.abs(Z.astype(np.int64)).max())<=Q
path=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name("trial_coefficients.npz")
np.savez_compressed(path,Z=Z)
print("SCOUT ONLY: largest proposed Ritz value",float(vals[-1]))
print("N, rows, cols, nnz, seed:",N,n,D,K.nnz,20261229)
print("Software:",sys.version.split()[0],"numpy",np.__version__,"scipy",scipy.__version__)
print("Wall seconds:",time.monotonic()-t)
print("Frozen integer proposal:",path)
