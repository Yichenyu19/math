"""Exact rational certificate for the mesh defined in the manuscript.
Run: python3 verify_mesh.py. No floats or packages other than stdlib.
"""
from fractions import Fraction as F
from math import isqrt

N, M, K = 48, 32, 10**9
B = 3*M*K
vertices = {}
for j in range(M+1):
    s = F(j,M)
    alpha = F(2372,10000)*K
    A2 = alpha**2 / (1+s*s/3)
    A = isqrt(A2.numerator//A2.denominator)
    assert A*A <= A2 < (A+1)**2 and 0 < A < K//2
    last = None
    for i in range(N+1):
        t = F(i,N)
        X = int((1-t*t)*A + t*t*(K//2))
        U = 2*t-1
        W = 2*U*U-1
        q = s*(F(11,10)-s*s/10)
        Y = 2*q*q-1
        pol = (F(22000) - 3830*U - 1100*W
               + (1350-880*U+60*W)*Y
               + (-64-10*U-56*W)*(2*Y*Y-1))/100000
        z = F(1226,1000)*K*t*pol
        Z = z.numerator//z.denominator
        assert 0 < X <= K//2
        assert (i == 0 and Z == 0) or (i > 0 and 0 < 4*Z < K)
        if last is not None:
            assert last < X
        if i == N:
            assert X == K//2
        last = X
        vertices[i,j] = (3*M*X,j*X,3*M*Z)

Alo = Ahi = V = ntri = 0
for j in range(M):
    for i in range(N):
        a,b,c,d = (vertices[i,j], vertices[i+1,j],
                   vertices[i+1,j+1], vertices[i,j+1])
        for a1,b1,c1 in ((a,b,c),(a,c,d)):
            e = [b1[k]-a1[k] for k in range(3)]
            f = [c1[k]-a1[k] for k in range(3)]
            L,T,H = [e[(k+1)%3]*f[(k+2)%3] -
                     e[(k+2)%3]*f[(k+1)%3] for k in range(3)]
            assert H>0
            D = 3*L*L+T*T+3*H*H
            r = isqrt(D)
            assert r*r <= D < (r+1)*(r+1)
            Alo += 12*r
            Ahi += 12*(r+1)
            V += 4*H*(a1[2]+b1[2]+c1[2])
            ntri += 1
assert ntri == 2*N*M == 3072
assert B == 96000000000
assert Ahi == 15961790011243918507932
assert V == 121971381041981081843648254255104
assert F(Ahi,B*B) < F(173200,100000)
# lower and upper rational enclosure of sqrt(3)
l, u = F(1732050,1000000), F(1732051,1000000)
assert l*l < 3 < u*u
assert F(23876,100000) < l*F(V,B**3)
assert u*F(V,B**3) < F(24,100)
print("vertices",len(vertices),"triangles",ntri,"B",B)
print("area lower numerator",Alo)
print("area upper numerator",Ahi)
print("volume coefficient numerator",V)
print("area upper",F(Ahi,B*B))
print("volume coefficient",F(V,B**3))
print("PASS: 0.23876 < volume < 0.24; area < 1.73200")
