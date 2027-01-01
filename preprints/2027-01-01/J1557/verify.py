from math import comb
m,q=35,51
counts=[comb(q,k)*sum((-1)**j*comb(k,j)*(k-j)**m for j in range(k+1)) for k in range(m+1)]
D=q**m; N=sum(counts[26:]); checks=(2*(q-1)**m-D,637500**35-2*624999**35,2500*N-1257*D)
assert sum(counts)==D
assert all(n>0 for n in checks)
print('N =',N,'\nD =',D,'\nchecks =', checks)
