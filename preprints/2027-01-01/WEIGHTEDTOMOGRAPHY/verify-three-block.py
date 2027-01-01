# Exact integer determinant, stdlib only.
from fractions import Fraction
E=[[[1,0],[0,1]],[[0,1],[-1,-1]],[[-1,-1],[1,0]]]
O=[[[1,0],[-1,-1]],[[0,1],[1,0]],[[-1,-1],[0,1]]]
D=[[-1,2,2],[2,-2,-1],[1,2,-1]]
mat=[[Fraction(D[i//2][j//2]*(E[j//2][i%2][j%2]-O[i//2][i%2][j%2])) for j in range(6)] for i in range(6)]
det=Fraction(1)
for j in range(6):
 i=next(i for i in range(j,6) if mat[i][j])
 if i!=j:
  mat[i],mat[j]=mat[j],mat[i];det=-det
 pivot=mat[j][j];det*=pivot
 for i in range(j+1,6):
  ratio=mat[i][j]/pivot
  for k in range(j,6):mat[i][k]-=ratio*mat[j][k]
assert det==-756
print("exact determinant:",det)
