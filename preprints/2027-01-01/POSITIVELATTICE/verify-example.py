"""Independent finite exact certificate for the support costs and matrices."""
from fractions import Fraction as Q

def comps(cap, n):
    if n == 0:
        yield ()
        return
    for i in range(cap+1):
        for rest in comps(cap-i, n-1):
            yield (i,) + rest

def certify(coeff, mandatory, expected, dual):
    others = [i for i in range(4) if i != mandatory]
    for mask, cost in expected.items():
        support = {mandatory} | {i for j,i in enumerate(others) if mask>>j & 1}
        got = None
        for vector in comps(cost, 4):
            if {i for i,v in enumerate(vector) if v} != support:
                continue
            if sum(a*b for a,b in zip(coeff,vector)) == 0:
                if got is None or sum(vector)<got[0]:
                    got=(sum(vector),vector)
        assert got is not None and got[0]==cost, (coeff,mask,got)
        assert sum(dual[i] for i in support)<=cost
        print(coeff, mask, got)
    assert all(sum(Q(1,2) for p in (3,5,6) if i==mandatory or p>>(others.index(i))&1)>=1 for i in range(4))
    assert sum(Q(expected[p],2) for p in (3,5,6))==sum(dual)
    return sum(dual)

a=(7,2,4,-9); b=(-17,16,1,3)
ka=certify(a,3,{1:16,2:11,4:13,3:3,5:5,6:7,7:8},[Q(1,2),Q(5,2),Q(9,2),Q(0)])
kb=certify(b,0,{1:33,2:18,4:20,3:3,5:7,6:8,7:10},[Q(0),Q(1),Q(2),Q(6)])
C=[[3,4,4,5],[2,3,4,4],[1,8,1,3],[6,4,1,6]]
assert all(x>0 for row in C for x in row)
assert all(sum(x*y for x,y in zip(row,a))==0 for row in C)
assert all(sum(x*y for x,y in zip(col,b))==0 for col in zip(*C))
mass=sum(map(sum,C))
assert mass==59 and mass<ka*kb
eta=Q(mass)/(ka*kb)
assert max(eta*ka+kb,ka+eta*kb)==Q(140,9)<ka+kb==Q(33,2)
print("PASS", ka,kb,mass,eta,max(eta*ka+kb,ka+eta*kb),ka+kb)
