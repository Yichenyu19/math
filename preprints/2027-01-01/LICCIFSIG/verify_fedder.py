"""Independent exact binary certificate for a_1 of the 5x5 Pfaffian cone.
No external dependencies. Column spaces of homogeneous polynomial ideals
are checked by exponent-tuples and GF(2) elimination, not Groebner bases.
The squarezero multiplication matrix is checked by its rows.
"""
from itertools import combinations, combinations_with_replacement
v=10
pairs=list(combinations(range(5),2))
idx={ij:i for i,ij in enumerate(pairs)}
def mon(t):
    return tuple(t.count(chr(97+i)) for i in range(v))
U=[mon(t) for t in ('aahij abejj abfij abghj aceij acfii acghi adehj adfhi '
    'adghh bbfgj bcegj bcfgi bcggh bdefj bdffi bdfgh ccegi cdeej cdefi '
    'cdegh ddefh').split()]
assert len(set(U))==22 and all(sum(a)==5 for a in U)
F=[]
for i,j,k,l in combinations(range(5),4):
    F.append([tuple(int(r==a)+int(r==b) for r in range(v))
              for a,b in [(idx[i,j],idx[k,l]),(idx[i,k],idx[j,l]),(idx[i,l],idx[j,k])]])
def mons(d):
    for a in combinations_with_replacement(range(v),d):
        yield tuple(a.count(i) for i in range(v))
def gf2(poly):
    z=set()
    for m in poly:
        if m in z: z.remove(m)
        else: z.add(m)
    return z
def mul(a,b):
    return tuple(x+y for x,y in zip(a,b))
def red(z,basis):
    z=set(z)
    while z:
        p=max(z)
        if p not in basis: return z
        z.symmetric_difference_update(basis[p])
    return z
def span(deg):
    # All degree-deg multiples of the five squared quadratic Pfaffians.
    B={}
    for f in F:
        for m in mons(deg-4):
            z=red(gf2(mul(m,tuple(2*x for x in t)) for t in f),B)
            if z: B[max(z)]=z
    return B
B5=span(5); B7=span(7)
assert (len(B5),len(B7))==(50,1050)
assert red(U,B5)
assert all(not red(gf2(mul(t,w) for t in U for w in f),B7) for f in F)
print("I^[2] span ranks (degrees 5, 7):",len(B5),len(B7))
print("u outside I^[2]; each u*Pfaffian inside: PASS")
support={sum(1<<i for i,x in enumerate(t) if x) for t in U if max(t)==1}
assert len(support)==12
res=[]
for outdegree in range(5,11):
    basis={}
    for out in range(1<<v):
        if out.bit_count()!=outdegree: continue
        row=0
        for t in support:
            if out&t==t: row ^= 1<<(out^t)
        while row:
            p=row.bit_length()-1
            if p in basis: row^=basis[p]
            else: basis[p]=row; break
    res.append(len(basis))
assert res==[1,10,40,40,10,1] and sum(res)==102
print("Squarefree support size:",len(support),"row ranks:",res,"sum:",sum(res))
N=[1552,1552,3104,3677,3947,3103,2968,1551,843,573]
D=[12,12,24,29,31,25,24,13,7,5]
diff=[392*y-3*x for x,y in zip(N,D)]
assert all(x>0 for x in diff)
print("392D-3N coefficients:",diff)
