"""Optional exact finite sanity checks only: not a proof of the asymptotic theorem."""
from itertools import permutations, product
G=list(permutations(range(3))); I=(0,1,2)
def mul(a,b): return tuple(a[b[i]] for i in range(3))
def prod(xs):
    y=I
    for x in xs:y=mul(y,x)
    return y
# Path of four vertices, three shared tree variables and one fresh root coin.
# Fixed intervening factors and differing product orders model noncommutative lamps.
found=set()
for a,b,c,d in product(G,repeat=4):
    out=(prod((G[1],a,d,G[2])),
         prod((G[3],b,G[4],a)),
         prod((c,G[2],b,G[5])),
         prod((G[4],c,G[1])))
    found.add(out)
assert len(found)==len(G)**4
# Both orientation tracks over a strip with offset +1, relative orientation ±1.
for r in (2,3,7):
 for alpha in (-1,1):
   for offset in (-5,0,4):
    adj={}
    def edge(u,v):
     adj.setdefault(u,set()).add(v);adj.setdefault(v,set()).add(u)
    for x in range(-r,r+1):
      for t in (-1,1):
       for delta in (0,1):
        edge((1,x,t),(2,alpha*x+offset+delta,alpha*t))
    marked={(1,0,-1),(1,0,1)}
    seen=set(marked)
    todo=list(marked)
    while todo:
     for x in adj[todo.pop()]-seen:seen.add(x);todo.append(x)
    assert all((1,x,t) in seen for x in range(-r,r+1) for t in (-1,1))
print("PASS exact S3 tree output count 6^4 = 1296 and 18 signed offset strip graph cases.")
