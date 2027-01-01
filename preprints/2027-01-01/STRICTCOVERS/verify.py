"""Finite test of both exact geometric examples. Prime q only; the proof covers all prime powers."""
from itertools import product,combinations
def norm(v,q):
    k=next(x for x in v if x)
    return tuple((x*pow(k,-1,q))%q for x in v)
def test(q,d,which):
    vec=[x for x in product(range(q),repeat=d) if any(x)]
    projective=sorted({norm(x,q) for x in vec})
    xs=projective if which=="A" else vec
    def dot(x,y):return sum(a*b for a,b in zip(x,y))%q
    wanted=(q-1)*q**(d-2) if which=="A" else q**(d-2)
    select={v:set(l for l in projective if dot(v,l)==0) for v in projective}
    select={v:set(sorted(s)[:wanted]) for v,s in select.items()}
    parts=[]; rows=[[] for _ in xs]
    for i,l in enumerate(projective):
        blocks={}
        for j,x in enumerate(xs):
            y=dot(l,x)
            if which=="A": b=("H",) if y else ("S",x)
            elif y: b=("f",y)
            elif l in select[norm(x,q)]:b=("L",norm(x,q))
            else:b=("S",x)
            blocks[b]=blocks.get(b,0)|(1<<j); rows[j].append(b)
        parts.append(list(blocks.values()))
    assert all(sum(a==b for a,b in zip(x,y))==wanted for x,y in combinations(rows,2))
    goal=(1<<len(xs))-1;blocks=sorted(set(b for part in parts for b in part),key=int.bit_count,reverse=True)
    # Removing a block contained in another does not change minimum cover size.
    bs=[]
    for x in blocks:
        if all((x|y)!=y for y in bs):bs.append(x)
    def search(left,mask):
        if not mask:return True
        if not left or max((b&mask).bit_count() for b in bs)*left<mask.bit_count():return False
        first=mask&-mask
        return any(search(left-1,mask&~b) for b in bs if first&b)
    tau=d if which=="A" else (d-1)*(q-1)+1
    assert search(tau,goal) and not search(tau-1,goal)
    print(which,q,d,len(xs),len(parts),wanted,tau,flush=True)
for q,d in [(2,2),(2,3),(2,4),(2,5),(3,2),(3,3),(5,2)]:
    for a in ["A","C"]:test(q,d,a)
print("Finite projective examples agree with the closed formulas.")

