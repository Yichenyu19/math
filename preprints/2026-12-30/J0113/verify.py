"""J0113: exact finite certificates, Python 3 standard library only."""
from collections import defaultdict, deque
from fractions import Fraction

def reach(S,p,neighbors):
    seen={p}; q=deque([p])
    while q:
        for u in neighbors(q.popleft()):
            if u in S and u not in seen:
                seen.add(u);q.append(u)
    return seen

def variance(M):
    mu=Fraction(sum(M),len(M))
    return sum((x-mu)**2 for x in M)/len(M)

R=(0,2,12,14,77)
templates=((0,2),(0,7),(0,77),(12,14),(12,42))
for M in ((0,5,35,40),(0,7,35,42)):
    V={s+r for s in M for r in R}
    E={(s+a,s+b) for s in M for a,b in templates}
    adj=defaultdict(set)
    for a,b in E:
        adj[a].add(b);adj[b].add(a)
    assert len(V)==20 and len(E)==20
    assert all(a in V and b in V and a<b for a,b in E)
    assert reach(V,0,lambda v:adj[v])==V
    print('Smooth graph',M,'V',len(V),'E',len(E),
          'b1',len(E)-len(V)+1,'variance',variance(M))
for M in ((-20,-10,10,20),(-18,-12,12,18)):
    E={(a,b) for a in M for b in M if b-a in (6,10,20,24)}
    assert sorted(E)==list(zip(M,M[1:]))
    print('Ball graph',M,'edges',sorted(E),'variance',variance(M))

rows=[[6,7,8],[6,8],[4,6,8,12],[4,5,6,12,13],[4,5,11,12,13],
      [4,5,12,13],[5,12,13,14],[5,9,13],[9,13,15,17],
      [8,9,15,16,17],[8,15,17,19],[17,18,19]]
G={(x,y) for y,row in enumerate(rows) for x in row}
assert len(G)==46
dirs=((1,0),(-1,0),(0,1),(0,-1))
def neighbors(p):
    x,y=p
    return [(x+i,y+j) for i,j in dirs]

def check_cells(C):
    """Unit grid, exact flood-fill and cubical Euler characteristic."""
    xmin,xmax=min(x for x,y in C),max(x for x,y in C)
    ymin,ymax=min(y for x,y in C),max(y for x,y in C)
    assert reach(C,min(C),neighbors)==C
    V=set();E=set()
    for x,y in C:
        corners=[(x,y),(x+1,y),(x+1,y+1),(x,y+1)]
        V.update(corners)
        E.update(tuple(sorted(e)) for e in zip(corners,corners[1:]+corners[:1]))
    for x,y in V:
        a,b,c,d=((x+i,y+j) in C
                 for i,j in [(-1,-1),(0,-1),(-1,0),(0,0)])
        assert not (a==d and b==c and a!=b)
    void={(x,y) for x in range(xmin-1,xmax+2)
                for y in range(ymin-1,ymax+2)}-C
    void-=reach(void,(xmin-1,ymin-1),neighbors)
    holes=0
    while void:
        void-=reach(void,min(void),neighbors);holes+=1
    assert holes==1-len(V)+len(E)-len(C)
    return len(C),xmax-xmin+1,len(V),len(E),holes

for M,w,h,v in [((0,5,15,20),36,4,Fraction(125,2)),
                ((0,3,15,18),34,5,Fraction(117,2))]:
    C={(x+s,y) for x,y in G for s in M}
    assert len(C)==4*len(G)==184
    result=check_cells(C)
    assert result[:2]==(184,w) and result[-1]==h and variance(M)==v
    print('184-cell',M,'cells/width/vertices/edges/holes',result,'var',v)

for b,w,r,c,h in [(5,766,64,509,382),(7,768,66,507,376)]:
    S={a+d+12*j+k for a in (0,385) for d in (0,b)
                     for j in range(32) for k in range(5)}
    assert len(S)==640 and max(S)-min(S)==w
    runs=sum(s-1 not in S for s in S)
    cross=len(S & {s+4 for s in S})
    assert (runs,cross,1-2*runs+cross)==(r,c,h)
    # Direct quarter-square geometry, not just the contact graph.
    U={(4*s+i,j) for s in S for i in range(4) for j in range(4)}
    U|={(4*s+i,j) for s in S for i in range(1,3) for j in range(4,8)}
    U|={(4*(s+4)+i,j) for s in S for i in range(4) for j in range(12,16)}
    U|={(4*(s+4)+i,j) for s in S for i in range(1,3) for j in range(8,12)}
    result=check_cells(U)
    assert result[0]==640*3*16 and result[1]==4*(w+5) and result[-1]==h
    print('Two-row',b,'runs/cross/holes',(r,c,h),
          'quarter-cell geometry',result)
print('ALL EXACT CERTIFICATES PASS')
