from fractions import Fraction as Q
P=[(Q(x),Q(y)) for x,y in [(-3,0),(-2,-2),(0,-3),(2,-1),(2,2),(-3,2)]]
def sub(a,b): return (a[0]-b[0],a[1]-b[1])
def dot(a,b):return a[0]*b[0]+a[1]*b[1]
def det(a,b):return a[0]*b[1]-a[1]*b[0]
def area(poly):return abs(sum(det(a,b) for a,b in zip(poly,poly[1:]+poly[:1])))/2

def clip(poly,fun):
    res=[]
    for a,b in zip(poly,poly[1:]+poly[:1]):
        u,v=fun(a),fun(b)
        if u>=0:res.append(a)
        if (u<0<v) or (v<0<u):
            t=u/(u-v)
            res.append(tuple(a[i]+t*(b[i]-a[i]) for i in range(2)))
    return res

orientation=[det(sub(b,a),sub(c,a)) for a,b in zip(P,P[1:]+P[:1]) for c in P if c not in (a,b)]
assert min(orientation)==2
assert area(P)==20
expected=[Q(11),Q(11),Q(14),Q(59,4),Q(20),Q(10)]
values=[]
for i,(a,b) in enumerate(zip(P,P[1:]+P[:1])):
    e=sub(b,a); ee=dot(e,e)
    strip=clip(clip(P,lambda x:dot(sub(x,a),e)),lambda x:ee-dot(sub(x,a),e))
    assert all(0<=dot(sub(x,a),e)<=ee for x in strip)
    v=area(strip); assert v==expected[i]; values.append(v)
    print(f"strip {i+1}: {v}; vertices = {','.join('('+str(x)+','+str(y)+')' for x,y in strip)}")
mean=2*sum(values)/area(P)
assert sum(values)==Q(323,4) and mean==Q(323,40) and mean>8
print('support determinant minimum =',min(orientation))
print('polygon area =',area(P))
print('sum of strips =',sum(values))
print('mean =',mean,'; excess =',mean-8)
for d in range(2,13):
    m=Q(363,40)**(d//2)*3**(d%2)-1
    assert m>3**d-1
print('Product inequality tested exactly for d=2,...,12; general proof is algebraic.')
