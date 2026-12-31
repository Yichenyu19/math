from math import comb

def B(p,k):
    return comb(p,k) if 0 <= k <= p else 0

def coeff(p,m,i):
    def a(v,j):
        return B(p,j)*v**max(0,p-j)
    return ((m*m-1)*a(m-2,i)+2*m*a(m-2,i-1)+a(m-2,i-2)
            +2**p*a(m-1,i)-(m-1)**2*a(m,i)
            -2*(m-1)*a(m,i-1)-a(m,i-2))

def num(d,r,h):
    return ((r*r-1)*(r-2)**h+2*r*(d-r)*(r-1)**h
            +(d-r)**2*r**h+(2*r-2)**h)

def gap(d,r,h):
    return num(d,r,h)-(d-1)**2*r**h

for h,m in [(4,3),(5,4),(9,32)]:
    assert all(coeff(h,m,i)<=0 for i in range(h+3))
    assert all(gap(m,r,h)<=0 for r in range(3,m))

hist={}; total=0
for d in range(4,32):
    for r in range(3,d):
        total+=1
        if gap(d,r,9)<=0: continue
        for k in range(3,10):
            if (gap(d,r,k)<0 and
                num(d,d,k)*r**k>num(d,r,k)*d**k):
                hist[k]=hist.get(k,0)+1
                break
        else: raise AssertionError((d,r))
assert total==406 and hist=={4:3,5:8,6:32,7:95,8:84}
print("PASS: all reference checks and 406 middle-interval pairs; histogram",hist)
