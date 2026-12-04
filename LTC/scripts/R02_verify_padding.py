"""Exact, dependency-free certificate for the two counts and rook sums."""
from itertools import permutations, combinations
from functools import lru_cache
from collections import Counter
from math import factorial

MU = (6,6,4,3,2,1)
LAM = (6,6,4,3,3,1)

@lru_cache(None)
def rows(k):
    return tuple(permutations(range(1,k+1)))

def wide(p):
    return all(sum(q[:j]) >= sum(min(j,x) for x in q)
               for k in range(1,len(p)+1) for q in combinations(p,k)
               for j in range(1,max(q)+1))

def column_profiles(p):
    used = [0]*p[0]
    def rec(i):
        if i < 0:
            yield tuple(used)
            return
        for row in rows(p[i]):
            bits = [1 << (a-1) for a in row]
            if any(used[c] & b for c,b in enumerate(bits)):
                continue
            for c,b in enumerate(bits): used[c] ^= b
            yield from rec(i-1)
            for c,b in enumerate(bits): used[c] ^= b
    return Counter(rec(len(p)-1))

def rook_counts(profile):
    dp = {0:1}
    for col in profile:
        new = dp.copy()
        for mask,n in dp.items():
            avail = col & ~mask
            while avail:
                b = avail & -avail
                avail -= b
                new[mask|b] = new.get(mask|b,0) + n
        dp = new
    out = [0]*7
    for mask,n in dp.items(): out[mask.bit_count()] += n
    return out

def sums(p):
    profiles = column_profiles(p)
    out = [0]*7
    for profile,n in profiles.items():
        for j,r in enumerate(rook_counts(profile)):
            out[j] += n*r
    return out, len(profiles)

def mul_linear(p, c):
    q=[0]*(len(p)+1)
    for i,a in enumerate(p):
        q[i] += c*a
        q[i+1] += a
    return q

def shifted_difference(A,B):
    out=[0]*7
    for j,(a,b) in enumerate(zip(A,B)):
        term=[(-1)**j*(a-b)]
        for c in range(2,8-j): term=mul_linear(term,c)
        for i,v in enumerate(term): out[i]+=v
    return out

def ext(R,N):
    return sum((-1)**j*r*factorial(N-j) for j,r in enumerate(R))

assert wide(MU) and wide(LAM)
assert sum(MU)==22 and sum(LAM)==23
assert LAM[4]==MU[4]+1 and MU[:4]==LAM[:4] and MU[5:]==LAM[5:]
A,a=sums(MU); B,b=sums(LAM)
assert A==[88,1936,13992,40296,44920,15904,992]
assert B==[64,1472,11072,32768,36416,11968,576]
P=shifted_difference(A,B)
assert P==[176,792,1448,1392,720,184,24] and all(c>0 for c in P)
assert (ext(A,7),ext(B,7))==(240,64)
print('mu rook sums:',A,'distinct column profiles:',a)
print('lambda rook sums:',B,'distinct column profiles:',b)
print('difference polynomial (ascending):',P)
print('N=7 extension counts:',ext(A,7),ext(B,7))
print('PASS: both shapes wide; exact enumeration and all-N polynomial verified.')
