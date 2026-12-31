"""Exact truth-table audit; Python 3.10+, no dependencies or file inputs."""
from fractions import Fraction as F
from collections import Counter

def seed(x):
    s = [1 - 2 * ((x >> i) & 1) for i in range(5)]
    cycle = sum(s[i]*s[(i+1) % 5] for i in range(5))
    diag = sum(s[i]*s[(i+2) % 5] for i in range(5))
    return F(-1-2*cycle+diag, 6)

def audit(t, expected_levels, expected_influence):
    N = len(t); n = (N-1).bit_length()
    assert N == 1 << n
    # Exhaust all subsets S, directly using the Walsh definition.
    coeff = {S: sum(v * (-1)**((x & S).bit_count()) for x,v in enumerate(t))/N
             for S in range(N)}
    levels = {S.bit_count() for S,c in coeff.items() if c}
    l1 = [sum(abs(v-t[x ^ (1 << i)]) for x,v in enumerate(t))/(2*N)
          for i in range(n)]
    assert max(map(abs,t)) == 1
    assert levels == expected_levels and l1 == [expected_influence]*n
    assert sum(l1) == F(25,12)
    assert sum(c*c for c in coeff.values()) == sum(v*v for v in t)/N
    print(f"n={n}; range histogram: {sorted(Counter(t).items())}")
    print(f"Walsh levels={sorted(levels)}; degree={max(levels)}; "
          f"each influence={l1[0]}; total={sum(l1)}")

t = [seed(x) for x in range(32)]
assert Counter(t) == {-1:12, F(-1,3):10, 1:10}
print("6 f(mask), masks 0 through 31, 1-bit means negative sign:")
print(" ".join(str(6*v) for v in t))
audit(t, {0,2}, F(5,12))
u = [(t[x & 31] - t[x >> 5])/2 for x in range(1024)]
audit(u, {2}, F(5,24))

