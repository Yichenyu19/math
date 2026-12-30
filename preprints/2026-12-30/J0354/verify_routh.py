#!/usr/bin/env python3
"""Exact arithmetic certificate for the degree-nine polynomial in the rigid model."""
from fractions import Fraction
from math import factorial

# ascending coefficients of x(x+1)...(x+9)
p = [1]
for j in range(10):
    q = [0]*(len(p)+1)
    for k, a in enumerate(p):
        q[k] += j*a
        q[k+1] += a
    p = q

# Q(s)=sum_{j=1}^{10} p_j*j!*s^{10-j}, descending coefficients
a = [factorial(i)*p[i] for i in range(1,11)]
assert a == [362880,2053152,7036200,17368320,32319000,
             45556560,47628000,35078400,16329600,3628800]
n = len(a)-1
cols = (n+2)//2
R = [[Fraction(0) for _ in range(cols)] for _ in range(n+1)]
R[0][:len(a[::2])] = map(Fraction, a[::2])
R[1][:len(a[1::2])] = map(Fraction, a[1::2])
for i in range(2,n+1):
    assert R[i-1][0] != 0
    for j in range(cols-1):
        R[i][j] = (R[i-1][0]*R[i-2][j+1]
                   - R[i-2][0]*R[i-1][j+1])/R[i-1][0]
C = [row[0] for row in R]
assert all(C)
expected = [
    Fraction(362880), Fraction(2053152), Fraction(28276986600,7129),
    Fraction(2796844404192,581831), Fraction(127342977591557700,29133795877),
    Fraction(9287796569864112,3080806439), Fraction(21869242084167760800,64498587290723),
    Fraction(-1170331799243640192,22045091369),
    Fraction(2524818590658375883200,338637673392257), Fraction(3628800)]
assert C == expected
changes = sum(x*y < 0 for x,y in zip(C,C[1:]))
assert changes == 2
print("Q descending coefficients:", a)
print("Routh first column:")
for c in C:
    print(c)
print("Right-half-plane root count by Routh criterion:", changes)

