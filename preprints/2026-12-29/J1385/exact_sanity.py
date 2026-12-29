#!/usr/bin/env python3
"""Supplementary symbolic/rational arithmetic checks for the analytic proof.
No finite sampling is used to assert the all-plane geometric lemma.
Requires sympy; tested with 1.14.0.
"""
from fractions import Fraction as Q
import sympy as s
import platform

def require(ok, msg):
    if not ok: raise AssertionError(msg)

a,x,y,r,theta=s.symbols("a x y r theta", real=True)
X=s.Matrix([x,y,a*(x**3-3*x*y**2),a*(3*x*x*y-y**3)])
Xd=X.diff(x); Yd=X.diff(y); metric=1+9*a*a*(x*x+y*y)**2
require(s.expand(Xd.dot(Xd)-metric)==0,'metric xx')
require(s.expand(Yd.dot(Yd)-metric)==0,'metric yy')
require(s.expand(Xd.dot(Yd))==0,'metric xy')
require(X.diff(x,2)+X.diff(y,2)==s.zeros(4,1),'coordinate harmonicity')
polar=X.subs({x:r*s.cos(theta),y:r*s.sin(theta)})
radial=polar.diff(r).subs(r,1).applyfunc(s.trigsimp)
require(s.trigsimp(radial.dot(radial)-(1+9*a*a))==0,'radial conormal normalization')
area_over_pi=2*s.integrate((1+9*a*a*r**4)*r,(r,0,1))
require(s.expand(area_over_pi-(1+3*a*a))==0,'area')
u=s.Matrix([s.cos(theta),s.sin(theta)])
v=s.Matrix([s.cos(3*theta),s.sin(3*theta)])
mean=lambda e:s.simplify(s.integrate(e,(theta,0,2*s.pi))/(2*s.pi))
require((u*u.T).applyfunc(mean)==s.eye(2)/2,'frequency-one mean covariance')
require((u*v.T).applyfunc(mean)==s.zeros(2,2),'frequency cross terms')
require(mean(v.dot(v))==1,'frequency-three norm')
delta=Q(1,64)
require(9*130 < 63**2,'3 sqrt(130)+1 <64')
require(2*delta-delta*delta>=delta,'triangle cap')
require(delta*Q(1,8)/2==Q(1,1024),'cap area bound')
large=1+Q(16383,5000)-Q(201,100)**2
require(large==Q(2365,10000)>0,'large projection gap')
require(Q(1,200)>Q(1,8192),'large branch, using pi>1')
small=Q(4999,5000*1024)-Q(1,8192)-Q(4,5000)
require(small==Q(278,5120000)>0,'small projection gap')
require(3*Q(1,384)*128==1,'stretch-conormal cancellation')
print('PASS exact coordinate metric, harmonicity, boundary norm, area integral, and Fourier orthogonality')
print('exact large-case squared comparison residual:',large)
print('exact small-case area comparison residual:',small)
print('Python:',platform.python_version(),'Sympy:',s.__version__)
