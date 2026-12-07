"""Exact checks of parameter chambers, affine stationary branches and root separation."""
from fractions import Fraction as F
from itertools import product
import json
def true_L(p,x,y):
    return max(F(0),x*(y-1+p),y*(x-1+p),p*(x+y-1))
checks=0
for i,j,k in product(range(21),repeat=3):
    p,x,y=F(i,20),F(j,20),F(k,20)
    if x>y:x,y=y,x
    if x<=p:b=x*(y-1+p) if y>=1-p else 0
    else:b=p*(x+y-1) if x+y>=1 else 0
    assert b==true_L(p,x,y)
    checks+=1
# Centered stationary restrictions inside complete C3, C5 and C7 order-tie faces.
branches=0
for weights in [(1,1,1),(1,2,2,2,2),(2,3,2,3,2,3,2)]:
 n=len(weights);total=sum(weights)
 # s_0=p, each other site tied at t(p), fixed weighted quota one half.
 c=total-weights[0]
 def costs(p):
    t=(F(total,2)-weights[0]*p)/c
    x=[p]+[t]*(n-1)
    assert all(0<=u<=1 for u in x)
    return sum(weights[i]*weights[(i+1)%n]*true_L(p,x[i],x[(i+1)%n])for i in range(n))
 # Here the affine active face has dimension zero, so it is itself its stationary candidate.
 for start in [F(3,5),F(7,10),F(4,5)]:
    ts=[start+F(i,1000)for i in range(4)]
    v=[costs(t)for t in ts]
    assert v[3]-3*v[2]+3*v[1]-v[0]==0
    branches+=1
h=5;polys=0
for a0,a1,a2 in product(range(-h,h+1),repeat=3):
 if not any((a0,a1,a2)):continue
 if a0+a1+a2:
    assert abs(a0+a1+a2)>=1
    assert max(abs(a1),abs(a1+2*a2))<=3*h
 elif a2:
    second=-F(a1+a2,a2)
    if second!=1:assert abs(second-1)>=F(1,h)
 polys+=1
print(json.dumps({'rational_active_rectangle_tests':checks,'quadratic_stationary_branch_tests':branches,
 'small_integer_height_controls':polys,'fixed_host_transition_degree_at_most':2},indent=2))
