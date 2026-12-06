from collections import defaultdict
from fractions import Fraction
from math import isqrt
import json,sys
groups=defaultdict(set)
coverage=[]
for line in sys.stdin:
    f=line.split()
    if f[0]=='count':
        low,high,stride=map(int,f[1:4])
        coverage.extend(range(low,high+1,stride))
        continue
    assert f[0]=='pair'
    k,l,x,y,d,e=map(int,f[1:])
    h=Fraction(d,e)
    assert h==Fraction(k*k+l*l-1,k*k*l*l)==Fraction(x*x+y*y-1,x*x*y*y)
    groups[h].update([(k,l),(x,y)])
assert sorted(coverage)==list(range(2,3201)) and len(groups)==3197
def square(q):
    return isqrt(q.numerator)**2==q.numerator and isqrt(q.denominator)**2==q.denominator
comp=[(str(h),sorted(ps)) for h,ps in sorted(groups.items()) if square(1-h)]
direct=[(str(h),sorted(ps)) for h,ps in sorted(groups.items()) if square(h)]
assert (len(comp),len(direct))==(4,11)
assert all(len(ps)==2 for _,ps in comp+direct)
print(json.dumps(dict(complementary=comp,direct=direct)))
