#!/usr/bin/env python3
import math
# Independently verify the two third-trillion extremal witnesses and
# all smaller distinct admissible shifts by trial division.
for n,target,s,t,expected in [(2762670633878,1152383931,45,19,410),(2956282371771,821223704,10,23,395)]:
    f=[0,1]
    while f[-1]<=target:f.append(f[-1]+f[-2])
    shifts={a+b*b for a in f[2:] for b in f[2:] if a+b*b<=target and (a%2 or b%2) and (n-a-b*b)%2==1}
    def divisor(p):
        for d in range(3,math.isqrt(p)+1,2):
            if p%d==0:return d
        return 0
    assert f[s]+f[t]**2==target
    assert all(divisor(n-r)>0 for r in shifts if r<target)
    assert divisor(n-target)==0
    assert len(shifts)-1==expected,(len(shifts),expected)
    print(n,'distinct smaller shifts',len(shifts)-1,'prime',n-target,'verified by trial division')
