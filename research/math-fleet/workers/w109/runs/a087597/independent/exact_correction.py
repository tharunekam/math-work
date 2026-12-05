"""Elementary congruence certificate for the exact correction to the one-digit construction."""
from math import gcd, lcm

def residue_filter(period, leading, end, moduli, prior_period=1):
    shared = gcd(period,prior_period)
    allowed = [(p,r) for p in range(period) if (p-1)%shared==0
               for r in range(period) if r%shared==0]
    for mod in moduli:
        assert pow(10,period,mod)==1
        ten = [pow(10,i,mod) for i in range(period)]
        squares = {i*i%mod for i in range(mod)}
        allowed = [(p,r) for p,r in allowed if
            ((800*leading*ten[p]-160)*ten[r]**2-240*ten[r]+9-8*end)%mod in squares]
    return allowed

base60=[7,11,13,31,37,41,61,101,211,241,271,3541]
later504=[7,11,13,19,29,43,73,101,127,137,239,281,1009,1933,2689,3169,7841,10837,23311]
assert not residue_filter(60,2,6,base60)
assert residue_filter(60,1,5,base60)==[(1,0)]
assert residue_filter(504,1,5,later504,60)==[(1,0)]
assert lcm(60,504)==2520
print("Only digit type (1,0,8,5) can survive; p=1 and r=0 modulo 2520.")
