"""All-parameter extension of the three universal Dujella witnesses."""
from math import isqrt
import argparse
from sympy import factorint
p=argparse.ArgumentParser();p.add_argument('first',type=int);p.add_argument('last',type=int);p.add_argument('limit',type=int);p.add_argument('--half-integral',action='store_true')
args=p.parse_args()
for a in range(args.first,args.last+1):
    if args.half_integral:
        if a%2==0: continue
        # Scale Dujella's rational coefficient parameter a/2 by 2.
        b=3*a+2;c=12*a*a+12*a+2
        known=[1,4,36*a*a+48*a+13]
        differences=(2,a+1,3*a+2,4*a+1)
    else:
        b=3*a+1;c=24*a*a+12*a+1
        known=[2,8,288*a*a+192*a+26]
        differences=(2*a+1,3*a+1,8*a+1)
    assert all(isqrt(v:=(a*x+1)*(b*x+1)*(c*x+1))**2==v for x in known)
    ds=[1]
    for h in sorted(set().union(*(factorint(t) for t in differences))):
        ds += [h*d for d in ds if h*d<=a*args.limit+1]
    print(a,b,c,args.limit,len(known),*known,len(ds),*ds,flush=True)
