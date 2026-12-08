"""Find explicit forbidden binary suppliers for odd divisors of a/2."""
from itertools import count
from math import gcd, isqrt
from sympy import primerange, factorint
from functools import cache
import json,sys
BOUND=2500000
core={3,5,7,13,127,163,1303,3301,3361,8191}
@cache
def obstruction(q):
    if q==2 or q==41 or q in core:
        return None
    if q<=18128:
        return [q]
    for p in factorint(q+1):
        if p>2 and p!=41 and p not in core:
            x=obstruction(int(p))
            if x:return [q]+x
    return None
answers={}
for q in primerange(5,BOUND):
    if q%4!=1:continue
    v=q-1
    v2=(v&-v).bit_length()-1
    if pow(2,(q-1)//(1<<(v2-2)),q)!=1 or pow(2,(q-1)//(1<<(v2-1)),q)!=q-1: continue
    k=v>>v2
    for p in factorint(k):
        while k%p==0 and pow(4,k//p,q)==q-1:k//=p
    if k==1 or gcd(k,105)!=1:continue
    x=obstruction(q)
    if x and (k not in answers or (len(x),max(x))<(len(answers[k]),max(answers[k]))):
        answers[k]=x
keys=sorted(answers)
prim=[]
for k in keys:
    if k<=30000 and all(k%j for j in prim):
        prim.append(k)
out=[[k,answers[k]] for k in prim]
if len(sys.argv)>1:
    open(sys.argv[1],'w').write(json.dumps(out,separators=(',',':'))+'\n')
print(len(out),sum(len(x)==1 for k,x in out),sum(len(x)==2 for k,x in out),sum(len(x)>2 for k,x in out))
print(out[:80])
