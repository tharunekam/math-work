# Adapted from W39 g53. Sympy proposes factorizations; verifier checks all of them.
import json
from math import gcd
from sympy import factorint
primes=[7887212783101576681,7901757419140803319,7901757419125873201,7901754914400326789,7901750861670483751,7741256775324436493,7685722710447388309]
cert={}
def prove(n):
    if n==2 or str(n) in cert:return
    f={int(q):int(e) for q,e in factorint(n-1).items()}
    for q in f:prove(q)
    a=2
    while pow(a,n-1,n)!=1 or any(gcd(pow(a,(n-1)//q,n)-1,n)!=1 for q in f):a+=1
    cert[str(n)]=[a,[[str(q),e] for q,e in sorted(f.items())]]
for p in primes:prove(p)
with open('lucas.json','w') as out:json.dump(cert,out,separators=(',',':'),sort_keys=True);out.write('\n')
print('nodes',len(cert),'bytes',len(open('lucas.json').read()))
