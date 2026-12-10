# Generator only. The verifier uses no sympy and validates all factorisations.
import json
from math import gcd
from sympy import factorint
primes=[8469140055543993461,8469140053707681143,8469140022592713371,8469139969276422071,8467027280561868101,8449067479803881809,8592712445450310091,8592712445320677727,8592712445401585871,8592712445284788739,8592710897441596169,8590600960372390793]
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
print(open('lucas.json').read())
