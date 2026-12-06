import json
import math
import sys
from pathlib import Path

def roots_of_minus_one(p):
    a=2
    while pow(a,(p-1)//2,p)!=p-1:
        a+=1
    z=pow(a,(p-1)//8,p)
    roots=sorted({pow(z,j,p) for j in (1,3,5,7)})
    if len(roots)!=4 or any(pow(x,4,p)!=p-1 for x in roots):
        raise ArithmeticError(p)
    return roots

def join(values,modulus,residues,p):
    inv=pow(modulus,-1,p)
    return [v+modulus*((r-v)*inv%p) for v in values for r in residues]

def run(source,limit):
    primes=[int(q) for q,_ in source["localFactors"]]
    A=math.prod(primes)
    E=2*A-1
    values,modulus=[0],217
    for p in primes:
        values=join(values,modulus,roots_of_minus_one(p),p)
        modulus*=p
    values=join(values,modulus,[1,5,19,23],24)
    modulus*=24
    bins={}
    possible=[]
    for root in sorted(values):
        for k in range(root,limit+1,modulus):
            fourth=k**4
            exponent=math.gcd(E,fourth)
            bins[exponent]=bins.get(exponent,0)+1
            if pow(3,exponent,fourth+1)==1:
                possible.append(str(k))
    return {"maximumParameter":str(limit),"properLocalOrderBound":220,"A":str(A),"fixedExponent":str(E),"period":str(modulus),"quarticClasses":len(values),"tested":sum(bins.values()),"histogramGCD":{str(d):v for d,v in sorted(bins.items())},"passingParameters":possible,"originalRootVerdict":None}

if __name__=="__main__":
    source=json.loads((Path(__file__).resolve().parent/"proper-orders-220.json").read_text())
    print(json.dumps(run(source,int(sys.argv[1]) if len(sys.argv)>1 else 10**46),indent=2))
