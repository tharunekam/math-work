"""Independent exact audit of the short-factorial endpoint normalization.

This checks equality with the previously audited binomial coefficient
numerators, as well as nonnegativity, for every n5..39 triangle coefficient.
It is a mathematical audit, not a substitute for the Lean kernel receipts.
"""
from pathlib import Path
from math import comb,prod
import hashlib,json,time
from three_level import certificate,C

def fall(x,k):
    return prod(max(x-i,0) for i in range(k))

def horner(x,vals):
    return vals[0]+x*(vals[1]+max(x-1,0)*(vals[2]+max(x-2,0)*(vals[3]+max(x-3,0)*vals[4])))

start=time.monotonic();records=[]
for n in range(5,40):
    rec,mon=certificate(n);r=2*n-2;D=rec['normalization'];M=fall(r,8)
    weights={(a,b):v for (a,b,c),v in mon.items()}
    new=[]
    for k in range(r+1):
        for j in range(r-k+1):
            l=r-k-j
            fsum=horner(l,[horner(r-k-i,[weights.get((i,b),0)*fall(r-i-b,8-i-b) for b in range(5)]) for i in range(5)])
            value=2**n*D*M*(n-2)**k*(n-1)**j-n**(k+j)*fsum
            original=2**n*D*C(r,k)*C(r-k,j)*(n-2)**k*(n-1)**j*n**l-n**r*sum(w*C(c,k)*C(b+c-k,j) for (a,b,c),w in mon.items())
            assert original*M==C(r,k)*C(r-k,j)*n**l*value,(n,k,j,'normalization')
            assert value>=0,(n,k,j,'negative')
            new.append(value)
    records.append({'n':n,'coefficients':len(new),'zero_coefficients':sum(x==0 for x in new),'gap_sha256':hashlib.sha256(json.dumps(new,separators=(',',':')).encode()).hexdigest()})
receipt={'status':'all exact identities and inequalities passed','dimensions':[5,39],
         'coefficients':sum(x['coefficients'] for x in records),'seconds':round(time.monotonic()-start,3),
         'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
         'formal_check':False,'records':records}
Path(__file__).with_name('falling-level-receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps({k:v for k,v in receipt.items() if k!='records'}))
