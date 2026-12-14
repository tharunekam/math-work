# Independent Python replay; reads the committed affine-singleton.json.
import json,sys
from math import gcd,prod
from functools import reduce
from collections import Counter
data=json.load(open(sys.argv[1]))
def norm(z):
    x,y=z
    return ((2*x-y)**2+3*y*y)//4
summary={"cases":0,"edges":0,"tag_checks":0,"exact_tests":0,"strict":0}
for x in data["rows"]:
    A,B=x["A"],x["B"]; n=len(A); P=prod(x["ps"])
    assert n==len(B)==x["n"] and len(set(map(tuple,A+B)))==2*n
    L=[norm((a-u,b-v)) for a,b in A for u,v in B]
    assert sorted(set(L))==x["palette"] and reduce(gcd,L)==1
    R2=max(map(norm,A+B)); D=4*R2
    assert R2==x["R2"] and P<D<P*P
    for p,(s,t) in zip(x["ps"],x["offsets"]):
        r,w=[j for j in range(p) if (j*j+j+1)%p==0]
        def tag(z):
            a,b=z
            f=(a+r*b)%p==s; g=(a+w*b)%p==t
            assert f!=g
            return f
        ta=list(map(tag,A)); tb=list(map(tag,B))
        assert Counter(ta)==Counter(tb)=={True:n//2,False:n//2}
        assert all((l%p==0)==(a==b) for l,(a,b) in zip(L,((a,b) for a in ta for b in tb)))
    excluded=[k for k in range(1,n//2+1) if P**(2*n-4*k)*k**(4*k)>D**n*(n+k)**(4*k)]
    assert max(excluded,default=0)==x["exactExcluded"]
    def le_packing(j):
        t=(j-1)*P-4*R2
        return t<=0 or t*t<=16*R2*P
    v=x["oldPacking"]; assert le_packing(v) and not le_packing(v+1)
    summary["cases"]+=1; summary["edges"]+=n*n; summary["tag_checks"]+=n*n*len(x["ps"])
    summary["exact_tests"]+=n//2; summary["strict"]+=int(max(excluded,default=0)+1>(n+v-1)//v)
print(json.dumps(summary,sort_keys=True))
