import math,json
from replay import W
from functools import lru_cache
M=34*W
@lru_cache(None)
def tau(n):
    z=0
    for d in range(1,math.isqrt(n)+1):
        if n%d==0:z+=1 if d*d==n else 2
    return z
out={}
for B in [42,154]:
    rows={'wheel':0,'paired_pass':0,'paired_and_quotient_pass':0,'rejected_11':0,'seed':None}
    for a in range(1,W,4):
        if math.gcd(a,W)>1 or (13*pow(B,a+W-1,W)+2*(pow(a,3,W)-1))%W:continue
        for l in range(a,M,W):
            if math.gcd(l,M)>1:continue
            n=(13*pow(B,l+M-1,M)+2*(pow(l,3,M)-1))%M
            rows['wheel']+=1
            if any(2*tau(math.gcd(n-j,M))>j+2 for j in range(1,2*tau(M)-1)):continue
            rows['paired_pass']+=1
            if n%17==11:rows['rejected_11']+=1;continue
            rows['paired_and_quotient_pass']+=1
            if rows['seed'] is None:rows['seed']=l
    out[B]=rows
print(json.dumps(out,sort_keys=True,separators=(',',':')))
