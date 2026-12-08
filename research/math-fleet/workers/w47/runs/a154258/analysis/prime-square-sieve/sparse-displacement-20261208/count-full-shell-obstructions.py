#!/usr/bin/env python3
"""Count every eligible index pair in the full prime-square shells of the new Proth roots."""
import math,json,bisect
from pathlib import Path
p=Path(__file__).parent
for B,line in zip((128,256,512),(p/'full-shell-proth-search.log').read_text().splitlines(),strict=True):
    e,k,a,tried=map(int,line.split());m=(k<<e)+1
    assert pow(a,(m-1)//2,m)==m-1 and k%2 and 0<k<1<<e
    f=[0,1]
    while f[-1]<=2*m: f.append(f[-1]+f[-2])
    I=bisect.bisect_right(f,2*m-1)-1; J=bisect.bisect_right(f,math.isqrt(2*m-1))-1
    count=0
    for j in range(2,J+1):
        i=bisect.bisect_right(f,2*m-f[j]**2)-1
        count+=i-1-(i//3 if j%3==0 else 0)
    c2=0;i0=I
    for j in range(2,J+1):
        while f[i0]+f[j]**2>2*m:i0-=1
        c2+=sum(1 for i in range(2,i0+1) if i%3!=0 or j%3!=0) if i0<1000 else i0-1-(i0//3 if j%3==0 else 0)
    assert count==c2
    K=J//2; U=bisect.bisect_right(f,math.isqrt(2*m-f[K]))-1
    assert K>=6 and f[K+1]**2-f[K]**2>f[K]
    lb=sum(K-1-(K//3 if j%3==0 else 0) for j in range(K,U+1))
    print(json.dumps(dict(B=B,root_digits=len(str(m)),max_ordinary_index=I,max_square_index=J,eligible_index_pairs=count,distinct_offsets_lower_bound=lb,distinct_rectangle=[2,K,K,U])))
