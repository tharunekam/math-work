"""Exact two-root Euler window, conditional on the physical unanchored prime sectors."""
from math import isqrt, prod
import json

CORE=(3,5,7,13,127,3301,163,1303,3361,8191)
N=prod(p+1 for p in CORE)
D=prod(CORE)
LIMIT=36749

def prime(n):
    return n>=2 and all(n%p for p in range(2,isqrt(n)+1))

def by_index():
    rows={}
    for r in range(5,(LIMIT-1)//4+1,2):
        if not prime(r):continue
        for q in range(4*r+1,LIMIT+1,4*r):
            if prime(q) and pow(4,r,q)==q-1:
                assert q not in rows
                rows[q]=r
    return sorted(rows.items())

def by_root():
    out=[]
    for q in range(5,LIMIT+1,4):
        if not prime(q):continue
        k=(q-1)//4
        divs=set()
        for d in range(1,isqrt(k)+1):
            if k%d==0:divs.update((d,k//d))
        roots=[r for r in divs if r>=5 and prime(r) and pow(4,r,q)==q-1]
        assert len(roots)<=1
        if roots:out.append((q,roots[0]))
    return out

def obstruction(p,q):
    return N*(p+1)*(q+1)-2*D*p*q

def window(rows,filter_row):
    rows=[r for r in rows if filter_row(r)]
    i=next(k for k in range(1,len(rows)) if obstruction(rows[k-1][0],rows[k][0])<0)
    assert i>=2 and obstruction(rows[i-2][0],rows[i-1][0])>=0
    return dict(maximum_at_least=rows[i][0],eligible_below=i,
                excluded_last_pair=rows[i-2:i],first_passing_pair=rows[i-1:i+1],
                excluded_obstruction=obstruction(rows[i-2][0],rows[i-1][0]),
                passing_obstruction=obstruction(rows[i-1][0],rows[i][0]))

if __name__=="__main__":
    assert pow(4,6046,36277)==8282 and pow(8282,2,36277)==27994 and pow(8282,3,36277)==1
    assert [q for q in range(36277,36293) if q%4==1 and prime(q)]==[36277]
    a=by_index()
    assert a==by_root()
    result=dict(numerator=N,denominator=D,prime_index=window(a,lambda row:True),
                residue_index=window(a,lambda row:row[1]%8 in (1,3)),
                large_residue_index=window(a,lambda row:row[1]>=1979 and row[1]%8 in (1,3)))
    assert [result[k]["maximum_at_least"] for k in ("prime_index","residue_index","large_residue_index")]==[36389,36389,36749]
    print(json.dumps(result,indent=2))
