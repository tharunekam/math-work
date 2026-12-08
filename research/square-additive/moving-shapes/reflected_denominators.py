"""Enumerate every reflected triangle when the common root denominator divides H."""
import hashlib
import json
from math import isqrt,prod


def multiply(z,w):
    x,y=z;a,b=w
    return (x*a-y*b,x*b+y*a)


def power(z,n):
    out=(1,0)
    while n:
        if n%2:out=multiply(out,z)
        z=multiply(z,z);n//=2
    return out


def offsets(factors):
    points=[(1,0)]
    H=prod(p**e for p,e in factors)
    for p,e in factors:
        assert p%4==1 and all(p%d for d in range(2,isqrt(p)+1))
        a=next(x for x in range(1,isqrt(p)+1) if isqrt(p-x*x)**2==p-x*x)
        b=isqrt(p-a*a)
        local=[]
        for k in range(-e,e+1):
            x,y=power((a,b if k>=0 else -b),2*abs(k))
            scale=p**(e-abs(k))
            local.append((x*scale,y*scale))
        points=[multiply(z,w) for z in points for w in local]
    values=set()
    for x,y in points:
        assert x*x+y*y==H*H
        f=abs(2*x*y)
        assert isqrt(H*H-f)**2==H*H-f and isqrt(H*H+f)**2==H*H+f
        if f:values.add(f)
    assert len(values)==(prod(2*e+1 for _,e in factors)-1)//2
    return H,sorted(values)


def triangles(values):
    result=[]
    tests=0
    for k,c in enumerate(values):
        i,j=0,k-1
        while i<=j:
            tests+=1
            s=values[i]+values[j]
            if s==c:
                result.append([values[i],values[j],c])
            if s<=c:i+=1
            if s>=c:j-=1
    return result,tests


def main():
    cases=[[(5,17),(13,1)],
           [(5,4),(13,3),(17,3),(29,2)],
           [(p,2) for p in (5,13,17,29,37)],
           [(p,1) for p in (5,13,17,29,37,41,53,61,73,89)]]
    records=[]
    for factors in cases:
        H,values=offsets(factors)
        hits,tests=triangles(values)
        digest=hashlib.sha256(('\n'.join(map(str,values))+'\n').encode()).hexdigest()
        records.append({'factorization':factors,'common_root_denominator_divides':H,
                        'positive_offsets':len(values),'sorted_offset_hash':digest,
                        'two_pointer_steps':tests,'all_offset_sum_triples':hits})
    print(json.dumps(records,indent=2))

if __name__=='__main__':
    main()
