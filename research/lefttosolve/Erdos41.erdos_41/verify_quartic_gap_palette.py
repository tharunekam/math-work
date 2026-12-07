"""Finite higher-order power-moment ledger with irreducible quartic atoms."""
from itertools import combinations_with_replacement, product
from pathlib import Path
import hashlib
import json


def rem(f,d,p):
    a=list(f)
    for n in range(len(a)-1,len(d)-2,-1):
        for j,c in enumerate(d[:-1]):
            a[n-len(d)+1+j]-=a[n]*c
    return tuple(x%p for x in a[:len(d)-1])


def quartics(p):
    divisors=[(c,1) for c in range(p)]
    divisors.extend((a,b,1) for a,b in product(range(p),repeat=2))
    return [c+(1,) for c in product(range(p),repeat=4)
            if all(any(rem(c+(1,),d,p)) for d in divisors)]


def rootsums(f,h,p):
    # f is monic, coefficients in ascending powers.
    c=tuple(reversed(f))
    s=[len(c)-1]
    for k in range(1,h+1):
        z=sum(c[i]*s[k-i] for i in range(1,min(k,len(c))))
        if k<len(c):
            z+=k*c[k]
        s.append(-z%p)
    return tuple(s[1:])


def sample(h,p,full):
    fs=quartics(p)
    vs=[rootsums(f,h,p) for f in fs]
    assert len(fs)==(p**4-p**2)//4 and len(set(vs))==len(fs)
    singles=[tuple(pow(x,j,p) for j in range(1,h+1)) for x in range(p)]
    count=0
    for s in range(h//4+1):
        for t in range(h-4*s+1):
            total=4*s+t
            seen=set()
            for ps in combinations_with_replacement(vs[:12],s):
                for xs in combinations_with_replacement(singles,t):
                    sig=tuple(sum(v[j] for v in ps+xs)%p for j in range(total))
                    assert sig not in seen
                    seen.add(sig)
            count+=len(seen)
    out=dict(h=h,p=p,irreducible_quartics=len(fs),mixed_atoms_compared=count)
    if not full:
        return out
    b=20*h*p
    H=2*p*b**(h-1)
    T=10*h*H
    U=10*h*T
    L=3*U
    def encode(v):
        return sum(x*b**(h-i-1) for i,x in enumerate(v))
    old=[0,1]
    row=old+[T+encode(v) for v in singles]
    rad=100*h*L
    ds=[]
    for i,v in enumerate(vs[:2]):
        d=U+encode(v)
        x=rad**(3*i+2)
        y=rad**(3*i+3)
        z=rad**(3*i+4)
        row.extend((y,y+x,z,z+x+d))
        ds.append((x,d))
    sums=[sum(t) for t in combinations_with_replacement(row,h)]
    assert len(sums)==len(set(sums))
    gaps={y-x for x in row for y in row if y>x}
    for x,d in ds:
        assert {e-x for e in gaps if -L<=e-x<=2*L}=={0,d}
    out.update(vertices=len(row),all_ordinary_sums=len(sums),gadget_displacements=[d for _,d in ds])
    return out


if __name__=='__main__':
    print(json.dumps(dict(sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                          examples=[sample(4,5,True),sample(5,7,True),sample(6,7,True),sample(8,11,False)]),indent=2))
