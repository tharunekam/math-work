"""Physical projective marked-output collisions at n=6p with varying type divisors."""
import json
from pathlib import Path
from itertools import product
from collections import defaultdict
from functools import reduce
from math import gcd


W={e:(2,e,e,1) for e in (1,-1)}
S=(0,-1,1,0)
T={e:(1,e,0,1) for e in (1,-1)}


def mult(x,y,n):
    a,b,c,d=x;e,f,g,h=y
    return ((a*e+b*g)%n,(a*f+b*h)%n,(c*e+d*g)%n,(c*f+d*h)%n)


def inv(x):
    a,b,c,d=x
    return (d,-b,-c,a)


def proj(x,n):
    z=tuple(a%n for a in x)
    return min(z,tuple(-a%n for a in z))


def group(p):
    for a,b,c in product(range(p),repeat=3):
        if a:
            yield (a,b,c,(1+b*c)*pow(a,-1,p)%p)
        elif -b*c%p==1:
            for d in range(p):
                yield (a,b,c,d)


def run(p,lines):
    n=6*p
    exc=set()
    for A in lines:
        for mark in [S,inv(S),T[1],T[-1]]:
            for B in [mult(mark,A,p),mult(A,mark,p)]:
                for u in range(1,p):
                    exc.add(proj(tuple(u*v for v in B),p))
    local=[(a,b,c,d) for a,b,c,d in product(range(6),repeat=4) if (a*d-b*c)%6==1]
    crt=lambda v,w:(v+6*((w-v)*pow(6,-1,p)%p))%n
    good={};counts=defaultdict(int)
    for x in group(p):
        tags=[]
        for e,f,v in product([1,-1],repeat=3):
            A=W[e];B=W[f] if v==1 else inv(W[f])
            if mult(x,A,p)==mult(B,x,p):tags.append((e,f,v))
        if not tags:
            continue
        for y in local:
            big=proj(tuple(crt(a,b) for a,b in zip(y,x)),n)
            if big in good:
                continue
            opts=[]
            for e,f,v in tags:
                b=W[f] if v==1 else inv(W[f])
                lhs=mult(big,W[e],n);rhs=mult(b,big,n)
                M=gcd(n,*(u-v for u,v in zip(lhs,rhs)))
                opts.append((M,e,f))
            M,e,f=max(opts)
            assert M%p==0
            good[big]=(e,f)
            counts[M//p]+=1
    outs=defaultdict(list)
    for x,(e,f) in good.items():
        for y in (mult(x,S,n),mult(x,T[-e],n),mult(T[f],x,n)):
            outs[proj(y,n)].append(x)
    bad={x for group in outs.values() if len(group)>1 for x in group}
    assert all(proj(x,p) in exc for x in bad)
    remaining={x for x in good if proj(x,p) not in exc}
    image={proj(y,n) for x in remaining for y in (mult(x,S,n),mult(x,T[-good[x][0]],n),mult(T[good[x][1]],x,n))}
    assert len(image)==3*len(remaining)
    return dict(n=n,type_sources=len(good),actual_source_divisors={str(k*p):v for k,v in sorted(counts.items())},
                colliding_sources=len(bad),nonexceptional_sources=len(remaining),distinct_marked_images=len(image))


if __name__=='__main__':
    lines=json.loads(Path(__file__).with_name('torus-types.json').read_bytes())['rational_output_lines']
    print(json.dumps([run(p,lines) for p in (17,19,23,29)],separators=(',',':')))
