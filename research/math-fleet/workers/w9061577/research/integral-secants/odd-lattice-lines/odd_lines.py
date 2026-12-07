"""Filter rational projective secants for actual affine odd lattice points."""
import importlib.util
import itertools
import json
import math
from pathlib import Path
import sys

def residue(p):
    return sum((a % 2) << i for i, a in enumerate(p))

def odd_point_on_line(p, q):
    x,y,z,d = p
    a,b,c,e = q
    if not d:
        if not e:
            return False
        return odd_point_on_line(q,p)
    direction = (d*a-e*x, d*b-e*y, d*c-e*z)
    content=math.gcd(*direction)
    if not content:
        return False
    u,v,w=(a//content for a in direction)
    modulus=2*d
    X,Y,Z=d-x,d-y,d-z
    return (u*Y-v*X)%modulus==0 and (u*Z-w*X)%modulus==0 and (v*Z-w*Y)%modulus==0

def control():
    for seed in ((1,-3,7),(-5,9,21),(1,1,1)):
        for direction in ((1,2,-3),(3,3,2),(-7,0,12),(1,0,0)):
            for a,b in ((2,5),(3,9),(4,6),(7,11)):
                p=tuple(a*s+v for s,v in zip(seed,direction))+(a,)
                q=tuple(b*s-v for s,v in zip(seed,direction))+(b,)
                assert odd_point_on_line(p,q) and odd_point_on_line(q,p)
    assert not odd_point_on_line((0,0,0,1),(1,0,0,1))
    assert not odd_point_on_line((0,0,0,1),(1,1,0,1))
    assert odd_point_on_line((-3,6,2,1),(-313,-414,502,51))

def main():
    lib=Path(sys.argv[1]).resolve()
    spec=importlib.util.spec_from_file_location("secants",lib)
    m=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    control()
    pool=m.seed_data() | {(-519610,-359882,571748,1)}
    for width in (len(pool),384):
        generated,result=m.generate(pool,width)
        pool.update(generated)
    points=sorted(pool,key=lambda p:(p[3],max(map(abs,p)),p))[:int(sys.argv[2])]
    images=[[(q,residue(q)) for q in m.variants(p)] for p in points]
    masks=list(map(residue,points))
    pairs=projective=affine=0
    hits=set()
    for j,img in enumerate(images):
        for i in range(j+1):
            p,pm=points[i],masks[i]
            for q,qm in img:
                if p==q:
                    continue
                pairs+=1
                if pm!=qm and pm!=15 and qm!=15 and pm^qm!=15:
                    continue
                projective+=1
                if not odd_point_on_line(p,q):
                    continue
                affine+=1
                r=m.third(p,q,210768)
                if r and m.odd_integer(r):
                    assert m.equation(r,210768)==0
                    hits.add(m.orbit(r))
        if (j+1)%500==0 or j+1==len(points) or hits:
            print(json.dumps(dict(selected=j+1,available=len(points),pairs=pairs,
                residue_compatible=projective,odd_lattice_lines=affine,
                odd_witnesses=sorted(hits))),flush=True)
        if hits:
            break

if __name__=="__main__":
    main()
