"""Exclude every unrefined original capacity triangle by finite-field linear independence."""
import json,math
from fractions import Fraction
from pathlib import Path
from verify_deficient_cover import read,PINS
from verify_pentagon_class_floors import ADJ,SITES
from verify_lower_independence_slabs import clip_one
HERE=Path(__file__).resolve().parent

def original_polytope():
    n=len(SITES);ind=[g for g in range(1<<n) if all(not (g>>i&1) or not ADJ[i]&g for i in range(n))]
    maximal=[g for g in ind if not any(g!=h and g&h==g for h in ind)]
    rows=[tuple(int(i==j) for i in range(n)) for j in range(n)]
    vertices=rows[:]
    for g in sorted(maximal):
        cut=tuple(2-5*((g>>i)&1) for i in range(n))
        vertices=clip_one(vertices,rows,cut,n)
        rows.append(cut)
    assert len(vertices)==263
    return vertices

def project(v,b,p):
    i=next(i for i,x in enumerate(b) if x)
    return tuple((x*b[i]-v[i]*y)%p for x,y in zip(v,b))
def normalize(v,p):
    x=next((q for q in v if q),0)
    if not x:return ()
    return tuple(z*pow(x,-1,p)%p for z in v)

def verify(rec,old):
    flag=rec['flag'];p=rec['field_prime'];assert p==65521 and all(p%i for i in range(2,math.isqrt(p)+1))
    source=read(f'sharp-joins-{flag}.json',PINS[flag]);v=source['extremeRays'];a,b=[v[j] for j in rec['pair']]
    w=[x*sum(b)+y*sum(a) for x,y in zip(a,b)];d=math.gcd(*w);w=[x//d for x in w]
    assert w==rec['normalized_midpoint_numerators'] and min(w)>0 and sum(w)==rec['weight_total']
    mass=lambda m:sum(v for i,v in enumerate(w) if m>>i&1)
    independence=Fraction(mass(668),sum(w));assert independence==Fraction(rec['independence'])>Fraction(389,1000)
    cores=read('pentagon-census-envelope.json')
    assert all(any(115*mass(g)<19*sum(w) for g in r['cyclic_classes']) for r in cores if r['flag']==flag)
    images=[normalize(project(vertex,w,p),p) for vertex in old]
    assert all(images) and len(set(images))==len(images)
    for r,i in enumerate(images):
        projected=[normalize(project(j,i,p),p) for j in images[r+1:]]
        assert all(projected) and len(set(projected))==len(projected)
    # The three images in the quotient by w are independent for each distinct triple.
    # Thus the four original integral vectors are independent over Q and R.
    assert rec['unrefined_original_vertices']==len(old) and rec['unrefined_triples_excluded']==math.comb(len(old),3)
    return {'flag':flag,'pair':rec['pair'],'physical_all_positive':True,'independence':str(independence),
            'unrefined_triples_excluded':math.comb(len(old),3),'modulus':p}
if __name__=='__main__':
    old=original_polytope()
    print(json.dumps([verify(r,old) for r in json.loads((HERE/'new-price-midpoints.json').read_text())],indent=2))
