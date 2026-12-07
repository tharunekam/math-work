"""Authenticate all finite intersections and collapse both resulting nerves."""
from itertools import combinations, product
from collections import Counter
from fractions import Fraction
from pathlib import Path
import json

from verify_pentagon_class_floors import ADJ, SITE_BITS, SITES

HERE = Path(__file__).resolve().parent
OWNER = 668
PERM = (6,5,4,3,2,1,0,9,8,7,10,11)

def read(name):
    return json.loads((HERE/name).read_text())

def subsets(items):
    return [t for k in range(1,len(items)+1) for t in combinations(sorted(items),k)]

def reflect(mask):
    return sum(((mask >> j) & 1) << PERM[j] for j in SITE_BITS)

def verify_game(record, classes, allowed, tables):
    rows = {g for m in record['cores'] for g in classes[m]}
    caps = [(i,Fraction(s)) for i,s in record['capacity_mixture']]
    dual = [(g,Fraction(s)) for g,s in record['cell_mixture']]
    assert all(i in allowed and z > 0 for i,z in caps)
    assert all(g in rows and z > 0 for g,z in dual)
    assert sum(z for _,z in caps) == 1 == sum(z for _,z in dual)
    result = Fraction(record['floor'])
    assert min(sum(z * tables[g][i] for i,z in caps) for g in rows) == result
    assert max(sum(z * tables[g][i] for g,z in dual) for i in allowed) == result
    return result

def collapse(faces):
    faces = set(faces)
    steps = []
    while True:
        facets = [f for f in faces if not any(f < other for other in faces)]
        candidates = []
        for facet in facets:
            if len(facet) == 1:
                continue
            for vertex in facet:
                free = facet-{vertex}
                if all(other==facet or not free<=other for other in facets):
                    candidates.append((sorted(free),sorted(facet)))
        if not candidates:
            break
        low,high = min(candidates,key=lambda pair:(-len(pair[1]),pair))
        faces.remove(frozenset(low))
        faces.remove(frozenset(high))
        steps.append([low,high])
    assert all(len(f)==1 for f in faces)
    return steps,sorted(next(iter(f)) for f in faces)

def main():
    single = read('pentagon-census-envelope.json')
    joint = read('pentagon-core-nerve.json')
    edge = read('pentagon-core-gluing.json')
    local, seam = {},{}
    assert reflect(2)==32 and reflect(34)==34 and reflect(OWNER)==OWNER
    assert all(((ADJ[i]>>j)&1)==((ADJ[PERM[i]]>>PERM[j])&1) for i in SITE_BITS for j in SITE_BITS)
    assert ADJ[1] & 1<<5
    checks=0
    for flag in (2,34):
        source=read(f'sharp-joins-{flag}.json')
        assert tuple(source['sites']) == SITES
        rays=source['extremeRays']
        classes={r['mask']:r['cyclic_classes'] for r in single if r['flag']==flag and r['best_class_floor']=='1/5'}
        ids=set(range(len(rays)))
        masks={g for gs in classes.values() for g in gs}
        table={g:[Fraction(sum(v[i] for i in SITE_BITS if g>>i&1),sum(v)) for v in rays] for g in masks}
        rows=[r for r in joint if r['flag']==flag]
        assert {tuple(r['cores']) for r in rows} == set(subsets(classes))
        assert len(rows)==len(subsets(classes))
        local[flag]={tuple(r['cores']):verify_game(r,classes,ids,table) for r in rows}
        checks+=len(rows)*len(ids)
        if flag==2:
            local[32]={tuple(sorted(map(reflect,cores))):value for cores,value in local[2].items()}
            continue
        def guard(v,j):
            return sum((10*((OWNER>>i)&1) - 3 - 5*(((OWNER & ADJ[j])>>i)&1))*v[i] for i in SITE_BITS)
        assert all(guard(v,j)>=0 for v in rays for j in (1,5))
        for flags,ties in [((2,34),(5,)),((32,34),(1,)),((2,32,34),(1,5))]:
            allowed={i for i,v in enumerate(rays) if all(guard(v,j)==0 for j in ties)}
            block=[r for r in edge if tuple(r['flags'])==flags]
            assert sorted(tuple(r['cores'])for r in block)==sorted(subsets(classes))
            seam[flags]={tuple(r['cores']):verify_game(r,classes,allowed,table) for r in block}
            checks+=len(block)*len(allowed)
    by=[]
    for cutoff in [Fraction(19,115),Fraction(1,5)]:
        options=[[()]+[c for c,v in local[f].items() if v>=cutoff] for f in (2,32,34)]
        faces=set()
        for sets in product(*options):
            present=tuple(f for f,g in zip((2,32,34),sets) if g)
            if not present:continue
            union=tuple(sorted(set().union(*sets)))
            if len(present)>1:
                use=(2,32,34) if present==(2,32) else present
                if seam[use].get(union,0)<cutoff:continue
            faces.add(frozenset((f,m)for f,g in zip((2,32,34),sets) for m in g))
        assert all(frozenset(s)in faces for f in faces for s in subsets(f))
        by.append(faces)
    assert by[0]==by[1]
    faces=by[0];steps,points=collapse(faces)
    assert len(points)==3
    print(json.dumps({'single_flag_joint_optima':len(joint),'common_boundary_joint_optima':len(edge),
        'dual_original_ray_comparisons':checks,'nerve_face_counts':dict(sorted(Counter(len(f) for f in faces).items())),
        'elementary_collapses':len(steps),'three_remaining_points':points,'collapse_pairs':steps},indent=2))

if __name__=='__main__':
    main()
