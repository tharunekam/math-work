"""Exhaust all 364 projective axes in the rank-six Golay hyperplane and check the 24 cut identities."""
import itertools,json
from collections import Counter
from pathlib import Path
ROOT=Path(__file__).resolve().parent
S=json.load(open(ROOT/'golay-support.json'))['projective_ray_numbers']
def vec(x):return tuple(x//3**j%3 for j in range(6))
def enc(v):return sum((u%3)*3**i for i,u in enumerate(v))
def minus(x):return enc([-d for d in vec(x)])
def canon(x):return min(x,minus(x))
def dot(a,b):return sum(i*j for i,j in zip(vec(a),vec(b)))%3
def combine(a,b,s=1):return enc([v+s*w for v,w in zip(vec(a),vec(b))])
def main():
    directions=[x for x in range(1,729)if canon(x)==x]
    F=[x for x in directions if all(dot(x,y)for y in S)]
    had=[[1 if dot(a,b)==1 else -1 for b in S]for a in F]
    assert len(had)==12 and all(sum(u*v for u,v in zip(a,b))==(12 if i==j else 0)for i,a in enumerate(had)for j,b in enumerate(had))
    secants={canon(combine(i,j,sg))for i,j in itertools.combinations(S,2)for sg in (1,-1)}
    counts=Counter()
    for x in directions:
        z=sum(not dot(f,x)for f in F);expect=0 if x in S else 6 if x in secants else 3;assert z==expect;counts[z]+=1
    assert counts=={0:12,3:220,6:132}
    holes=[]
    for i,c in enumerate(json.load(open(ROOT/'two-medium-quotient.json'))['cases']):
        if not c['one_compatible_layout']:continue
        h=0
        for x in c['holes']:h=combine(h,x)
        holes.append([i,c['orbit_size'],h])
    assert [i for i,m,h in holes if not h]==[6]
    return {'normals_missing_all_twelve_originals':F,'hadamard_signs':had,'number_of_annihilating_normals_by_projective_point_type':sorted(counts.items()),'surviving_hole_orbit_size_and_sum':holes}
if __name__=='__main__':
    out=main();(ROOT/'dual-golay-sections.json').write_text(json.dumps(out,separators=(',',':'))+'\n');print(out['number_of_annihilating_normals_by_projective_point_type'])
