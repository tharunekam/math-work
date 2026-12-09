"""Check additive moment obstructions and find a few charge-compatible motif seeds, not a cap."""
import json
from itertools import combinations, product
from pathlib import Path
from fractions import Fraction
from physical_reductions import acyclic
from port_filter import fixed,fronts
ROOT=Path(__file__).resolve().parent
def moments(es):
    return tuple(sum(b**k-a**k for a,b in es) for k in (1,2))
def tile(p,k,reverse=False):
    return [(p-j*k,p+j*k) if not reverse else (p+j*k,p-j*k) for j in (1,-2,-3,-6)]
def run():
    cores=[[(a,b) for a,b in fixed(0) if isinstance(a,int) and isinstance(b,int)]]+[d['hh'] for d in json.loads((ROOT/'eight-corrections.json').read_bytes())]
    bridges=[(a,b) for a,b in fixed(0) if not isinstance(a,int) or not isinstance(b,int)]
    coeff=[]
    for hh in cores:
        es=bridges+list(hh)
        u=[a for a,b in es if isinstance(a,int)];v=[b for a,b in es if isinstance(b,int)]
        x=sum(u)-sum(v);y=sum(a*a for a in u)-sum(b*b for b in v)
        coeff.append({'x':x,'y':y,'obstruction_if_zero_mod7_displacement':(y-x*x-20*x+532)%7})
    assert [r['obstruction_if_zero_mod7_displacement'] for r in coeff]==[4,4,4,1,0,4,0]
    small=[]
    for ds in product((-1,0,1),repeat=11):
        if not any(ds):continue
        # 27720 is the LCM of 1 through 11.
        if sum(n*(27720//k) for k,n in enumerate(ds,1))==0:
            small.append([k*n for k,n in enumerate(ds,1) if n])
    assert len(small)==4
    trials=[]
    for c in (70,90,150):
        sl,front=fronts(c);core=fixed(0);o=sl[0]-{a for a,b in core}-{10};i=sl[1]-{b for a,b in core}
        target=(sum(i)-sum(o),sum(x*x for x in i)-sum(x*x for x in o))
        assert target==(56-c,-c*c+26*c+1124)
        row=next(x['seed_only'] for x in json.loads((ROOT/'physical-reductions.json').read_bytes())['original_core_direct_examples'] if x['C']==c)
        q=list(map(tuple,row['quartet']));T=list(map(tuple,row['integer_midpoint_primitive_rows'][0][1]))
        used=q+T;actual=list(front.items())+core+[(10,('e',0)),(('e',4),('s',4))]+used
        for a,b in used:o.remove(a);i.remove(b)
        moment=moments(used);pending=tuple(a-b for a,b in zip(target,moment))
        N=len(o);n4=next(t for t in range(1,4) if (N-4*t)%3==0)
        ts=[]
        for scale in (1,2,3):
            for p in range(6*scale,c+10-6*scale):
                for rev in [False,True]:
                    tile_es=tile(p,scale,rev)
                    if not all(a in o and b in i for a,b in tile_es):continue
                    if not acyclic(actual+tile_es):continue
                    m=moments(tile_es);ts.append((p,scale,rev,tile_es,m))
        witness=None
        for combo in combinations(ts,n4):
            if (sum(x[4][0] for x in combo)-pending[0])%14 or (sum(x[4][1] for x in combo)-pending[1])%28:continue
            new=sum((x[3] for x in combo),[])
            if not acyclic(actual+new):continue
            witness=[{'p':p,'scale':k,'reverse':r,'edges':es} for p,k,r,es,_ in combo];break
        trials.append({'C':c,'target_moments':target,'quartet_and_basic':used,'remaining_after_7_seed_arcs':N,'needed_unit_tiles_mod3':n4%3,'q_tile_seed':witness})
    return dict(coefficient_rows=coeff,all_signed_neutral_relations_with_distinct_abs_k_le_11=small,partial_controls=trials)
if __name__=='__main__':print(json.dumps(run(),sort_keys=True))
