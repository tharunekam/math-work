"""Exact local two-digit compatibility for a pure input 7-grid and output 127^2 order-7 orbit."""
import hashlib
import json
from collections import Counter
from pathlib import Path
from prime_grid import prefixes,differences


def circular_key(values):
    return min(tuple(sorted((x-anchor)%100 for x in values)) for anchor in values)


def output_keys(alpha,ell,g,m):
    D=7*m
    residues=[(7*alpha*pow(g,j,m)+ell*j*m)%D for j in range(7)]
    floors_rems=[divmod(100*r,D) for r in residues]
    offsets={0}|{(-r)%D for _,r in floors_rems}
    return {circular_key([(d+(r+t>=D))%100 for d,r in floors_rems]) for t in offsets}


def run():
    Q=56598313;m=127**2
    g=pow(10,Q-1,m)
    assert g!=1 and pow(g,7,m)==1
    inputs={circular_key([differences(v) for v in prefixes(7,3,i)]) for i in range(1000)}
    visited=set()
    histogram=Counter()
    survivors=[]
    for alpha in range(1,m):
        if alpha%127==0:continue
        for ell in range(7):
            start=(alpha,ell)
            if start in visited:continue
            x,y=start
            first_bad=None
            count=0
            while (x,y) not in visited:
                visited.add((x,y))
                if first_bad is None and not inputs.intersection(output_keys(x,y,g,m)):first_bad=count
                x,y=10*x%m,10*y%7
                count+=1
            assert (x,y)==start and count==5334
            if first_bad is None:survivors.append(start)
            else:histogram[first_bad]+=1
    assert len(visited)==(m-127)*7
    return dict(input_denominator=7*Q,joint_largest_prime=Q,paired_shift=Q-1,output_127_generator=g,
                distinct_input_translation_classes=len(inputs),output_parameter_pairs=len(visited),
                rotation_orbits=len(visited)//5334,first_incompatibility_histogram=dict(histogram),
                survived_representatives=survivors,full_target_checked=False,
                source_sha256={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in
                               [Path(__file__),Path(__file__).with_name('prime_grid.py')]})


if __name__=='__main__':print(json.dumps(run(),indent=2))
