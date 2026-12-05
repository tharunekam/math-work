"""Independently check the new short exclusions from the two mandatory nine-point source sets."""
from collections import Counter
from importlib.util import spec_from_file_location, module_from_spec
from itertools import combinations
import json
from pathlib import Path
import argparse
import sys

sys.dont_write_bytecode = True
here=Path(__file__).resolve().parent
spec=spec_from_file_location('bare',here/'verify-bare-plane-relations.py')
bare=module_from_spec(spec);spec.loader.exec_module(bare)
add,sub,check=bare.add,bare.sub,bare.check


def load(path):
    return json.loads(path.read_bytes())


def known_closure(points,D):
    H=set(points);queue=list(points)
    for i,y in enumerate(queue):
        for x in queue[:i]:
            t=D.get(sub(x,y))
            if t is None:continue
            z=sub(t,add(x,y))
            if z not in H:H.add(z);queue.append(z)
    return H


def verify_one(record,D,nonshort,forbidden,source):
    q=record['direction'];table=dict(D)
    check(q not in nonshort and q not in table,'short premise already disproved')
    table[q]=table[sub(0,q)]=0
    proof=next((r for r in record['results'] if r.get('size')==28),None)
    check(proof is not None,'expected explicit obstruction')
    seed=source[proof['plane_index']]['unconditionally_coplanar_points']
    check(seed==proof['seed'],'wrong unconditional source set')
    H=set(seed);used=set();kinds=Counter()
    def nonlinear(X):
        check(len(set(X))==len(X)==3,'malformed common triple')
        t=bare.defect(X);directions=bare.differences(X)
        if any(u in table and table[u]!=t for u in directions):return
        if any((u,t) in forbidden for u in directions):
            used.add(('forbidden_line',t));return
        for u in directions:
            q=min(u,sub(0,u))
            if t==0 and q in nonshort:
                used.add(('nonshort',q));return
        raise ValueError('uncertified noncollinear triangle')
    for s in proof['steps']:
        op=s['type'];kinds[op]+=1
        if op=='join':
            H=bare.add_joins(H,[[*s['pair'],s['point']]],table)
        elif op=='glue':
            nonlinear(s['fragment_seed']);Y=known_closure(s['fragment_seed'],table)
            common=s['shared'];check(set(common)<=H&Y,'claimed common points are absent')
            if len(common)==3:nonlinear(common)
            else:check(len(set(common))==len(common)==4,'invalid equality witness')
            H.update(Y)
        else:raise ValueError('unrecognized operation')
    check(len(set(proof['endpoint']))==28 and set(proof['endpoint'])<=H,'insufficient points')
    return {'direction':q,'plane_index':proof['plane_index'],'independently_verified_points':len(H),
            'used_external_constraints':sorted(used),'counted_steps':dict(kinds)}


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--records',type=Path,default=here/'merged-unary-obstructions.json')
    args=p.parse_args()
    corpus=load(here/'direct-census.json');w=load(here/'bare-unconditional-merged-planes.json')
    bare.verify(corpus,w);D=bare.geometry(corpus['sample_record'])
    nonshort=set(corpus['excluded_short_directions'])|{1446,320}|{i['assumed_short'] for i in load(here/'physical-translated.json')['independent_verified_exclusions']}
    signs={(d,f['possible_line_sum']) for f in w['facts'] for d in f['required_signed_differences']}
    records=load(args.records)['records']
    positives=[]
    for item in records:
        if any('endpoint' in r for r in item['results']):
            positives.append(verify_one(item,D,nonshort,signs,w['facts']))
    check(len(positives)==3 and [c['direction'] for c in positives]==[123,409,1123],'unexpected positive exclusions')
    print(json.dumps(positives,sort_keys=True))


if __name__=='__main__':main()
