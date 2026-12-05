"""Verify explicit containment in one Steiner plane using joins, periods and gluing."""
import argparse
from collections import Counter
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import sys

sys.dont_write_bytecode=True
def require(test, msg):
    if not test:
        raise ValueError(msg)


def add(x,y):
    return sum(n*((x//n+y//n)%3) for n in (1,3,9,27,81,243,729))


def minus(x,y):
    return add(x,add(y,y))


def reconstruct(catalogue):
    table={1:0,2:0}
    for indices in catalogue['specification']:
        points=[]
        for j,i in enumerate(indices):
            scalar=0
            for digit in catalogue['rows'][i]:scalar=3*scalar+digit
            points.append(3*scalar+(catalogue['phases'][i]+(j==2))%3)
        t=add(points[0],add(points[1],points[2]))
        for x,y in combinations(points,2):
            for delta in (minus(x,y),minus(y,x)):
                require(table.setdefault(delta,t)==t,'Contradictory rooted base')
    require(len(table)==218,'Unexpected model')
    return table


def verify(base, forbidden, certificate):
    hypothesis=certificate['assumed_short'];D=dict(base)
    if hypothesis is not None:
        require(hypothesis not in forbidden and hypothesis not in D,'Changed unary assumption')
        D[hypothesis]=D[minus(0,hypothesis)]=0
    proof=certificate['physical_contradiction']
    external=set();periods=set()
    def noncollinear(seed):
        require(len(seed)==len(set(seed))==3,'Malformed noncollinear triple')
        total=add(seed[0],add(seed[1],seed[2]))
        required=[minus(x,y) for x,y in combinations(seed,2)]
        if any(d in D and D[d]!=total for d in required):
            return
        rep=min(required[0],minus(0,required[0]))
        require(total==0 and rep in forbidden,'No previously proved noncollinearity')
        external.add(rep)
    def closure(seed):
        points=set(seed)
        while True:
            before=len(points)
            for x,y in combinations(sorted(points),2):
                difference=minus(x,y)
                if difference in D:points.add(minus(D[difference],add(x,y)))
            if len(points)==before:break
        return points
    noncollinear(proof['seed']);H=set(proof['seed']);tallies=Counter()
    for step in proof['steps']:
        op=step['type'];tallies[op]+=1
        if op=='join':
            x,y=step['pair'];z=step['point']
            require(x!=y and x in H and y in H and z not in H and D.get(minus(x,y))==add(x,add(y,z)),
                    'Invalid prescribed Steiner join')
            H.add(z)
        elif op=='period':
            tri=step['triple'];x,y,z=tri;r=step['direction'];dx=minus(x,y)
            require(set(tri)<=H and add(x,add(y,z))==0 and r==min(dx,minus(0,dx)),'Invalid affine triple')
            noncollinear(tri);periods.update((r,minus(0,r)))
        elif op=='translate':
            x,u,z=step['old'],step['shift'],step['point']
            require(x in H and u in periods and z==add(x,u) and z not in H,'Invalid period translation');H.add(z)
        elif op=='glue':
            seed=step['fragment_seed'];noncollinear(seed);fragment=closure(seed)
            subset=step['shared']
            require(len(set(subset))==len(subset) and set(subset)<=fragment&H,'Common witness is missing')
            if len(subset)==3:noncollinear(subset)
            else:require(len(subset)==4,'Incorrect shared cardinality')
            H.update(fragment)
        else:raise ValueError('Unrecognized geometric instruction')
    require(len(H)>=28 and len(set(proof['endpoint']))==28 and set(proof['endpoint'])<=H,
            'Twenty-eight distinct forced points were not verified')
    return {'assumed_short':hypothesis,'certified_points':len(H),'steps_by_type':dict(tallies),
            'imported_nonshort_labels':sorted(external)}


def main():
    root=Path(__file__).resolve().parent
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--corpus',type=Path,default=root/'direct-census.json')
    ap.add_argument('--physical',type=Path,default=root/'physical-translated.json')
    args=ap.parse_args();source=json.loads(args.corpus.read_bytes());evidence=json.loads(args.physical.read_bytes())
    require(source['sample']==evidence['sample']==323,'Different specimen')
    table=reconstruct(source['sample_record'])
    direct=set(source['excluded_short_directions'])
    physical={str(v['assumed_short']):v for v in evidence['independent_verified_exclusions']}
    require(set(physical)==set(evidence['certificates']) and len(physical)==14,'Missing physical proof')
    for d,row in sorted(evidence['certificates'].items()):
        record=physical[d]
        labels=set(record['imported_nonshort_labels'])
        require(labels<=direct,'Extra uncertified native premise')
        result=verify(table,labels,row)
        require(all(result[k]==record[k] for k in result),'Proof differs from archived receipt')
    print('Verified all 14 geometric rejections; the separate 320 proof is checked by stabilized-hulls.mjs.')


if __name__=='__main__':main()
