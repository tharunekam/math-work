"""Find compatible cyclic orbits realizing five disjoint projected STS(13)s."""
import argparse
from itertools import combinations, product
from pathlib import Path
import json, random, sys

TRIPLES = [(0,1,4),(0,2,7)]
def shifted(d,s):
    return 66 if d==66 else 1+13*((d-1)//13)+((d-1)%13+s)%13
def point(g,x):
    return 1+13*g+x
def coverage(row):
    keys=[]
    for a,b in combinations(row,2):
        if a>b: a,b=b,a
        g,x=divmod(a-1,13)
        if b==66: k=5*5*13+g
        else:
            h,y=divmod(b-1,13)
            if g==h: t=min((x-y)%13,(y-x)%13)
            else: t=(y-x)%13
            k=(5*g+h)*13+t
        keys.append(k)
    return sum(1<<k for k in keys) if len(set(keys))==15 else 0

def orbit(row):
    return [sorted(shifted(d,s) for d in row) for s in range(13)]
def candidates(focus, kind, other, second):
    first=tuple(point(focus,x) for x in TRIPLES[kind])
    if other is not None:
        for s in range(13):
            yield first+tuple(point(other,(x+s)%13) for x in TRIPLES[second])
    else:
        for gs in combinations([g for g in range(5) if g!=focus],3):
            for xs in product(range(13),repeat=3):
                yield first+tuple(point(g,x) for g,x in zip(gs,xs))

def build(n,seed,limit):
    # A cycle of paired secants uses one signed section in each incident group.
    # For the eight-section case a single paired orbit serves two groups.
    if n==8: edges=[(0,0,1,1)]
    else:
        active=10-n
        edges=[(k,0,(k+1)%active,1) for k in range(active)]
    used={(g,k) for i,a,j,b in edges for g,k in [(i,a),(j,b)]}
    specs=edges+[(i,k,None,None) for i in range(5) for k in range(2) if (i,k) not in used]
    infinity=tuple(point(g,0) for g in range(5))+(66,)
    fixed=coverage(infinity)
    rng=random.Random(seed)
    options=[]
    for spec in specs:
        ls=[(mask,row) for row in candidates(*spec) if (mask:=coverage(row)) and not (mask&fixed)]
        rng.shuffle(ls);options.append(ls)
    count=0
    def descend(chosen,remaining):
        nonlocal count
        if not remaining: return chosen
        count+=1
        if count>limit: raise TimeoutError
        first=min(range(len(remaining)),key=lambda j:len(remaining[j]))
        if not remaining[first]: return None
        others=remaining[:first]+remaining[first+1:]
        for mask,row in remaining[first]:
            left=[[z for z in group if not z[0]&mask] for group in others]
            if all(left):
                result=descend(chosen+[row],left)
                if result: return result
        return None
    roots=descend([infinity],options)
    assert roots
    out=Path(__file__).parent/f'model{n}'
    out.mkdir(exist_ok=True)
    bases=[list(r) for r in roots]
    blocks=sorted(b for row in bases for b in orbit(row))
    (out/'bases.json').write_text(json.dumps(bases)+'\n')
    (out/'directions.txt').write_text(''.join(' '.join(map(str,b))+'\n' for b in blocks))
    singles={i for a,k,b,l in edges for i in [a,b]}
    sections=[]
    for i in range(5):
        sec=[point(i,x) for x in range(13)]
        sections.append(sec)
        if i not in singles: sections.append([-v for v in sec])
    assert len(sections)==n
    (out/'sections.json').write_text(json.dumps(sections)+'\n')
    print(n,len(blocks),count,flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('sections',type=int,choices=[5,6,7,8]);p.add_argument('--seed',type=int,default=22)
    p.add_argument('--nodes',type=int,default=20000)
    a=p.parse_args();build(a.sections,a.seed,a.nodes)
