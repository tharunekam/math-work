"""Search for eight pairwise disjoint sections on four direction projections."""
from construct import point,coverage,orbit,TRIPLES
import argparse,itertools,json,random
from pathlib import Path

def solve(seed,budget):
    rng=random.Random(seed)
    infinity=(1,14,27,40,53,66)
    used=coverage(infinity)
    domains=[]
    for focus in range(4):
        for tri in TRIPLES:
            anchor=tuple(point(focus,x) for x in tri)
            options=[]
            outsiders=[g for g in range(5) if g!=focus]
            for groups in itertools.combinations_with_replacement(outsiders,3):
                if any(groups.count(g)>1 for g in range(4)): continue
                for xs in itertools.product(range(13),repeat=3):
                    pts=tuple(point(g,x) for g,x in zip(groups,xs))
                    if tuple(sorted(set(pts)))!=pts: continue
                    mask=coverage(anchor+pts)
                    if mask and not mask&used: options.append((mask,anchor+pts))
            rng.shuffle(options);domains.append(options)
    count=0
    def search(active,rows):
        nonlocal count
        if not active:return rows
        count+=1
        if count>budget:return None
        h=min(range(len(active)),key=lambda i:len(active[i]))
        rest=active[:h]+active[h+1:]
        for mask,row in active[h]:
            later=[[v for v in domain if not mask&v[0]] for domain in rest]
            if all(later):
                ans=search(later,rows+[row])
                if ans:return ans
                if count>budget:return None
        return None
    basis=search(domains,[infinity])
    print('nodes',count,'found',bool(basis),flush=True)
    if basis:
        out=Path(__file__).parent/'model-eight-planes'
        out.mkdir(exist_ok=True)
        sec=[]
        for g in range(4):
            pos=[point(g,x) for x in range(13)]
            sec.extend([pos,[-d for d in pos]])
        (out/'sections.json').write_text(json.dumps(sec)+'\n')
        (out/'bases.json').write_text(json.dumps(basis)+'\n')
        blocks=sorted(b for r in basis for b in orbit(r))
        (out/'directions.txt').write_text(''.join(' '.join(map(str,b))+'\n' for b in blocks))
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('seed',type=int);p.add_argument('budget',type=int)
    a=p.parse_args();solve(a.seed,a.budget)
