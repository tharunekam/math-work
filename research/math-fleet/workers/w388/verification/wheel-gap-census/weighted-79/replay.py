"""Replay every integer bound. No solver / floating-point step is needed."""
import itertools, json, collections, math, hashlib
from pathlib import Path
D=Path(__file__).resolve().parent
P=[n for n in range(3,80,2) if all(n%d for d in range(2,math.isqrt(n)+1))]
def replay(bundle):
 stats=collections.Counter(); depths=[]; margins=[]; maxweight=0
 def walk(node,points,allowed,depth):
    nonlocal maxweight
    stats['nodes']+=1
    if isinstance(node,list):
        assert all(type(w) is int and w>=0 for w in node) and len(node)==len(points)
        total=sum(node);maxweight=max(maxweight,*node)
        capsum=0
        for p,rs in allowed.items():
            capsum+=max([sum(w for i,w in zip(points,node) if i%p==r) for r in rs] or [0])
        assert capsum<total
        stats['leaves']+=1; stats['positive_weights']+=sum(w>0 for w in node)
        depths.append(depth);margins.append(total-capsum);return
    assert set(node)=={'p','r','on','off'}
    p,r=node['p'],node['r'];assert p in allowed and r in allowed[p]
    walk(node['on'],[i for i in points if i%p!=r],{q:rs for q,rs in allowed.items() if q!=p},depth+1)
    walk(node['off'],points,{q:(rs-{r} if q==p else rs) for q,rs in allowed.items()},depth+1)
 cases=list(itertools.product(range(3),range(5),range(7)))
 assert set(bundle)=={''.join(map(str,ds)) for ds in cases}
 for ds in cases:
    pts=[i for i in range(1,101) if all(i%p!=r for p,r in zip(P,ds))]
    walk(bundle[''.join(map(str,ds))],pts,{p:set(range(p)) for p in P[3:]},0)
 stats.update(small_prime_assignments=len(cases),min_margin=min(margins),max_margin=max(margins),max_weight=maxweight,max_depth=max(depths))
 return dict(stats)
if __name__=='__main__':
    fname=D/'weights.json'
    if not fname.is_file():fname.write_text(json.dumps({p.stem:json.loads(p.read_text()) for p in sorted((D/'trees').glob('*.json'))},separators=(',',':'))+'\n')
    result=replay(json.loads(fname.read_bytes()));result['sha256']=hashlib.sha256(fname.read_bytes()).hexdigest()
    low=json.loads((D/'lower.json').read_text());rs=dict(low['residues']);assert list(rs)==[2]+P
    survivors=[i for i in range(201) if all(i%p!=r for p,r in rs.items())]
    assert survivors==[0,200];result.update(covered_consecutive=199,first_uncoverable=200)
    (D/'replay.json').write_text(json.dumps(result,indent=2)+'\n');print(result)
