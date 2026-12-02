"""Reproducible synthetic benchmark, independently enumerated finite windows."""
from test_bounded import config,brute
from bounded_cover import search
from periodic_cover import Form
from collections import Counter
import random,json
rng=random.Random(72832);tot=Counter();best=None
for i in range(1000):
    f=Form(rng.choice([2,3,4,6,7,8,9,10,11]),rng.choice([2,3,4,6,7,8,9,10,11]),rng.choice([1,2,3]),rng.randrange(3),rng.randrange(3))
    ms=rng.choice([(2,3,5,7,11),(3,5,7,11,13),(4,5,7,9),(3,7,11,13),(2,3,11,17)])
    ds=tuple(m for m in ms if rng.randrange(4));sq=rng.choice([(),(2,),(2,3),(3,4)])
    allow={m:tuple(r for r in range(m) if rng.randrange(3)) for m in ms if rng.randrange(3)==0}
    low=rng.randrange(100,10000);high=low+rng.randrange(0,200)
    c=config(f,ms,ds,sq,allow);want=brute(c,low,high);a=search(c,low,high);b=search(c,low,high,optimized=False)
    assert a['status']==b['status']==('finite_certificate' if want else 'infeasible_in_window_and_family'),(c,low,high,a,b,want)
    if want:assert a['n'] in want and b['n'] in want
    tot['cases']+=1;tot['finite_certificates']+=bool(want);tot['baseline_nodes']+=b.get('nodes',0);tot['optimized_nodes']+=a.get('nodes',0);tot['forced_assignments']+=a.get('forced_assignments',0);tot['cardinality_prunes']+=a.get('pruned_cardinality',0)
    if best is None or b.get('nodes',0)-a.get('nodes',0)>best[0]:best=(b.get('nodes',0)-a.get('nodes',0),c,low,high,{k:v for k,v in a.items() if k!='finite'},{k:v for k,v in b.items() if k!='finite'})
print(json.dumps({'totals':dict(tot),'best':best},indent=2,sort_keys=True))
