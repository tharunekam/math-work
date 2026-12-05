"""Follow the derived reciprocal rows, retaining and labelling known coverage."""
from collections import defaultdict
from pathlib import Path
from math import gcd,isqrt,prod
import gzip,json,sys
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'signature/prerequisites'))
from follow import search
def main():
    p=Path(__file__).resolve().parent
    old={}
    for l in gzip.decompress((base/'signature/coeff-24000-anchors-12/pell-100.jsonl.gz').read_bytes()).splitlines():
        r=json.loads(l);abc=tuple(r['abc'])
        if r['status']=='completed':old[abc]=r
    prior={tuple(r['abc']) for r in json.loads((base/'chebyshev/prior-models.json').read_bytes())['models']}
    other={}
    for l in (p.parent/'branch-replacement/transposed-through-1e150.jsonl').read_bytes().splitlines():
        z=json.loads(l)
        other[tuple(map(int,z['A']))]=[int(x) for x,_ in z['marks']]
    fresh=defaultdict(set)
    for r in json.loads((p/'two-branches.json').read_bytes())['dual']:
        g=gcd(*r['abc']);aa=tuple(a//g for a in r['abc']);fresh[aa].update(g*x for x in r['xs'])
    for abc,xs in sorted(fresh.items()):
        if abc in old: r=dict(status='exact_priorsig_100',marks=old[abc]['marks'])
        elif abc in other: r=dict(status='exact_priorlocal_150',marks=other[abc])
        elif abc in prior: r=dict(status='prior210_seed_skip',marks=[])
        else:
            rr=search(abc,10**100,8000);r=dict(rr)
            if r['status']=='completed':r['marks']=[x for x,y in r['marks']]
        if r['status'].startswith('exact') or r['status']=='completed':
            assert xs.issubset(r['marks'])
            for x in r['marks']:
                n=prod(1+c*x for c in abc);assert isqrt(n)**2==n
        print(json.dumps(dict(r,abc=abc,seed=sorted(xs)),separators=(',',':')),flush=True)
if __name__=='__main__':main()
