"""Enumerate all possible individual internal two-maximum hosts over the twelve fixed Golay rays."""
import itertools,json
from collections import Counter
from pathlib import Path
from section_checks import C,MAX,LIGHT,SEC,geometric_rows
ROOT=Path(__file__).resolve().parent

def ordinary(q):return {v for pair in itertools.combinations(q,2) for v in SEC[pair]}
def cap(s):return not any(x in s or y in s for pair in itertools.combinations(s,2) for x,y in [SEC[pair]])

def choices():
    extra=sorted(map(int,json.loads((ROOT/'golay-support.json').read_bytes())['triple_partitions']));base=set(C);out=[]
    for a,b in itertools.combinations(C[:3],2):
        cand=[]
        for x,y in itertools.combinations([*C[3:],*extra],2):
            if not set(SEC[a,b])&set(SEC[x,y]):continue
            q=tuple(sorted((a,b,x,y)));known=base|{x,y}
            if not cap(known):continue
            occupied=ordinary(q);assert len(occupied)==9
            if any(occupied.intersection(SEC[h,k]) for h in MAX for k in known-{h} if h not in q or k not in q):continue
            cand.append(q)
        out.append(cand)
    return out
if __name__=='__main__':
    cs=choices();print([len(x) for x in cs],[Counter(len(set(q)-set(C)) for q in a)for a in cs]);(ROOT/'pair-host-options.json').write_text(json.dumps(cs,separators=(',',':'))+'\n')
