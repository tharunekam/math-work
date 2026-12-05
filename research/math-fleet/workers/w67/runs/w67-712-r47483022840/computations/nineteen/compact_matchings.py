"""Construct short covers by heavy perfect matchings on each order-18 seed."""
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import argparse,json

def compact(row):
    edges=list(combinations(range(18),2))
    edge_id={e:i for i,e in enumerate(edges)}
    old=int(row['old_mask'])
    triples=[t for i,t in enumerate(combinations(range(18),3)) if (old>>i)&1]
    if len(triples)!=486 or any(sum(i in t for t in triples)!=81 for i in range(18)):raise ValueError('nonregular seed')
    heavy={e for e in edges if sum(e[0] in t and e[1] in t for t in triples)>=11}
    if {edge_id[e] for e in heavy}!={w['edge_index'] for w in row['matching_witnesses']}:raise ValueError('archived heavy set mismatch')
    used=set(); result=[]
    while len(used)<64:
        @lru_cache(None)
        def best(mask):
            if not mask:return (0,())
            i=(mask&-mask).bit_length()-1
            choice=(-1000,())
            for j in range(i+1,18):
                if not mask>>j&1 or (i,j) not in heavy:continue
                n,rest=best(mask^(1<<i)^(1<<j))
                if n<0:continue
                score=(n+int((i,j) not in used),((i,j),)+rest)
                if score>choice:choice=score
            return choice
        gain,matching=best(2**18-1)
        if gain<=0 or sorted(v for e in matching for v in e)!=list(range(18)):raise ValueError('no improving perfect matching')
        used.update(matching);result.append(matching);best.cache_clear()
    return {'seed':row['row'],'old':row['old_mask'],'matched_edges':len(used),'matchings':result}

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('input',type=Path);a=ap.parse_args()
    print(json.dumps([compact(r) for r in json.loads(a.input.read_text())['rows']],separators=(',',':')))
