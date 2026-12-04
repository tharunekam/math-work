"""All nonsparse connected order-eight simplex boundary minors, using seven-row seeds."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import hashlib
import json
import simplex_minors_prerequisite as sm

here=Path(__file__).parent
def bits(m):
    while m:
        b=m & -m
        yield b
        m^=b

def last_rows(rows):
    ground=0
    for a in rows:ground|=a
    # The first new vertex represents every label outside the current ground.
    available=ground | (1<<ground.bit_length())
    seen=set(rows)
    for a,b in combinations(rows,2):
        ab=a & ~b;ba=b & ~a; common=a&b
        if ab.bit_count()==2:
            possible=(common|x|y for x in bits(ab) for y in bits(ba))
        elif ab.bit_count()==1:
            possible=(common|x for x in bits(available & ~(a|b)))
        else:
            continue
        for row in possible:
            if row not in seen:
                seen.add(row);yield row

def viable(rows):
    k=len(rows)
    cols=set()
    for a,b in combinations(rows,2):
        if (a^b).bit_count()==2:cols.add(a|b)
    return len(cols)>=k and all(sum(a & ~b == 0 for b in cols)>=2 for a in rows)

def patterns(rows):
    union=0
    for a in rows:union|=a
    ps=sorted(sum(1<<i for i,a in enumerate(rows) if a&b) for b in bits(union))
    return tuple(x for x in ps if x != (1<<len(rows))-1)

def generate_seeds(order):
    families={()}
    for k in range(2,order+1):
        children={child for prev in families for child in sm.extensions(k-1,prev)}
        families={sm.canonical(k,child) for child in children}
        print('connected seeds',k,len(families),flush=True)
    return families

if __name__=='__main__':
    families=generate_seeds(7)
    viable_raw=set()
    tried=0
    for f in families:
        rows=sm.facets(f,7)
        for t in last_rows(rows):
            tried+=1
            extend=rows+[t]
            if viable(extend):viable_raw.add(patterns(extend))
    print('last rows',tried,'viable before canonical',len(viable_raw),flush=True)
    candidates={sm.canonical(8,p) for p in viable_raw}
    print('viable row isotypes',len(candidates),flush=True)
    result=sm.census(8,sorted(candidates))
    result['connected_seed_count']=len(families)
    result['last_rows_checked_before_pruning']=tried
    result['prerequisite_sha256']=hashlib.sha256((here/'simplex_minors_prerequisite.py').read_bytes()).hexdigest()
    result['extension_sha256']=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    (here/'order-eight-receipt.json').write_text(json.dumps(result,indent=2)+'\n')
    print('nonsparse',result['nonsparse_submatrices'],'histogram',result['det_histogram'],flush=True)
