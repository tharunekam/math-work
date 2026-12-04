"""Check density normalizations for all stored wheels and recompute selected shift masks explicitly."""
import csv,gzip,io,json
from functools import lru_cache
from pathlib import Path
import sys
from math import isqrt

@lru_cache(None)
def factors(m):
    qs=[]
    for p in range(2,128):
        if m%p==0:
            if any(p%k==0 for k in range(2,isqrt(p)+1)):raise ValueError('composite factor')
            qs.append(p);m//=p
            if m%p==0:raise ValueError('expected a squarefree search wheel')
    if m!=1:raise ValueError('unexpected prime')
    return tuple(qs)

def phi(m):
    k=m
    for p in factors(m):k=k//p*(p-1)
    return k

def counts(r,m,weights):
    qs=factors(m)
    live=[q for x,q in weights if all(x%p!=r%p for p in qs)]
    return len(live),sum(live)

def read_file(p):
    return gzip.decompress(p.read_bytes()) if p.suffix=='.gz' else p.read_bytes()

def verify(d):
    seed=json.loads(read_file(d/'starting-wheels.json.gz'))
    weights=[tuple(map(int,l.split())) for l in (d/'weights.tsv').read_text().splitlines()]
    assert weights==sorted(weights) and len({x for x,q in weights})==len(weights)
    for i,((r,m,raw),w,normalized) in enumerate(zip(seed['leaders'],seed['weighted_leaders'],seed['normalized_leaders_scaled'])):
        den=(m*1000000)//phi(m)
        assert normalized==w*den
        if i%67==0:assert counts(r,m,weights)==(raw,w)
    assert len(seed['leaders'])==len(seed['weighted_leaders'])==len(seed['normalized_leaders_scaled'])
    run=json.loads((d/'weighted-hi.jsonl').read_text().splitlines()[-1])
    terminal=csv.DictReader(io.StringIO(read_file(d/'terminal-wheels.tsv.gz').decode()),delimiter='\t')
    observed=[];total_nodes=0;raw_occurrences=0
    for i,rec in enumerate(terminal):
        r,m,tot,raw,w,norm_raw,norm_w,num=map(int,rec.values())
        assert phi(m)==tot
        den=(m*1000000)//tot
        assert raw*den==norm_raw and w*den==norm_w
        first=run['lo']+(r-run['lo'])%m
        assert max(0,(run['hi']-first)//m+1)==num
        contains=923076444540835%m==r
        if i%503==0 or contains:assert counts(r,m,weights)==(raw,w)
        if contains:observed.append([r,m,raw,w,norm_raw,norm_w])
        total_nodes+=1;raw_occurrences+=num
    assert total_nodes==run['terminal_progressions'] and raw_occurrences==run['raw_member_occurrences'] and observed
    return {'starting_wheels_normalizations_checked':len(seed['leaders']),'terminal_wheels_normalizations_checked':total_nodes,'terminal_multiplicity_rechecked':raw_occurrences,'distinct_integers_prime_checked':run['distinct_integers_prime_checked'],'independent_raw_and_weighted_mask_check':'every 67th starting wheel, every 503rd terminal wheel and every terminal wheel containing the three-shift candidate','three_shift_candidate':923076444540835,'terminal_classes_containing_candidate':observed}
if __name__=='__main__':print(json.dumps(verify(Path(sys.argv[1])),indent=2))
