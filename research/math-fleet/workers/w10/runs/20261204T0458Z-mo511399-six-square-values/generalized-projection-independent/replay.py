"""Replay the earlier independent arithmetic, supplying only generalized coefficients and seed controls."""
from pathlib import Path
from math import prod,isqrt
from unittest.mock import patch
from hashlib import sha256
import gzip,json,sys
here=Path(__file__).resolve().parent;root=here.parent;check=root/'checkpoint-generalized-four'
sys.path.insert(0,str(root/'pell-projection-independent'))
import audit as base
def sha(p):return sha256(p.read_bytes()).hexdigest()
def read(p):return json.loads(gzip.decompress(p.read_bytes()) if p.suffix=='.gz' else p.read_bytes())
def support(r):
    b,c,t=r['b'],r['c'],r['t'];d=r['fully_factored']
    assert 1<b<c and c-1==b*(t+1)
    numbers=dict(b=b,t1=t+1,c_minus_b=c-b,L=b-1)
    assert d.keys()==numbers.keys()
    primes=set()
    for label,fac in d.items():
        assert all(type(e)==int and e>0 and base.prime(int(p)) for p,e in fac.items())
        assert prod(int(p)**e for p,e in fac.items())==numbers[label]
        primes.update(map(int,fac))
    for diff in (b-1,c-1,c-b):
        for p in primes:
            while diff%p==0:diff//=p
        assert diff==1
    assert all(c%p==0 and base.prime(p) for p in r['certified_c_divisors'])
    return sorted(primes)
def witnesses(r,rec):
    assert int(rec['upper_bound'])==10**120
    b,c=r['b'],r['c'];a=r['seed_xs']
    assert r['index']==rec['index'] and r['t']==rec['t'] and rec['abc']==[1,b,c]
    assert len(a)==len(set(a))==4 and min(a)>0 and set(a)==set(rec['all_x'])
    for x in a:
        n=(x+1)*(b*x+1)*(c*x+1)
        assert isqrt(n)**2==n

def verify():
    prior=root/'pell-projection-independent'/'SHA256SUMS'
    assert sha(prior)=='46d8aaf11365ed973d8cb766374c2a0b7c89fba7cc58ecadcec538aa74d31807'
    manifest=check/'SHA256SUMS';d=check/'generalized-four-CF'
    assert sha(manifest)=='310445d2454061010b9a6c179c9b2f7ca6c595d2070151e74201bcf5b07323f9'
    for m in (manifest,prior):
        for line in m.read_text().splitlines():
            h,name=line.split(maxsplit=1);assert sha(m.parent/name)==h
    projects=read(d/'projected.json.gz');cf=read(d/'all-results.json.gz')
    source=list((check/'elliptic-search'/'family60-distinct-input.tsv').read_text().splitlines())
    cases={r['index']:r for r in cf};assert len(cases)==len(cf)==198
    indices={r['index'] for r in projects};assert len(source)==200 and indices==set(range(1,201))-{5,6}==set(cases)
    triples=set();total={};worst=0
    with patch.object(base,'permitted_places',support),patch.object(base,'verify_bound_and_controls',witnesses):
        for r in projects:
            i=r['index'];rec=cases[i];assert r['status']=='projected' and rec['status']=='complete'
            a,b,c,ct,*xs=map(int,source[i-1].split());assert (a,b,c,xs)==(1,r['b'],r['c'],r['seed_xs']) and ct==len(xs)
            assert (a,b,c) not in triples;triples.add((a,b,c))
            loc=base.project(r);P=base.audit_cf(r,rec);worst=max(worst,P['independent_stream_count'])
            assert sum(q[2] for q in rec['classes'])==rec['convergent_terms'] and sum(q[3] for q in rec['classes'])==rec['pell_solutions']
            assert r['estimated_streams']==P['independent_stream_count']<=100000
            measures=dict(raw_k_count=loc['raw'],after_projection=loc['possible'],after_local=P['classes_after_local'],convergent_streams=P['independent_stream_count'],local_place_images=loc['places'],local_point_witnesses=loc['local_point_witnesses'],positive_square_roots=P['witnesses'],convergent_terms=rec['convergent_terms'],pell_solutions=rec['pell_solutions'])
            for k,v in measures.items():total[k]=total.get(k,0)+v
    summary=read(d/'summary.json');assert total['convergent_streams']<=summary['aggregate_stream_cap']
    assert {(k,total[k]) for k in summary['totals']}==set(summary['totals'].items()) and worst==summary['maximum_single_model_convergent_streams']
    controls=read(d/'direct-controls.json')
    assert [z['index'] for z in controls]==[1,7,14]
    for z in controls:assert z['abc']==cases[z['index']]['abc'] and z['all_x']==cases[z['index']]['all_x'] and int(z['upper_bound'])==10**120
    return dict(reference_manifest=sha(manifest),independent_arithmetic_manifest=sha(prior),curves=len(cases),unique_recursive_primes=base.prime.cache_info().currsize,totals=total,largest_stream_count=worst,original_x_bound=str(10**120),unprojected_controls=[1,7,14],scope='Local spaces, prime witnesses, per-class stream counts, four positive inputs per curve, and cutoff were replayed. Convergent term counts and visited Pell-pair counts were cross-summed from the original run, not independently recomputed.')
if __name__=='__main__':
    out=verify();(here/'replay.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out['totals']))
