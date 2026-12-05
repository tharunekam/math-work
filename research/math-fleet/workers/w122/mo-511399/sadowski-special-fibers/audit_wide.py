"""Replay the published all-height blocks, check independent ranks and identify unfinished curves."""
import argparse, base64, collections, concurrent.futures, gzip, json, hashlib
from itertools import combinations
from pathlib import Path
from math import prod
from urllib.request import urlopen
from sympy import factorint
from independent_wide import independence
from stream_wide import data_index
from certify_prescribed import lower_rank
from wide_proof import proof
from norm_cover import verified_norm_cover

parser=argparse.ArgumentParser();parser.add_argument('revision');parser.add_argument('end',type=int);parser.add_argument('--full',action='store_true');parser.add_argument('--offline',type=Path);args=parser.parse_args()
assert 0<args.end<=16032 and (args.end%400==0 or args.end==16032)
base=Path(__file__).resolve().parent
root='research/math-fleet/workers/w122/mo-511399/sadowski-special-fibers/wide-global/'
url='https://raw.githubusercontent.com/tharunekam/math-work/'+args.revision+'/'+root
models=data_index()

def decode(shard,begin):
    fn=f'shard-{shard}-from-{begin:04d}.json.gz.b64'
    d=(args.offline/fn).read_bytes() if args.offline else urlopen(url+fn,timeout=40).read()
    digest=hashlib.sha256(base64.b64decode(d.strip(),validate=True)).hexdigest()
    rs=json.loads(gzip.decompress(base64.b64decode(d)));assert [i for i,r,p in rs]==list(range(shard+8*begin,min(args.end,shard+8*(begin+50)),8))
    return fn,digest,rs

tasks=[(s,j) for j in range(0,(args.end+7)//8,50) for s in range(8)];records={};digests={}
with concurrent.futures.ThreadPoolExecutor(6) as ex:
    for fn,digest,rs in ex.map(lambda pair:decode(*pair),tasks):
        digests[fn]=digest
        for i,r,p in rs:
            assert i not in records and models[i]['abc']==r['abc'];records[i]=(r,p)
assert set(records)==set(range(args.end))
complete=[];special=[];effective=[];holes=[];norms=0;hist=collections.Counter();ranks=collections.Counter()
for i,(r,p) in sorted(records.items()):
    if not p or 'marks' not in p:
        holes.append([i,r['abc'],r.get('lower'),r.get('upper'),len(r.get('reduced',[])),p]);continue
    abc=r['abc']
    if p.get('method') == 'effective-pell-orbits':
        assert p == verified_norm_cover(i, tuple(abc))
        assert set(map(tuple,models[i]['marks'])) <= set(map(tuple,p['marks']))
        effective.append(i)
        hist[len(p['marks'])] += 1
        complete.append(i)
        continue
    rank=p['rank'];a,b,c=abc;roots=[a*b,a*c,b*c];assert rank==r['lower']==r['upper']==len(r['reduced']) and 0<a<b<c
    fac=sorted(factorint(16*prod((x-y)**2 for x,y in combinations(roots,2))).items());k,words=lower_rank(abc,r['reduced'],fac);assert k==p['kummer']
    if k!=rank:
        extra=independence(abc,r['reduced'],[-1]+[q for q,e in fac]);assert extra['free_rank']==rank;special.append([i,abc,extra]);
    if args.full:assert json.loads(json.dumps(proof(r),default=int))==p
    marks=p['marks'];assert marks==sorted(marks) and len(marks)==len(set(x for x,y in marks))
    assert all(x>0 and y>0 and y*y==prod(1+x*z for z in abc) for x,y in marks)
    assert set(map(tuple,models[i]['marks']))<=set(map(tuple,marks));assert p['cuts'][1]<p['cuts'][0] and p['scale'][1]<p['scale'][0]
    hist[len(marks)]+=1;ranks[rank]+=1;norms+=p['norms'];complete.append(i)
print(json.dumps(dict(revision=args.revision,index_range=[0,args.end],completed=len(complete),mark_counts=hist,rank_counts=ranks,norm_candidates=norms,highest_rank=max(ranks),supplemental_torsion=special,effective_norm_rows=effective,unfinished=holes,packet_hashes=digests),separators=(',',':')))
