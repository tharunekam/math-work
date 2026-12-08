"""Recompute every signed-support coverage decision in the 71-table catalogue."""
import argparse,gzip,hashlib,json
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
from cycle_ratios import qroot

def signature(order):
    a,b,c,d=order
    return tuple(sorted((tuple(sorted((a,d))),tuple(sorted((b,c))))))

def supports():
    edges=list(combinations(range(5),2))
    splits=[(e,f) for e,f in combinations(edges,2) if set(e).isdisjoint(f)]
    out=[]
    for rest in combinations(range(1,16),4):
        S=(0,*rest)
        words=[0]+[sum(((s>>j)&1)<<i for i,s in enumerate(S)) for j in range(4)]
        gaps={e:words[e[0]]^words[e[1]] for e in edges}
        dep=len(set(words))<5 or len(set(gaps.values()))<10
        ok=0
        for i,(e,f) in enumerate(splits):
            q={((gaps[e]>>j)&1,(gaps[f]>>j)&1) for j in range(5)}
            if len(q)<4:ok|=1<<i
        assert ok
        out.append((dep,ok))
    return splits,out

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--seeds',type=Path,required=True)
    ap.add_argument('--first',type=Path,required=True);ap.add_argument('--second-table',type=Path,required=True)
    ap.add_argument('--remaining',type=Path,required=True);ap.add_argument('--plans',nargs='+',type=Path,required=True)
    ap.add_argument('--output',type=Path,required=True)
    a=ap.parse_args();raw=a.seeds.read_bytes();h=hashlib.sha256(raw).hexdigest();seeds=json.loads(raw)
    docs={hashlib.sha256(f.read_bytes()).hexdigest():json.loads(f.read_bytes()) for f in a.plans}
    single=json.loads(a.second_table.read_bytes())
    records=json.loads(a.first.read_bytes())['receipts']+[single]+[json.loads(f.read_bytes()) for f in a.remaining.glob('*.json')]
    ids=[r['table'] for r in records];assert len(set(ids))==len(ids) and sorted(ids)==list(range(1,72))
    splits,types=supports();checks=[]
    for r in sorted(records,key=lambda r:r['table']):
        tab=r['table'];K,roots,_=seeds[tab-1];assert r['seeds_sha256']==h
        orders=[v['order'] for v in r['plans']]
        assert len(orders)==len({signature(o) for o in orders})
        if tab==2:assert len(orders)==45
        else:
            doc=docs[r['campaign_sha256']];assert doc['seeds_sha256']==h
            sched=next(t for t in doc['tables'] if t['table']==tab)['plans']['5']
            assert {tuple(doc['orderings'][i]) for i in sched['indices']}==set(map(tuple,orders))
        known={F(z)**2-roots[0]**2 for z in K};assert len(known)==r['known_rows']==4
        assert all(qroot(t+x*x) is not None for t in known for x in roots)
        assert sum(p['primitive_unsigned_ratios'] for p in r['plans'])==r['total_primitive_unsigned_ratios']
        assert sum(p['signed_square_survivors'] for p in r['plans'])==r['total_signed_square_survivors']
        for n,d,indices in r['additional_rows']:
            y=F(n,d);assert y not in known
            assert [i for i,x in enumerate(roots) if qroot(y+x*x) is not None]==indices
        covered=[];sig={signature(o) for o in orders}
        for kept in combinations(range(6),5):
            mask=0
            for i,(e,f) in enumerate(splits):
                global_pair=tuple(sorted((tuple(kept[j] for j in e),tuple(kept[j] for j in f))))
                if global_pair in sig:mask|=1<<i
            misses=sum(not(options&mask) for isdep,options in types if not isdep)
            assert misses==0
            covered.append({'kept':kept,'split_mask':mask,'dependent_patterns_deferred':sum(not(options&mask) for isdep,options in types if isdep)})
        checks.append(dict(table=tab,coverage=covered))
    records.sort(key=lambda r:r['table'])
    summary=dict(tables=71,five_column_subsets=len(checks)*6,normalized_supports_per_subset=len(types),
      full_rank_supports_per_subset=sum(not dep for dep,m in types),shape_support_checks=len(checks)*6*len(types),
      dependent_patterns_deferred=sum(c['dependent_patterns_deferred'] for r in checks for c in r['coverage']),
      unsigned_primitive_ratios=sum(r['total_primitive_unsigned_ratios'] for r in records),
      signed_square_survivors=sum(r['total_signed_square_survivors'] for r in records),
      recovered_known_rows=sum(r['known_rows'] for r in records),
      extra_four=sum(len(v[-1])==4 for r in records for v in r['additional_rows']),
      extra_five_or_more=[[r['table'],v] for r in records for v in r['additional_rows'] if len(v[-1])>=5])
    packet={'seeds_sha256':h,'summary':summary,'existing_dependent_case_receipts':['131de72dc7195906790ef3953497748ee6d51987','511cf0ecf09c5a6d9ddceaa8366f2ceb31b19698'],'coverage':checks,'receipts':records}
    data=json.dumps(packet,separators=(',',':')).encode()+b'\n'
    a.output.write_bytes(gzip.compress(data,mtime=0));assert gzip.decompress(a.output.read_bytes())==data
    print(summary)
if __name__=='__main__':main()
