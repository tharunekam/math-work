"""Verify all final third-coefficient candidates using the original square products."""
from pathlib import Path
import json,gzip
from math import gcd,prod,isqrt
from hashlib import sha256
d=Path(__file__).resolve().parent
read=lambda p:json.loads((d/p).read_text())
src=read('../published/table.json');w=read('first-gap.json');second=read('second-gap.json');ref=read('refined.json');third=read('third.json')
counts={'ab_pairs':sum(hi-lo+1 for *_,lo,hi in ref),'c_ranges':0,'c_candidates':0,'max_c':0}
hits=[]
seen=set()
with gzip.open(d/'third-ranges.jsonl.gz','rt') as fh:
    for row in fh:
        i,k,j,a,b,lo,hi=json.loads(row);assert 0<a<b<lo<=hi and 0<=i<12 and 0<=k<16 and 0<=j<16
        key=(i,k,j,a,b);assert key not in seen;seen.add(key)
        counts['c_ranges']+=1;counts['c_candidates']+=hi-lo+1;counts['max_c']=max(counts['max_c'],hi)
        xs=[x for x,y in src[i]['marks']]
        q=[v*(-1 if h and j>>(h-1)&1 else 1) for h,v in enumerate(w[16*i+k]['weights'])]
        for c in range(lo,hi+1):
            values=[prod(1+n*x for n in [a,b,c]) for x in xs];ys=list(map(isqrt,values))
            if all(y*y==v for y,v in zip(ys,values)) and sum(v*y for v,y in zip(q,ys))==0:
                hits.append(dict(form=[i,k],sign=j,abc=[a,b,c],ordinates=ys))
assert counts==third['counts'] and hits==third['hits'] and not third['exceptions'] and not third['remaining_large']
assert all(h['abc']==src[h['form'][0]]['abc'] and h['ordinates']==[m[1] for m in src[h['form'][0]]['marks']] for h in hits)
assert len({tuple(h['form']) for h in hits})==192
first=[u for r in w for u in r['bounds']];assert all(v is not None for v in first) and not second['exceptional']
summary={'source_sha256':sha256((d.parent/'published/table.json').read_bytes()).hexdigest(),'source_ids_and_signs':192,'source_and_output_signs':len(first),'a_max':max(first),'a_cases':sum(first),'coarse_b_max':max(r[-1] for r in second['rows']),'coarse_ab':sum(r[-1]-r[-2] for r in second['rows']),'refined_b_max':max(r[-1] for r in ref),'refined_ab':counts['ab_pairs'],'third_stage':counts,'positive_verified_mark_sets':len(hits),'distinct_models':12,'different_model_on_same_source_marks':0,'remaining_large_or_precision':0}
(d/'closure-summary.json').write_text(json.dumps(summary,indent=2)+'\n');print(summary)
