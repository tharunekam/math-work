from pathlib import Path
from hashlib import sha256
from math import isqrt,prod
from itertools import combinations
import argparse,json,sys
p=Path(__file__).resolve().parent
sys.path.insert(0,str(p.parent/'signature/prerequisites'))
from follow import search
from replace import candidates,kernel

def audit(files):
    ds=json.loads((p.parent/'published/table.json').read_text())
    summary={};changed={}
    for path,digits,need in files:
        rows=list(map(json.loads,(p/path).read_text().splitlines()))
        assert len(rows)==36==len({(tuple(t['source']),t['removed']) for t in rows})
        systems=summed=union=0;replaced=0
        for r in rows:
            data=next(t for t in ds if t['abc']==r['source'])
            marks=[x for x,y in data['marks']];old=r['removed'];assert old in data['abc']
            assert int(r['height'])==10**digits
            aa,bb=[i for i in data['abc'] if i!=old]
            obs=[(x['anchors'][0],x['anchors'][1]) for x in r['pairs']]
            assert obs==list(combinations(marks[:len(marks)-need+2],2))
            for rr,ss in obs:
                cr=candidates(old,rr,ss,30000)
                kr,ks=kernel(old*rr+1),kernel(old*ss+1)
                direct=set()
                for c in range(1,30001):
                    n=1+c*rr;q,rem=divmod(n,kr)
                    if rem or isqrt(q)**2!=q:continue
                    q,rem=divmod(1+c*ss,ks)
                    if not rem and isqrt(q)**2==q:direct.add(c)
                assert cr==direct
            for v in r['retained']:
                abc=v['abc'];assert abc==sorted([aa,bb,v['replacement']])
                expect=[]
                for x in marks:
                    f=prod(1+d*x for d in abc);y=isqrt(f)
                    if y*y==f:expect.append([x,y])
                assert v['marks']==expect and len(expect)>=need
                if v['replacement']!=old:
                    changed[tuple(abc)]=v['marks'];replaced+=1
            assert sum(v['replacement']==old for v in r['retained'])==1
            systems+=len(obs);summed+=sum(x['count'] for x in r['pairs']);union+=r['union']
        summary[path]=dict(maximum='10^'+str(digits),required=need,systems=systems,number_with_multiplicity=summed,
                           candidate_union_summed_over_36=union,new_rows=replaced,sha256=sha256((p/path).read_bytes()).hexdigest(),reference_coefficient_limit=30000)
    follow=[]
    for abc,m in changed.items():
        r=search(list(abc),10**160,5000000)
        assert r['status']=='completed' and all(y*y==prod(a*x+1 for a in abc) for x,y in r['marks'])
        assert set(map(tuple,m))<=set(map(tuple,r['marks']))
        follow.append(r)
    return dict(searches=summary,retained_new_models=follow)
if __name__=='__main__':print(json.dumps(audit([('published.jsonl',200,4),('keep3.jsonl',32,3)]),indent=2))
