from collections import Counter
from hashlib import sha256
from math import isqrt,prod
from pathlib import Path
import gzip,json
from pairs import solve
from extend import input_marks,models

def square(b,c,x):
    t=(x+1)*(b*x+1)*(c*x+1);return isqrt(t)**2==t

def direct_box():
    total=inc=0
    for b in range(2,9):
        expected={(r,s):[c for c in range(51,3001) if square(b,c,r) and square(b,c,s)]
                  for s in range(2,13) for r in range(1,min(4,s-1)+1)}
        obs=solve(b,51,3000,12,4)['pairs']
        assert {k:v for k,v in expected.items() if v}=={(r,s):v for r,s,v in obs}
        for c in sorted(set(c for r,s,cs in obs for c in cs)):
            marks=input_marks((b,c,[],600))
            assert [k for k,y in marks['marks']]==[x for x in range(1,601) if square(b,c,x)]
            inc+=len(marks['marks']);total+=1
    return dict(b=[2,8],c=[51,3000],anchors=[4,12],input_limit=600,models=total,marks=inc)

def summary():
    here=Path(__file__).resolve().parent;M=models(here/'pairs.jsonl')
    z=[json.loads(l) for l in (here/'marks.jsonl').read_text().splitlines()]
    assert len(z)==len(M)==len({(r['b'],r['c']) for r in z})
    p=[json.loads(l) for l in (here/'pell.jsonl').read_text().splitlines()]
    sub={(r['b'],r['c']):r for r in z if r['c']<=10**18}
    assert len(p)==len(sub)==len({tuple(r['abc'][1:]) for r in p})
    for r in z:
        b,c=r['b'],r['c']; assert 2<=b<=64 and 10**9<c<=10**30
        assert M[b,c]<={x for x,y in r['marks']}
        assert all(1<=x<=10**6 and y*y==(x+1)*(b*x+1)*(c*x+1) for x,y in r['marks'])
    for r in p:
        _,b,c=r['abc']; assert r['status']=='completed' and int(r['bound'])==10**100
        assert sub[b,c]['marks']==[[x,y] for x,y in r['marks'] if x<=10**6]
        assert all(y*y==(x+1)*(b*x+1)*(c*x+1) for x,y in r['marks'])
    ledgers={}
    for file in ('pairs.jsonl','marks.jsonl','pell.jsonl'):
        v=(here/file).read_bytes();w=gzip.compress(v,mtime=0);(here/(file+'.gz')).write_bytes(w)
        ledgers[file]=dict(raw_sha256=sha256(v).hexdigest(),gzip_sha256=sha256(w).hexdigest())
    return dict(direct_reference=direct_box(),models=len(z),input_ceiling=10**6,necessary_inputs=sum(r['necessary_inputs'] for r in z),small_histogram=dict(Counter(len(r['marks']) for r in z)),
                projected_coefficient_ceiling=10**18,projected_input_ceiling='10^100',projections=len(p),projection_histogram=dict(Counter(len(r['marks']) for r in p)),four_or_more=[r for r in p if len(r['marks'])>=4],ledgers=ledgers)
if __name__=='__main__':print(json.dumps(summary(),indent=2))
