"""Minimize a complete failed-literal refutation for the red-86 root branch of residual 1146."""
from functools import lru_cache
from pathlib import Path
import hashlib
import json
import sys

packet=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(packet/"upstream"))
from packed import N, pack, propagate


@lru_cache(32768)
def test(base, proposed):
    if not proposed:
        return 0
    w=len(proposed);mask=(1<<w)-1
    r=[0]*N;b=[0]*N
    for p,v in base:(r if v else b)[p]=mask
    for i,(p,v) in enumerate(proposed):(b if v else r)[p]|=1<<i
    alive,_,_,rounds=propagate(w,pack(r,w),pack(b,w))
    return -1 if alive else rounds


def simplify(base, stages):
    def checked(stages):
        pins=tuple(base)
        for batch in stages:
            if test(pins,tuple(batch))<0:return False
            pins+=tuple(batch)
        return True
    assert checked(stages)
    for i in reversed(range(len(stages)-1)):
        k=0
        while k<len(stages[i]):
            attempt=stages[i][:k]+stages[i][k+1:]
            if checked(stages[:i]+[attempt]+stages[i+1:]):
                stages[i]=attempt
            else:k+=1
    return [stage for stage in stages if stage]


def main(out):
    case=json.loads((packet/'residual-1146-tree.json').read_bytes())
    trace=json.loads((packet/'failed-literal-1146.json').read_bytes())
    root=trace['postorder'][trace['root']]
    assert root['point']==86 and not root['probe']
    branch=trace['postorder'][root['red']]
    assert 'point' not in branch
    pins=[(86,True)]+[tuple(item) for item in case['pins']]
    normal=[]
    for reds,blues in branch['probe']:
        common=sorted(set(reds)&set(blues))
        if common:break
        normal.append([(p,True) for p in reds]+[(p,False) for p in blues])
    else:raise ValueError('no terminal contradiction')
    options=[]
    for p in common:
        groups=simplify(pins,[s.copy() for s in normal]+[[(p,True),(p,False)]])
        options.append((sum(map(len,groups)),p,groups))
    _,p,best=min(options)
    report={"residual":1146,"extra_red":86,"original_normal_rows":len(normal),
            "original_normal_literals":sum(map(len,normal)),"contradiction_choices":common,
            "selected_contradiction":p,"minimized_stages":best,"initial_pins":pins,
            "source_sha256":hashlib.sha256((packet/'failed-literal-1146.json').read_bytes()).hexdigest(),
            "verifier":"Packed 3-term and 15-term progression sweeps",
            "trial_count":test.cache_info().misses}
    normalized=tuple(pins);fuels=[]
    for stage in best:
        rounds=test(normalized,tuple(stage))
        assert rounds>=0
        fuels.append(rounds)
        normalized+=tuple(stage)
    report['rounds']=fuels
    out.write_text(json.dumps(report,indent=2)+'\n')
    print("pruned",report['original_normal_literals'],"to",sum(map(len,best))-2,
          "in",len(best)-1,"normal stages; contradiction",p,"sweeps",fuels,flush=True)


if __name__=='__main__':
    main(Path(sys.argv[1]))
