"""Verify all partial upper-five patterns before full-height specialization."""
from pathlib import Path
from functools import lru_cache
import json,sys,time,zlib
from budget_patterns import pre,seam
from budget_cap import run
from row_mdd import Relation

def main():
    h=int(sys.argv[1]);archive=Path(sys.argv[2]);out=Path(sys.argv[3]);initial=time.monotonic()
    target=int(sys.argv[4]) if len(sys.argv)>4 else 5
    assert 9<=h<=16 and target in (4,5)
    d,front,_=run(h,target-2,True)
    assert front[15][:2]==front[16][:2]==[0,0]
    paircases=[]
    for wa,eb in ((2,2),(2,3),(3,2)):
        rem=target-wa-eb
        if rem<0:continue
        count,seq,keys=seam(d,front[16][wa],front[15][eb],rem)
        cases=list(seq);assert count==len(cases)
        paircases.append((wa,eb,cases))
        print('joins',wa,eb,len(cases),'keys',keys,flush=True)
    @lru_cache(None)
    def paths(j,budget,u,v):
        if j==0:return (((0,0),) if budget==u==v==0 else ())
        ans=set()
        for old in range(budget+1):
            r=front[j-1][old]
            if not r:continue
            for pu,pv,hc,f in pre(d,r,(u,v),budget-old):
                for holeWord,over in paths(j-1,old,pu,pv):
                    ans.add((holeWord|(hc<<((j-1)*h)),over|(f<<(2*(j-1)))))
        return tuple(ans)
    profiles={}
    for wa,eb,cases in paircases:
        for u,v,p,q in cases:
            west=paths(16,wa,u,v);east=paths(15,eb,p,q)
            cell16=u|q;cell17=v|p
            for wh,wo in west:
                for eh,eo in east:
                    rawholes=[(r,c) for c in range(16) for r in range(h) if wh>>(h*c+r)&1]
                    rawholes += [(r,32-c) for c in range(15) for r in range(h) if eh>>(h*c+r)&1]
                    rawholes += [(r,c) for c,packed in [(16,cell16),(17,cell17)]
                                 for r in range(h) if not (packed>>r&1)]
                    sig=tuple(sorted(rawholes));assert len(sig)==target
                    labels=[wo>>(2*c)&3 for c in range(16)]+[cell16>>h,cell17>>h]
                    labels += [eo>>(2*(32-c))&3 for c in range(18,33)]
                    mask=sum((z%2)<<c | (z//2)<<(33+c) for c,z in enumerate(labels))
                    profiles.setdefault(sig,set()).add(mask)
    allout=[dict(holes=list(k),masks=[f'{n:017x}' for n in sorted(v)]) for k,v in sorted(profiles.items())]
    (out.parent/f'weighted-partial-{h}-{target}.json.zlib').write_bytes(zlib.compress(json.dumps(allout,separators=(',',':')).encode(),9))
    candidates=sorted(profiles)
    print('partial',len(candidates),sum(map(len,profiles.values())),flush=True)
    if h<11 or target!=5:
        out.write_text(json.dumps(dict(height=h,cost=target,profiles=len(candidates),
              labels=sum(map(len,profiles.values())),distinct_labels=len(set().union(*profiles.values())),
              half_histories=paths.cache_info().currsize,positive_seam_pairs=[len(q) for _,_,q in paircases],
              nodes=len(d.retained()),wall_seconds=time.monotonic()-initial),indent=2)+'\n')
        return
    full=Relation(16);keep=[]
    for holes in candidates:
        states=full.sequence(holes)
        if states[-1]:keep.append(holes)
    original=json.loads(archive.read_bytes());known=set()
    for c in original['direct']:
        holes=tuple(sorted(map(tuple,c['holes'])))
        known.add(holes);known.add(tuple(sorted((r,32-c) for r,c in holes)))
    assert set(keep)==known
    data=dict(height=h,partial_patterns=len(candidates),partial_labelled=sum(map(len,profiles.values())),
              partial_seam_pairs=[len(cs) for a,b,cs in paircases],half_histories=paths.cache_info().currsize,
              partial_nodes=len(d.retained()),full_results=len(keep),full_stage_roots=len(full.frontier_ids),
              full_stage_nodes=len(full.retained()),partial_candidates=candidates,seconds=time.monotonic()-initial)
    out.write_text(json.dumps(data,separators=(',',':'))+'\n')
    print(json.dumps({k:v for k,v in data.items() if k!='partial_candidates'}))

if __name__=='__main__':main()
