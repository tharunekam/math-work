"""Minimize pooled failed-literal certificates throughout the complete residual 1146 tree."""
from functools import lru_cache
from pathlib import Path
import json
import sys

packet=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(packet/'upstream'))
from packed import N,pack,propagate

def mask(pins):
    r=b=0
    for p,v in pins:
        if v:r |= 1<<p
        else:b |= 1<<p
    return r,b

def extend(base,points):
    r,b=mask(points)
    return base[0]|r,base[1]|b

@lru_cache(64000)
def trial(base,points):
    if not points:return 0
    w=len(points);full=(1<<w)-1
    rr=[full if base[0]>>p&1 else 0 for p in range(N)]
    bb=[full if base[1]>>p&1 else 0 for p in range(N)]
    for lane,(p,wanted) in enumerate(points):(bb if wanted else rr)[p]|=1<<lane
    live,_,_,fuel=propagate(w,pack(rr,w),pack(bb,w))
    return -1 if live else fuel

@lru_cache(64000)
def simple(base):
    live,_,_,fuel=propagate(1,*base)
    return -1 if live else fuel

def main(output):
    old=json.loads((packet/'failed-literal-1146.json').read_bytes())
    raw=old['postorder'];root=old['root']
    pins=json.loads((packet/'residual-1146-tree.json').read_bytes())['pins']
    states={}
    for i,node in enumerate(raw):
        stages=[];contradiction=None
        for r,b in node['probe']:
            common=sorted(set(r)&set(b))
            if common:
                contradiction=common;break
            stages.append([(p,True) for p in r]+[(p,False) for p in b])
        states[i]={'normal':stages,'contradictions':contradiction,'point':node.get('point'),
                   'yes':node.get('red'),'no':node.get('blue')}
    def check(i,base):
        rec=states[i]
        for stage in rec['normal']:
            if trial(base,tuple(stage))<0:return False
            base=extend(base,stage)
        if rec['point'] is not None:
            p=rec['point']
            return check(rec['yes'],extend(base,[(p,True)])) and check(rec['no'],extend(base,[(p,False)]))
        if rec['contradictions'] is not None:
            return any(trial(base,((p,True),(p,False)))>=0 for p in rec['contradictions'])
        return simple(base)>=0
    def shrink(i,entry):
        node=states[i]
        end=entry
        for stage in node['normal']:end=extend(end,stage)
        if node['point'] is not None:
            p=node['point']
            shrink(node['yes'],extend(end,[(p,True)]));shrink(node['no'],extend(end,[(p,False)]))
        for stage in reversed(node['normal']):
            k=0
            while k<len(stage):
                deleted=stage.pop(k)
                if not check(i,entry):
                    stage.insert(k,deleted);k+=1
        node['normal']=[s for s in node['normal'] if s]
    base=mask(pins);assert check(root,base)
    for _ in range(2):shrink(root,base)
    assert check(root,base)
    def finalize(i,entry):
        rec=states[i];running=entry
        fuels=[]
        for p in rec['normal']:
            fuel=trial(running,tuple(p));assert fuel>=0;fuels.append(fuel)
            running=extend(running,p)
        rec['fuels']=fuels
        if rec['point'] is not None:
            p=rec['point']
            finalize(rec['yes'],extend(running,[(p,True)]));finalize(rec['no'],extend(running,[(p,False)]))
        elif rec['contradictions'] is None:
            rec['leaf_fuel']=simple(running)
            assert rec['leaf_fuel']>=0
        else:
            opts=[(trial(running,((p,True),(p,False))),p) for p in rec['contradictions']]
            fuel,p=min(x for x in opts if x[0]>=0)
            rec['contradiction']=p;rec['leaf_fuel']=fuel
        del rec['contradictions']
    finalize(root,base)
    stats={'true_splits':sum(n['point'] is not None for n in states.values()),
           'forced_colors':sum(sum(map(len,n['normal'])) for n in states.values()),
           'pooled_normal_rounds':sum(len(n['normal']) for n in states.values()),
           'simple_conflict_leaves':sum(n['point'] is None and 'contradiction' not in n for n in states.values()),
           'contradictory_probe_leaves':sum('contradiction' in n for n in states.values()),
           'distinct_ordinary_propagations':simple.cache_info().misses,
           'distinct_pooled_propagations':trial.cache_info().misses}
    output.write_text(json.dumps({'residual':1146,'root':root,'pins':pins,'nodes':states,'statistics':stats},separators=(',',':'))+'\n')
    print(stats,flush=True)

if __name__=='__main__':main(Path(sys.argv[1]))
