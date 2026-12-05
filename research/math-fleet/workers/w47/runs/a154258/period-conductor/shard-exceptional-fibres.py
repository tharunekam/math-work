"""Generate the canonical orbit inventory once and checkpoint bounded-size partitions."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from functools import lru_cache
from collections import Counter,defaultdict
import argparse,json,subprocess,sys,time,hashlib
here=Path(__file__).resolve().parent
engine=SourceFileLoader('w47_fibre_engine',str(here/'exceptional-fibres.py')).load_module()

def enumerate_orbits(q,out):
    tmp=out.with_suffix('.tmp')
    count=0
    with tmp.open('wb') as f:
        for pts in engine.representatives(q):
            f.write(bytes(k for pt in pts[1:] for k in pt));count+=1
    assert tmp.stat().st_size==6*count
    tmp.replace(out)
    print('canonical representatives',q,count,hashlib.sha256(out.read_bytes()).hexdigest(),flush=True)


def one(q,inventory,start,stop,output):
    raw=inventory.read_bytes();assert len(raw)%6==0 and 0<=start<stop<=len(raw)//6
    def rows(_):
        for i in range(start,stop):
            a=raw[6*i:6*i+6]
            yield [(0,0),(a[0],a[1]),(a[2],a[3]),(a[4],a[5])]
    engine.representatives=rows
    result=engine.run(q)
    result.update({'orbit_start':start,'orbit_stop':stop,'inventory_sha256':hashlib.sha256(raw).hexdigest()})
    assert result['counts']['representatives']==stop-start
    tmp=output.with_suffix('.tmp');tmp.write_text(json.dumps(result)+'\n');tmp.replace(output)


def run(q,folder,size):
    folder.mkdir(exist_ok=True,parents=True);inventory=folder/'canonical-orbits.bin'
    if not inventory.exists():enumerate_orbits(q,inventory)
    raw=inventory.read_bytes();h=hashlib.sha256(raw).hexdigest();total=len(raw)//6
    counts=Counter();exceptional=defaultdict(dict);cand=defaultdict(set);examples={};shard_hashes={}
    for start in range(0,total,size):
        stop=min(start+size,total);out=folder/f'{start}-{stop}.json'
        if not out.exists():
            cmd=[sys.executable,__file__,'one',str(q),str(folder),str(start),str(stop)]
            subprocess.run(cmd,check=True)
        b=out.read_bytes();j=json.loads(b)
        assert j['q']==q and (j['orbit_start'],j['orbit_stop'],j['inventory_sha256'])==(start,stop,h)
        counts.update(j['counts']);shard_hashes[out.name]=hashlib.sha256(b).hexdigest()
        for c,li in j['candidate_period_primes'].items():cand[c].update(li)
        for c,sd in j['exact_exceptions'].items():
            for p,m in sd.items():
                if m>exceptional[c].get(p,4):
                    exceptional[c][p]=m;examples[f'{c},{p}']=j['examples'][f'{c},{p}']
        if stop%(size*10)==0:print('shards',stop,total,flush=True)
    assert counts['representatives']==total
    result={'q':q,'phases':'actual Fibonacci phases','counts':dict(counts),
        'candidate_period_primes':{k:sorted(v) for k,v in cand.items()},'exact_exceptions':dict(exceptional),
        'examples':examples,'inventory_sha256':h,'shards':shard_hashes}
    (folder/'merged.json').write_text(json.dumps(result,indent=2)+'\n')
    print('complete',q,total,{k:len(v) for k,v in exceptional.items()},flush=True)


if __name__=='__main__':
    mode,q,folder,*args=sys.argv[1:];q=int(q);folder=Path(folder)
    if mode=='run':run(q,folder,int(args[0]))
    elif mode=='one':
        a,b=map(int,args);one(q,folder/'canonical-orbits.bin',a,b,folder/f'{a}-{b}.json')
    else:raise ValueError(mode)
