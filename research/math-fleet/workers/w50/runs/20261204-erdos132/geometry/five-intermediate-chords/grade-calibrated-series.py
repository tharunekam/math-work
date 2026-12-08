"""Incremental fixed-field replay with one bounded process and immutable input digests."""
from pathlib import Path
from hashlib import sha256
from functools import lru_cache
import argparse,json,runpy

geometry=runpy.run_path(str(Path(__file__).with_name('calibrated-fixed-angles.py')))


def save(path,data):
    tmp=path.with_suffix('.tmp')
    tmp.write_text(json.dumps(data,separators=(',',':'))+'\n')
    tmp.replace(path)


def grade_seed(root,out,model,bank,i,block):
    head=root/f'{model}-{i}.json'
    generic=root/f'{model}-{i}-generic.json'
    streams=[p.read_bytes() for p in (head,generic)]
    digest=[sha256(s).hexdigest() for s in streams]
    ledger,gen=map(json.loads,streams)
    assert ledger['seed']==gen['seed']==i and ledger['model']==gen['model']==model
    parts=out/f'{model}-{i}-parts';parts.mkdir(parents=True,exist_ok=True)
    active=geometry['phase_matches'](ledger,gen)
    phases=sorted(active)
    result=[]
    for start in range(0,len(phases),block):
        target=parts/f'{start}.json'
        if target.exists():
            r=json.loads(target.read_text())
            assert r['input_sha256']==digest and r['first']==start
        else:
            items=[geometry['grade_phase'](model,bank[i],f,active[f],bank) for f in phases[start:start+block]]
            r=dict(first=start,input_sha256=digest,results=items)
            save(target,r)
        assert [v['phase'] for v in r['results']]==[list(f) for f in phases[start:start+block]] or [tuple(v['phase']) for v in r['results']]==phases[start:start+block]
        result.extend(r['results'])
    assert len(result)==len(phases)
    final=dict(model=model,seed=i,input_sha256=digest,factors=len(result),results=result)
    save(out/f'{model}-{i}.json',final)
    print(i,'phases',len(result),'pending',sum(t.get('pending',False) for t in result),flush=True)


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('root',type=Path);p.add_argument('output',type=Path)
    p.add_argument('model',choices=['ap','triangle']);p.add_argument('seeds',type=int,nargs='+')
    p.add_argument('--block',type=int,default=8)
    a=p.parse_args();a.output.mkdir(parents=True,exist_ok=True)
    bank=geometry['pair']['templates'](a.model)
    for i in a.seeds:
        grade_seed(a.root,a.output,a.model,bank,i,a.block)
