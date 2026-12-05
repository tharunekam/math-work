"""Produce small, independently replayable all-height census blocks in canonical order."""
import base64, gzip, json, sys, traceback
from pathlib import Path
from prescribed_rank import compute, root
from segments import rows,rank_rows
from wide_proof import proof
from norm_cover import verified_norm_cover

def data_index():
    src=root.parent/'prescribed-inputs'/'wide-complete.jsonl.gz'
    if not src.is_file():src=root.parent/'prescribed'/'wide-complete.jsonl.gz'
    models=[json.loads(s) for s in gzip.open(src,'rt')]
    assert len(models)==len({tuple(z['abc']) for z in models})==16032
    return sorted(models,key=lambda z:(-len(z['marks']),z['abc']))

def make(shard,models,known,proven,begin,end):
    result=[]
    for j in range(begin,end):
        idx=shard+8*j
        if idx>=len(models):break
        z=models[idx];abc=tuple(z['abc']);r=known.get(abc);p=proven.get(abc)
        if r is None:
            attempts=[]
            for e in (0,2):
                try:r=compute(abc,[x for x,y in z['marks']],e);attempts.append([e,r['lower'],r['upper'],len(r['reduced'])])
                except Exception as error:attempts.append([e,str(error)[:150]])
                if r and r.get('height'):break
            if r is None:r={'abc':list(abc)}
            r['uniform_bounds_passed']=bool(r.pop('height',None));r['attempts']=attempts
        if p is None and r.get('upper')==len(r.get('reduced',[])):
            try:p=proof(r)
            except (AssertionError,ValueError,ArithmeticError) as error:
                endframe=traceback.extract_tb(error.__traceback__)[-1];p={'error':str(error),'location':Path(endframe.filename).name,'line':endframe.lineno}
        if idx == 11522 and (not p or 'marks' not in p):
            p = verified_norm_cover(idx, abc)
        if p and 'marks' in p:
            assert set(map(tuple,z['marks'])).issubset(set(map(tuple,p['marks'])))
        result.append([idx,r,p]);
    return result

def main(shard,block,start,end,mode):
    models=data_index();known={tuple(z['abc']):z for z in rank_rows(root,shard)};proven={tuple(z['abc']):z for z in rows(root/f'wide-proof-main-{shard}.jsonl') if 'marks' in z}
    for file in root.glob('wide-recovery-*.jsonl'):
        for z in rows(file):
            if z['uniform_bounds_passed']:known[tuple(z['abc'])]=z
    for begin in range(start,min(end,(len(models)+7-shard)//8),block):
        dst=root/f'wide-block-{shard}-{begin:04d}.json.gz'
        if dst.exists():
            compressed=dst.read_bytes();old=json.loads(gzip.decompress(compressed))
            expected=list(range(shard+8*begin,min(len(models),shard+8*min(begin+block,end)),8))
            assert [i for i,r,p in old]==expected
            if mode=='stdout':print(base64.b64encode(compressed).decode(),flush=True)
            continue
        result=make(shard,models,known,proven,begin,min(begin+block,end));compressed=gzip.compress(json.dumps(result,default=int,separators=(',',':')).encode(),mtime=0)
        if mode=='file':
            tmp=dst.with_suffix('.pending');tmp.write_bytes(compressed);assert gzip.decompress(tmp.read_bytes())==gzip.decompress(compressed);tmp.replace(dst)
            print(shard,begin,len(result),sum(bool(z and 'marks' in z) for i,r,z in result),flush=True)
        else:print(base64.b64encode(compressed).decode(),flush=True)

if __name__=='__main__':main(*map(int,sys.argv[1:5]),sys.argv[5])
