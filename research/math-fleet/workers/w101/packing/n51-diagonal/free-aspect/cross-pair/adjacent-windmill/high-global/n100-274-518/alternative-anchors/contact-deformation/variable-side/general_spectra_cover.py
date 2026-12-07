"""Test disjoint prefix covers using the registered distinct-oblong spectra and archive."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
from collections import Counter
from load_corpus import inventories

def digest(data):
    return hashlib.sha256(data).hexdigest()

p = argparse.ArgumentParser()
p.add_argument('--git', required=True, type=Path)
p.add_argument('--manifest', required=True, type=Path)
p.add_argument('--extensions', required=True, type=Path)
p.add_argument('--frames', required=True, type=Path)
p.add_argument('--out', required=True, type=Path)
p.add_argument('--budget', default=100000, type=int)
args = p.parse_args()
os.environ['GIT_NO_LAZY_FETCH']='1'
extra=set()
inputs={}
for path in sorted(args.frames.glob('frame-index-*.json.gz')):
    data=gzip.decompress(path.read_bytes())
    inputs[path.name]=digest(data)
    side=int(path.name.split('-')[2])
    for keys,*_ in json.loads(data):
        if len(keys)!=len(set(keys)): continue
        assert min(keys)>0 and sum(k*(k+1) for k in keys)==side*side
        extra.add(sum(1<<(k-1) for k in keys))
low=min(m.bit_length() for m in extra)
cutoff=low-35
pool=set()
manifest=json.loads(args.manifest.read_bytes())
assert manifest['mask_count']==1445768
def get(blob):
    data=subprocess.check_output(['git','-C',str(args.git),'cat-file','blob',blob])
    assert hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()==blob
    return data
for spec in manifest['files']:
    count=0
    for mask in inventories(spec,get(spec['blob'])):
        if mask.bit_length()>=cutoff:pool.add(mask)
        count+=1
    assert count==spec['rows']
for blob in json.loads(args.extensions.read_bytes())['extension_source_blobs']:
    for row in json.loads(get(blob))['squares']:
        m=int(row[0].split('/')[-1],16)
        if m.bit_length()>=cutoff:pool.add(m)
won=extra-pool
assert min(m.bit_length() for m in won)==low
upper=max(max(m.bit_length() for m in pool),max(m.bit_length() for m in extra))
pool.update(extra)
# Every prefix handled here includes at least one new spectrum with a key >= low.
# It suffices first to cover only the labels >= cutoff, still enforcing all
# low-label conflicts on EVERY chosen inventory. Failure is a certificate
# relative to this finite library, even if any number of squares is allowed.
cutoff=low-35
def bits(mask):
    while mask:
        v=mask & -mask
        yield v.bit_length()
        mask ^= v
indexes={k:[] for k in range(cutoff,upper+1)}
for board in pool:
    if board.bit_length()<cutoff: continue
    for k in bits(board>>(cutoff-1)):
        indexes[k+cutoff-1].append(board)
for candidates in indexes.values(): candidates.sort(key=lambda b:(b.bit_length(),b))
print('boards',len(pool),'new',len(won),'prefix',low,upper,'keys',[(k,len(v)) for k,v in sorted(indexes.items(),key=lambda t:len(t[1]))[:15]],flush=True)
out={'archive_count':1452589,'new_inventories':len(won),'combined':1452589+len(won),'upper_label_boards':len(pool),'inputs':inputs,'search_from_prefix':low,'highest_label':upper,'checked_key_floor':cutoff,'prefixes':[]}
for n in range(low,upper+1):
    allkeys=(1<<n)-1
    if n*(n+1)*(n+2)//3%4:
        out['prefixes'].append({'n':n,'outcome':'total area is not divisible by four'});continue
    order=sorted(range(cutoff,n+1),key=lambda k:len(indexes[k]))
    options={k:[v for v in indexes[k] if v<=allkeys] for k in order}
    order.sort(key=lambda k:len(options[k]))
    count=[0];miss=[0];chosen=[]
    class Budget(Exception): pass
    def search(used):
        count[0]+=1
        if count[0]>args.budget: raise Budget()
        best=None
        for k in order:
            if used>>(k-1)&1:continue
            if best is not None and len(options[k])>len(best)*60:break
            possible=[b for b in options[k] if not used&b]
            if not possible:miss[0]=k;return False
            if best is None or len(possible)<len(best):best=possible
            if len(possible)==1:break
        if best is None:return True
        for v in best:
            chosen.append(v)
            if search(used|v):return True
            chosen.pop()
        return False
    try: found=search(0);result='full high-label cover' if found else 'no high-label cover'
    except Budget: result='search limit'
    row={'n':n,'outcome':result,'nodes':count[0]}
    if result=='full high-label cover':
        union=0
        for m in chosen:
            assert not m&union;union|=m
        assert union & (allkeys ^ ((1<<(cutoff-1))-1)) == allkeys^((1<<(cutoff-1))-1)
        row.update(boards=list(map(hex,chosen)),uncovered=list(bits(allkeys^union)))
    elif not options[order[0]]:row['missing']=order[0]
    out['prefixes'].append(row)
    print(n,result,count[0],flush=True)
    args.out.write_text(json.dumps(out,separators=(',',':'))+'\n')
args.out.write_text(json.dumps(out,separators=(',',':'))+'\n')
