"""Project complete lists of signed host cells, discarding already impossible
fixed-expression cases before counting any new signed family.  Use the exact
C++ carrier table, the prior LSB mask, and the forced initial signed table.
"""
import array
import base64
from collections import Counter
import hashlib
import json
from pathlib import Path
import sys
import zlib

counts_path,mask_path,fixed_path,out_path=map(Path,sys.argv[1:])
N=2187
def digest(b):
    return hashlib.sha256(b).hexdigest()
counts=array.array('H');cf=counts_path.read_bytes()
counts.frombytes(cf)
if sys.byteorder!='little':counts.byteswap()
assert len(counts)==N*N
mask=bytearray(mask_path.read_bytes())
initial_sha=digest(mask)
initial=sum(v.bit_count() for v in mask)
D=dict(tuple(map(int,row.split())) for row in fixed_path.read_text().splitlines())
trits=[tuple(x//3**i%3 for i in range(4)) for x in range(81)]
sums=[[sum((a+b)%3*3**i for i,(a,b) in enumerate(zip(x,y))) for y in trits] for x in trits]
def add(a,b):
    return sums[a%81][b%81]+81*sums[a//81][b//81]
neg=[add(x,x) for x in range(N)];rep=[min(x,neg[x]) for x in range(N)]
hist=Counter();new=[];newshort=[]
for d in range(1,N):
    if rep[d]!=d:continue
    for s in range(N):
        if s==d or s==neg[d]:continue
        a=rep[add(d,s)];b=rep[add(d,neg[s])]
        if d>min(a,b):continue
        arms={d,a,b}
        if any(D.get(i,s)!=s for i in arms):continue
        keys=[i*N+s for i in arms]
        if any(mask[h>>3]&(1<<(h%8)) for h in keys):continue
        old=counts[keys[0]]
        assert all(counts[k]==old for k in keys)
        hist[old]+=1
        if old==0:
            new.append(d*N+s)
            if s==0:newshort.append(d)
            for k in keys:mask[k>>3]|=1<<(k%8)
final=sum(v.bit_count() for v in mask)
assert final==initial+3*len(new)-2*len(newshort)
out=dict(condition='D112=1637 in original regular specimen 323',method='exact nonexistence of compatible 27-point vector host',
         input_signed_sha256=initial_sha,input_cells=initial,carrier_u16_sha256=digest(cf),
         new_families=len(new),new_short_families=len(newshort),new_short_directions=newshort,
         new_signed_cells=final-initial,final_signed_cells=final,bitmask_sha256=digest(mask),
         uncompressed_bytes=len(mask),carrier_histogram=dict(sorted(hist.items())),
         canonical_keys=new,bitmask_zlib_base64=base64.b64encode(zlib.compress(mask,9)).decode())
out_path.write_text(json.dumps(out,separators=(',',':'))+'\n')
print(json.dumps({k:v for k,v in out.items() if k not in ('carrier_histogram','canonical_keys','bitmask_zlib_base64')}))
