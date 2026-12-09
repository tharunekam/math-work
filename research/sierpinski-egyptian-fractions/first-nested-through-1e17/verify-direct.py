"""Verify the first nested witness and the actual three unit fractions for every archived input."""
from pathlib import Path
from collections import Counter
import csv
import gzip
import hashlib
import io
import json
import re
import sys

root=Path(__file__).parent
parent=Path(sys.argv[1]).read_bytes()
assert hashlib.sha1(b'blob '+str(len(parent)).encode()+b'\0'+parent).hexdigest()=='2150a04f5e8de94335121fa6b1e97b2f2e2515d3'
section=parent.decode().rsplit('def H2 : Prop :=',1)[1].split('theorem main : H1 → H2',1)[0]
masks=[(int(q),int(m)) for q,m in re.findall(r'\((\d+),(\d+)\)',section)]
assert len(masks)==25
prefix=Path(sys.argv[2])
report=json.loads(prefix.with_suffix('.json').read_bytes())
raw=gzip.decompress(prefix.with_suffix('.csv.gz').read_bytes())
assert hashlib.sha256(raw).hexdigest()==report['csvSHA256']
entries=csv.DictReader(io.StringIO(raw.decode('ascii')))
previous=0;keys=hashlib.sha256();counts=Counter();minq=None;smax=0;maxden=0
for row in entries:
    k,s,d=map(int,(row['k'],row['s'],row['d']))
    p=278460*k+1
    assert k>previous and 1<p<=10**17 and 0<s and 0<d
    previous=k
    assert all(((m>>(p%q))&1)==1 for q,m in masks)
    q,rem=divmod(s*p+1,d)
    v,rem2=divmod(d+1,5*s)
    assert rem==rem2==0 and q>1 and v>0
    x=q*v; gap=5*x-p
    assert 0<gap<=2*p and x%q==0 and (q+1)%gap==0 and q+1==s*gap
    y=s*p*v;z=q*y
    assert x<y<z
    assert 5*x*y*z==p*(x*y+x*z+y*z)
    counts['rows']+=1; counts['above_1e15' if p>10**15 else 'at_most_1e15']+=1
    keys.update(f'{k}\n'.encode());minq=q if minq is None else min(minq,q);smax=max(smax,s);maxden=max(maxden,z)
assert counts['rows']==136896 and keys.hexdigest()==report['keySHA256']
result={'rows':dict(counts),'minimum_q':minq,'maximum_s':smax,'maximum_largest_denominator':str(maxden),'sorted_key_sha256':keys.hexdigest(),'witness_csv_sha256':hashlib.sha256(raw).hexdigest(),'ordered_and_distinct_everywhere':True,'weighted_divisor_branch':'a=q, b=1','exact_identity':'5*x*y*z=p*(x*y+x*z+y*z)'}
print(json.dumps(result,indent=2))
