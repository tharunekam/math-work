"""Replay all 28 positive conditional-incidence records from the exact receipt."""
import hashlib,json
from pathlib import Path
from fractions import Fraction
import hybrid_next_raw as h
from verify_hybrid_next_raw import verify
from final_pair_ecm import ROWS,patch_hybrid
r=json.load(open('extra-incidence-receipt.json'))
n=0;pos=0;patched=False
for spec,count in zip(r['verification']['raw'],[4,4,6,4,2,4,2,1,1]):
 records=[]
 for target in r['positive'][pos:pos+count]:
  if target.get('extra_incidence') and not patched:
   for S,m,old,new,P in ROWS:
    s=frozenset(S);i=int(m==3);v=list(h.R[s]);assert v[i]==new;v[i]=old;h.R[s]=tuple(v)
   patch_hybrid(h);patched=True
  row=h.solve(target['parity'],tuple(target['U']),tuple(target['free']),target['k'])
  assert Fraction(row['minimum'])==Fraction(target['minimum'])>0
  assert len(row['rows'])==target['rows']
  n+=verify(row);records.append(row)
 pos+=count
 data=(json.dumps(records,sort_keys=True,separators=(',',':'))+'\n').encode()
 assert hashlib.sha256(data).hexdigest()==spec['sha256'],spec['file']
 assert hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()==spec['blob']
 Path(spec['file']).write_bytes(data)
assert pos==28 and n==728
print(n,n*32768,flush=True)
