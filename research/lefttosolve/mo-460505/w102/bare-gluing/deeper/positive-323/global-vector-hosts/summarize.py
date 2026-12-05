from collections import Counter
from pathlib import Path
from hashlib import sha256
import json
import numpy as np
import sys

path=Path(sys.argv[1])
native=Path(sys.argv[2]).read_bytes()
assert sha256(native).hexdigest()=='2a41a3efaa8fdbab8c9c1c14b73fdda775c1ef58a3068b1e677cc140ad9b6563'
source=(path/'forbidden.bin').read_bytes()
chunks=[(path/(name+'.bin')).read_bytes() for name in sys.argv[3:]]
assert all(len(v)==597872 for v in [native,source,*chunks])
raw=np.frombuffer(native,dtype=np.uint8).copy()
for block in chunks: raw|=np.frombuffer(block,dtype=np.uint8)
n=2187
possible=np.unpackbits(raw,bitorder='little')[:n*n].reshape(n,n)
excluded=np.unpackbits(np.frombuffer(source,dtype=np.uint8),bitorder='little')[:n*n].reshape(n,n)
given=np.full(n,-1,dtype=np.int16)
for d,s in np.loadtxt(path/'initial.txt',dtype=np.int16): given[d]=s
points=np.arange(n,dtype=np.int16);ternary=points.astype(np.int32);negative=np.zeros(n,dtype=np.int16)
for p in (1,3,9,27,81,243,729):negative+=((3-(ternary//p)%3)%3*p).astype(np.int16)
rep=np.minimum(points,negative);deltas=np.zeros((n,n),dtype=np.int16)
for p in (1,3,9,27,81,243,729):
 q=ternary//p%3;deltas+=(((q[:,None]+q[None,:])%3)*p).astype(np.int16)
new=bytearray(len(source));totals=Counter();old=len([1 for d in range(1,n) if rep[d]==d])
assert old==1093
for d in range(1,n):
 if rep[d]!=d:continue
 a=rep[deltas[d,:]];b=rep[deltas[d,negative]]
 intrinsic=(points!=0)&(rep!=d)&(a>d)&(b>d)
 totals['distinct_nondegenerate_long_orbits']+=int(intrinsic.sum())
 elementary=intrinsic&(given[rep]!=0)
 for ax in (d,a,b):
  elementary&=(given[ax]<0)|(given[ax]==points)
 totals['bare_compatible_long_orbits']+=int(elementary.sum())
 eligible=elementary&(~((excluded[d,points]|excluded[a,points]|excluded[b,points]).astype(bool)))
 totals['before_all_hosts']+=int(eligible.sum())
 ok=(possible[d,points]!=0)
 assert np.all(ok[eligible]==(possible[a,points]!=0)[eligible]);assert np.all(ok[eligible]==(possible[b,points]!=0)[eligible])
 survivors=eligible&ok
 totals['supported_long_orbits']+=int(survivors.sum())
 missing=np.flatnonzero(eligible&~ok)
 for t in missing:
  for ax in (d,a[t],b[t]):
   k=int(ax)*n+int(t);new[k//8]|=1<<(k%8)
per=[]
union=bytes(a|b for a,b in zip(new,source))
for d in range(1,n):
 if rep[d]!=d:continue
 before=([int(t)for t in points if t and rep[t]!=d and given[rep[t]]!=0 and all((given[ax]==-1 or given[ax]==t) and excluded[ax,t]==0 for ax in (d,rep[deltas[d,t]],rep[deltas[d,negative[t]]]))] if d in [41,1297,1446,1334] else [])
 if before:per.append([d,len(before),sum(possible[d,t]!=0 for t in before),[t for t in before if not possible[d,t]]])
out={'counts':dict(totals),'input_mask_cells':sum(b.bit_count()for b in source),'possible_cells_any_model':int(possible.sum()),'unsupported_new_cells':sum(x.bit_count()for x in new),'merged_cells':sum(x.bit_count()for x in union),'signed_orbit_cell_union_sha256':sha256(union).hexdigest(),'delta_sha256':sha256(new).hexdigest(),'host_upper_envelope_sha256':sha256(raw).hexdigest(),'selected_direction_support':[[d,a,int(b),q]for d,a,b,q in per]}
assert totals['before_all_hosts']-totals['supported_long_orbits']==out['unsupported_new_cells']//3
print(json.dumps({k:v for k,v in out.items()if k!='selected_direction_support'},indent=2));print([(d,a,b)for d,a,b,_ in per])
(path/'delta.bin').write_bytes(new);(path/'upper.bin').write_bytes(raw);(path/'union.bin').write_bytes(union);(path/'whole-science.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
