"""Read verified global-incidence binary truth values and emit fresh missing line-orbit cells."""
import argparse
from base64 import b64encode
from hashlib import sha256
from importlib.util import spec_from_file_location,module_from_spec
from pathlib import Path
import json,sys,zlib
sys.dont_write_bytecode=True
H=Path(__file__).resolve().parent
sp=spec_from_file_location('bose',H/'bose-plane-forbidden.py');b=module_from_spec(sp);sp.loader.exec_module(b)
N=b.N;add,sub,neg,rep=b.add,b.minus,b.neg,b.rep
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('--membership',required=True,type=Path);p.add_argument('--work',required=True,type=Path);p.add_argument('--additional-mask',action='append',type=Path,default=[]);a=p.parse_args();w=a.work;w.mkdir(exist_ok=True,parents=True)
 rows,D,full,ns,prior=b.roots();ns.update({443,326,1058});cells=a.membership.read_bytes();assert len(cells)==len(rows)*N
 masks=[b.read_mask(H/n) for n in ('nonvector-forbidden-sums.json','bose-forbidden-sums.json','pencil-forbidden-sums.json')]
 for m in a.additional_mask:
  masks.append(b.read_mask(m))
 old=bytearray(len(masks[0]))
 for m in masks:
  for j,v in enumerate(m):old[j]|=v
 new=bytearray(len(old));packed=bytearray();shorts=[]
 for f,(_,F,_) in enumerate(rows):
  data=cells[f*N:(f+1)*N];forbidden=[h for h,s in enumerate(data) if s==2]
  for j,y in enumerate(F):
   for i,x in enumerate(F[:j]):
    d=rep[sub(x,y)]
    if d in D:continue
    pos=add(x,y);xy=j*(j-1)//2+i
    for h in forbidden:
     t=add(pos,h)
     if t in (d,neg[d]) or b.in_mask(old,d,t) or b.in_mask(new,d,t):continue
     arms={d,rep[add(t,d)],rep[sub(t,d)]}
     if any((a in D and D[a]!=t) or (a,t) in prior or (t==0 and a in ns) for a in arms):continue
     for r in arms:
      k=r*N+t;new[k//8]|=1<<(k%8)
     if t==0:shorts.append([d,f,x,y,h])
     packed.extend((((f<<9|xy)<<12)|h).to_bytes(5,'little'))
 report={'sample':323,'input_incidence_sha256':sha256(cells).hexdigest(),'geometric_outside_cells':cells.count(2),
         'previous_mask_sha256':sha256(old).hexdigest(),'new_forbidden_orbits':len(packed)//5,'new_shorts':sorted(shorts),
         'new_cells':sum(x.bit_count() for x in new),'r1446':sum(b.in_mask(new,1446,t) for t in range(N)),
         'bitmask_sha256':sha256(new).hexdigest(),'bitmask_zlib_base64':b64encode(zlib.compress(new,9)).decode('ascii')}
 (w/'global-forbidden-sums.json').write_text(json.dumps(report,separators=(',',':'))+'\n')
 (w/'global-orbits.bin').write_bytes(packed)
 print({k:v for k,v in report.items() if k!='bitmask_zlib_base64'})
if __name__=='__main__':main()
