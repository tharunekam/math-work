"""Verify every additional line exclusion by the symmetric bare incidence tableau."""
from base64 import b64decode
from hashlib import sha256
from importlib.util import spec_from_file_location,module_from_spec
from itertools import combinations
from pathlib import Path
import argparse,json,sys,zlib
sys.dont_write_bytecode=True
here=Path(__file__).resolve().parent
spec=spec_from_file_location('geo',here/'verify-nonvector-fragments.py');g=module_from_spec(spec);spec.loader.exec_module(g)
add,sub,check=g.add,g.sub,g.check;N=2187
def load(name):return g.load(here/name)
def dec(x):return zlib.decompress(b64decode(x,validate=True))
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('--verified-memberships',type=Path,required=True);p.add_argument('--report',type=Path,required=True);p.add_argument('--witnesses',type=Path,required=True);p.add_argument('--prior',action='append',type=Path,required=True);a=p.parse_args();cells=a.verified_memberships.read_bytes()
 rows=g.checked_rows(load('direct-census.json'),load('bare-unconditional-merged-planes.json'),load('nonvector-fragments.json'))
 report=g.load(a.report);proof=g.load(a.witnesses)
 check(sha256(cells).hexdigest()==report['input_incidence_sha256'] and len(cells)==N*len(rows),'Wrong membership data')
 raw=dec(proof['bytes_zlib_base64']);check(sha256(raw).hexdigest()==proof['sha256'] and len(raw)==5*proof['orbits'],'Wrong proof data')
 old=[dec(g.load(x)['bitmask_zlib_base64']) for x in a.prior]
 mask=bytearray(len(old[0]));pairs=[(i,j) for j in range(27) for i in range(j)];shorts=[];r1446=0
 for offset in range(0,len(raw),5):
  k=int.from_bytes(raw[offset:offset+5],'little');k,h=divmod(k,4096);f,xy=divmod(k,512)
  check(cells[f*N+h]==2,'Point was not proven outside its physical fragment')
  F=rows[f][1];x,y=(F[i] for i in pairs[xy]);triangle=(x,y,h);t=add(x,add(y,h))
  arms={min(sub(u,v),sub(v,u)) for u,v in combinations(triangle,2)}
  check(len(arms)==(3 if t else 1),'Invalid geometry line')
  if t==0:shorts.append([next(iter(arms)),f,x,y,h])
  for d in arms:
   pos=d*N+t;b=1<<(pos%8)
   check(not any(m[pos//8]&b for m in (*old,mask)),'Redundant line')
   mask[pos//8]|=b
   r1446+=int(d==1446)
 check(mask==dec(report['bitmask_zlib_base64']) and sha256(mask).hexdigest()==report['bitmask_sha256'],'Mask differs')
 check(sorted(shorts)==report['new_shorts'] and r1446==report['r1446'],'Wrong consequences')
 print(json.dumps({'orbits':len(raw)//5,'cells':sum(x.bit_count() for x in mask),'shorts':[x[0] for x in sorted(shorts)],'r1446':r1446,'mask_sha256':report['bitmask_sha256']}))
if __name__=='__main__':main()
