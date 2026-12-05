"""Serialize the five verified missing-line masks for conditional fixed-class stabilizer proofs."""
from base64 import b64decode
from importlib.util import module_from_spec,spec_from_file_location
from pathlib import Path
import argparse,zlib,hashlib,sys
sys.dont_write_bytecode=True
H=Path(__file__).resolve().parent;sp=spec_from_file_location('g',H/'verify-nonvector-fragments.py');g=module_from_spec(sp);sp.loader.exec_module(g)
def main():
 p=argparse.ArgumentParser();p.add_argument('--work',type=Path,required=True);a=p.parse_args();a.work.mkdir(exist_ok=True,parents=True)
 names=('nonvector','bose','pencil','symmetric','implication')
 raw=bytearray((2187*2187+7)//8)
 for name in names:
  j=g.load(H/(name+'-forbidden-sums.json'));m=zlib.decompress(b64decode(j['bitmask_zlib_base64']));g.check(hashlib.sha256(m).hexdigest()==j['bitmask_sha256'],'mask digest')
  for i,b in enumerate(m):raw[i]|=b
 for r in g.load(H/'bare-unconditional-merged-planes.json')['facts']:
  for d in r['required_signed_differences']:
   u=min(d,g.neg[d])*2187+r['possible_line_sum'];raw[u//8]|=1<<(u%8)
 (a.work/'combined.mask').write_bytes(raw)
 D=g.relations.geometry(g.load(H/'direct-census.json')['sample_record'])
 ns=set(g.load(H/'nonvector-forbidden-sums.json')['nonshort_inputs_including_native_arms'])|{443,326,1058,484}
 with (a.work/'geometry.txt').open('w') as f:
  f.write(' '.join(str(D.get(d,-1)) for d in range(2187))+'\n')
  f.write(' '.join(str(int(min(d,g.neg[d]) in ns)) for d in range(2187))+'\n')
 print(len(ns),'known nonshort directions, mask',hashlib.sha256(raw).hexdigest())
if __name__=='__main__':main()
