"""Check explicit nonshort affine and Steiner-line implications over independently reconstructed bare plane variables."""
from array import array
from base64 import b64decode
from hashlib import sha256
from importlib.util import spec_from_file_location,module_from_spec
from pathlib import Path
import argparse,json,sys,zlib
sys.dont_write_bytecode=True
H=Path(__file__).resolve().parent;sp=spec_from_file_location('geom',H/'verify-nonvector-fragments.py');g=module_from_spec(sp);sp.loader.exec_module(g);N=2187
def load(name):return g.load(H/name)
def parent_record(path):
 j=g.load(path);raw=zlib.decompress(b64decode(j['data'],validate=True));g.check(sha256(raw).hexdigest()==j['sha256']=='54c402148b05610c3f4ed441c4fb86d6e6fafb27bd0ab0a5e6198cacf7d783a8','wrong verified conditional P1 record');return json.loads(raw)
def main():
 parser=argparse.ArgumentParser(description=__doc__)
 for name in ('groups','initial','steps','expected'):parser.add_argument('--'+name,type=Path,required=True)
 parser.add_argument('--p1-record',type=Path);parser.add_argument('--p1-output',type=Path)
 a=parser.parse_args();raw=a.groups.read_bytes();g.check(sha256(raw).hexdigest()=='ddfe403b4d391148c762bff80bbf104763f29bb373b1ca7c0f6cd0f404781a93','wrong independently checked variable map')
 K=array('I');K.frombytes(raw)
 if sys.byteorder!='little':K.byteswap()
 initial=a.initial.read_bytes();g.check(sha256(initial).hexdigest()=='25603b839ca194c84ee882a831f3f7ec323ee20e20d3667d566f22753925e37f','wrong initial truth assignment')
 D=g.relations.geometry(load('direct-census.json')['sample_record']);ns=set(load('nonvector-forbidden-sums.json')['nonshort_inputs_including_native_arms'])|{443,326,1058}
 status=bytearray(initial);logs=a.steps.read_text().splitlines();P={}
 if a.p1_record:
  J=parent_record(a.p1_record);P={r['point']:set(r['points']) for r in J['replay_all']};rejected=set(J['new_excluded'])
 for row in logs:
  tag,sg,sf,sx,sy,sz=row.split();c,f,x,y,z=map(int,(sg,sf,sx,sy,sz));g.check(status[c]==0,'repeated or previously known false')
  if tag in ('P','J'):
   g.check(a.p1_record and f==2 and c==K[2*N+g.add(x,892)],'unverified P1 label')
   if tag=='P':g.check(x in rejected,'no archived obstruction')
   else:g.check(y in P[x] and status[K[2*N+g.add(y,892)]]==2,'no archived positive conditional implication')
  else:
   A,B,C=(K[f*N+p] for p in (x,y,z));g.check(len({x,y,z})==3,'invalid triple')
   if tag=='A':
    g.check(g.add(x,g.add(y,z))==0 and min(g.sub(x,y),g.sub(y,x)) in ns,'not a forbidden affine triple')
    g.check({v for v in (A,B,C) if status[v]!=1}=={c},'class truth would not include the whole triple')
   elif tag=='L':
    g.check(D[g.sub(x,y)]==g.add(x,g.add(y,z)) and A==B==c and status[C]==2,'prescribed join does not force a false membership')
   else:raise ValueError('unknown rule')
  status[c]=2
 result=bytes(status[v] for v in K);g.check(result==a.expected.read_bytes(),'result differs from physically replayed implications')
 P1=[x for x in range(N) if result[2*N+g.add(x,892)]==2]
 if a.p1_output:
  old=set(J['initial_excluded'])|set(J['new_excluded']) if a.p1_record else set(load('merged-plane-1-outside.json')['excluded_points'])
  a.p1_output.write_text(json.dumps({'registry_index':2,'shift':892,'excluded_count':len(P1),'new_relative_to_input':sorted(set(P1)-old),'excluded_points':P1},separators=(',',':'))+'\n')
 print('Checked',len(logs),'new false classes and',result.count(2),'forbidden cells. P1 contains',len(P1),'excluded points. SHA256',sha256(result).hexdigest())
if __name__=='__main__':main()
