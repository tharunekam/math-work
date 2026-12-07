"""Generate a byte-bounded exact stock source with smaller prime groups on hard rows."""
from pathlib import Path
import argparse,re,subprocess,sys,hashlib,json
p=Path(__file__).resolve().parent
parser=argparse.ArgumentParser()
parser.add_argument('destination',type=Path)
parser.add_argument('groups',nargs='+',help='segment and 48-prime group, for example 0_2')
args=parser.parse_args()
target=json.loads((p/'measured-input.json').read_text())['target']
s=(p/'plane-segmented'/target).read_text()
ns='W844MiddleSlice4_1.SegmentSplit';end='end '+ns+'\n';assert s.count(end)==1
conc=(p/'BlockConcatenate.lean').read_text().split('namespace '+ns+'\n',1)[1].split(end,1)[0].strip()
s=s.replace(end,conc+'\n\n'+end)
marker='namespace W844MiddleSlice4_1.RowCertificate\nopen W844Large4 Prepared Joined SegmentSplit\n'
assert s.count(marker)==1
helper="""
private def intermediateRough (primes : List Nat) (r : Nat) : Nat :=
  primes.foldl (fun prev prime => H2MiddleSweep.nextR prev 31110 prime) r

private def intermediateMask (A : Nat) (primes : List Nat) (m : Nat) : Nat :=
  primes.foldl (fun prev prime =>
    let phase := (A + (prime + 1)/2) % prime
    prev &&& (H2Seg.cpat prime (H2Demo.depthOf 32768 prime) (32768+prime) >>> phase)) m
"""
s=s.replace(marker,marker+helper)
rows=[]
for group in args.groups:
 j,i=map(int,group.split('_'));nm=f'Sub{j}_{i}'
 subprocess.run([sys.executable,p/'subdivide_group.py',str(j),str(i),'--chunk','6'],check=True,capture_output=True)
 raw=(p/(nm+'Values.lean')).read_text().split('open W844MiddleSlice4_1.W844Large4 W844MiddleSlice4_1.SegmentSplit\n',1)[1].split('end W844',1)[0]
 nums=json.loads((p/(nm+'-modules.json')).read_text())['totals'];n=len(nums)
 ps=[re.search(rf'^def primes{k} : List Nat := (\[.*\])$',raw,re.M)[1] for k in range(n)]
 A=983040+32768*j
 def r(k):return ('RLm' if i==0 else f'rough{i}') if k==0 else (f'rough{i+1}' if k==n else f'r{k}')
 def m(k):return ('(2^32768-1)' if i==0 else f'mask{j}_{i}') if k==0 else (f'mask{j}_{i+1}' if k==n else f'm{k}')
 parts=[]
 for k in range(n):
  parts.append(f'private def primes{k} : List Nat := {ps[k]}')
  if k+1<n:
   parts.append(f'private def r{k+1} := intermediateRough primes{k} {r(k)}')
   parts.append(f'private def m{k+1} := intermediateMask {A} primes{k} {m(k)}')
  orig=(p/(nm+f'unit{k}.lean')).read_text().split('set_option maxRecDepth',1)[1].split('end W844',1)[0].strip()
  parts.append('set_option maxRecDepth '+orig.replace('noncomputable def unit','private noncomputable def unit'))
 glue=(p/(nm+'Full.lean')).read_text().split('open W844MiddleSlice4_1.W844Large4 W844MiddleSlice4_1.SegmentSplit\n',1)[1].split('end W844',1)[0].strip().replace('theorem join','private theorem join')
 parts.append(glue)
 namespace=f'Micro{j}_{i}'
 nested='namespace '+namespace+'\n'+'\n\n'.join(parts)+'\nend '+namespace+'\n\n'
 start=f'private noncomputable def check{j}_{i} :';ind=s.index(start);lo=s.rindex('set_option maxRecDepth ',0,ind);hi=s.index('\n',ind);wall=s[ind:hi]
 assert wall.count('⟨by decide +kernel⟩')==1
 wall=wall.replace('⟨by decide +kernel⟩','⟨'+namespace+'.registered_group⟩')
 s=s[:lo]+nested+wall+s[hi:]
 rows.append({'segment':j,'group':i,'operand_count':sum(len(q.removeprefix('[').removesuffix(']').split(',')) for q in ps),'micro_groups':n,'contributions':nums})
args.destination.parent.mkdir(parents=True,exist_ok=True)
args.destination.write_text(s)
b=s.encode();assert len(b)<=524288
(p/'micro-source-map.json').write_text(json.dumps({'target':target,'groups':rows,'source_sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'scope':'Independent private implementation of the same registered two-segment interval.'},indent=2)+'\n')
print(len(b),hashlib.sha256(b).hexdigest())
