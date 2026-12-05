"""Check the revised finite exception table directly against the original Lean."""
from pathlib import Path
import hashlib,json,re
b=Path(__file__).resolve().parent
old=next((b.parent/'w99fixed17/frontier/dual/mixed/after103/candidate-v3/proofs').glob('*.lean'))
new=next((b/'candidate').glob('*.lean'))
s0=old.read_text();s1=new.read_text();read=lambda s,a,z:s.split(a,1)[1].split(z,1)[0]
expected=dict((int(n),int(d)) for n,d in re.findall(r'if p == (\d+) then some (\d+)',read(s0,'def extraJump ','def findHint ')))
blocks={int(i):[(int(k),int(d)) for k,d in re.findall(r'\((\d+),(\d+)\)',pairs)] for i,pairs in re.findall(r'^def extraBlock(\d+) : Array \(Nat × Nat\) := #\[(.*)\]$',s1,re.M)}
order=[int(x) for x in re.findall(r'extraBlock(\d+)',read(s1,'def extraEntries : Array (Nat × Nat) := ','def extraFind '))]
got=sum((blocks[j] for j in order),[])
assert len(got)==len(expected)==1394 and list(sorted(expected.items()))==got and len(order)==len(blocks)==44
keys=sorted(set([0,1]+[x+k for x in expected for k in [-1,0,1]]))
def probe(n):
 lo,hi=0,len(got)
 for calls in range(1,17):
  if hi<=lo:return None,calls
  j=(hi+lo)//2;k,d=got[j]
  if n<k:hi=j
  elif n>k:lo=j+1
  else:return d,calls
 return None,16
assert all(probe(x)[0]==expected.get(x) for x in keys)
assert all(1<d<p and p%d==0 for p,d in got)
report={'original_source_sha256':hashlib.sha256(old.read_bytes()).hexdigest(),'source_sha256':hashlib.sha256(new.read_bytes()).hexdigest(),'key_count':len(got),'strictly_sorted_unique':True,'source_array_concatenation':order,'probe_count':len(keys),'max_calls':max(probe(x)[1] for x in keys),'all_returned_divisors_valid':True}
(b/'lookup-replay.json').write_text(json.dumps(report,indent=2)+'\n')
print(len(got),len(keys),report['max_calls'])
