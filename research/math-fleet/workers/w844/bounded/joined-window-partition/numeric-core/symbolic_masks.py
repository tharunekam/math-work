"""Replace every captured bit mask with its literal prefix of original sieve operations."""
from pathlib import Path
import re,json,hashlib
p=Path(__file__).resolve().parent
s=(p/'JoinedTwoSegmentCertificate.lean').read_text()
marker='open W844Large4 Prepared Joined SegmentSplit\n'
shared="""open H2Seg H2Demo H2MiddleSweep

private def roughAfter (y : ℕ) : List ℕ → ℕ → ℕ
  | [], r => r
  | prime :: rest, r => roughAfter y rest (nextR r y prime)

private def maskAfter (A S : ℕ) : List ℕ → ℕ → ℕ
  | [], m => m
  | prime :: rest, m =>
    let shift := (A + (prime+1)/2) % prime
    maskAfter A S rest (m &&& (cpat prime (depthOf S prime) (S+prime) >>> shift))
"""
s=s.replace(marker,marker+shared)
s,rc=re.subn(r'private def rough(\d+) : ℕ := 0x[0-9a-f]+',
 lambda m:'private def rough'+m[1]+' : ℕ := roughAfter 31110 g'+str(int(m[1])-1)+' '+('RLm' if m[1]=='1' else 'rough'+str(int(m[1])-1)),s)
def mask(m):
 j,i=int(m[1]),int(m[2]); a=983040+32768*j
 return f'private def mask{j}_{i} : ℕ := maskAfter {a} 32768 g{i-1} '+('(2^32768-1)' if i==1 else f'mask{j}_{i-1}')
s,mc=re.subn(r'private def mask([01])_(\d+) : ℕ := 0x[0-9a-f]+',mask,s)
assert (rc,mc)==(8,16)
(p/'JoinedSymbolicTwoSegments.lean').write_text(s)
raw=(p/'JoinedTwoSegmentCertificate.lean').read_bytes()
r={'exact_replacement_counts':[rc,mc],'before_bytes':len(raw),'after_bytes':len(s.encode()),'original_sha256':hashlib.sha256(raw).hexdigest(),'derived_sha256':hashlib.sha256(s.encode()).hexdigest(),'unchanged_numeric_assertions':len(re.findall(r'^private noncomputable def check',s,re.M))}
(p/'symbolic-input-summary.json').write_text(json.dumps(r,indent=2)+'\n')
print(r)
