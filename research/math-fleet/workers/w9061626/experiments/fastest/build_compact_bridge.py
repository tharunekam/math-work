"""Replace duplicate public rank words by direct indices into the canonical tables."""
import gzip
import hashlib
import json
from pathlib import Path
import re
import sys

p=Path(__file__).resolve().parent
archive=json.load(gzip.open(p.parent/'audit-next-readonly/a325480-lean.gz','rt'))['parent']
raw=archive.encode()
assert hashlib.sha1(f'blob {len(raw)}\0'.encode()+raw).hexdigest()=='2bff8a28cb590e031ab430bd820a8417b4790112'
rows={}
for q,values in re.findall(r'private def tables(\d+) : List .*? :=\s*\[(.*?)\]',archive,re.S):
    rows[int(q)]=[int(m) for m,_,_ in re.findall(r'\((\d+),\s*(\d+),\s*(\d+)\)',values)]
inp=Path(sys.argv[1]) if len(sys.argv)>1 else next((p/'alternative/proofs').glob('*.lean'))
target=Path(sys.argv[2]) if len(sys.argv)>2 else p/'compact-alternative/proofs'/inp.name
text=inp.read_text()
a,b=text.index('private def rankTable'),text.index('private def options')
orig=text[a:b]
owners=[];active={}
for line in orig.splitlines():
    if match:=re.fullmatch(r'  \| (\d+), modulus => match modulus with',line):
        prime=int(match[1]);owners.append(prime);active[prime]=[]
    if match:=re.fullmatch(r'    \| (\d+) => \((\d+), (0x[0-9a-f]+)\)',line):
        active[prime].append(int(match[1]))
assert len(owners)==11 and sum(map(len,active.values()))==290
out=['private def rankIndex : Nat → Nat → Nat']
for q in owners:
    out.append(f'  | {q}, modulus => match modulus with')
    for m in active[q]:out.append(f'    | {m} => {rows[q].index(m)}')
    out.append('    | _ => 255')
out+=['  | _, _ => 255','',
      'private def rankTable (p m : Nat) : Nat × Nat :=',
      '  let entry := (tablesFor p).getD (rankIndex p m) (0,0,0)',
      '  entry.2','']
text=text[:a]+'\n'.join(out)+'\n'+text[b:]
key='remainingGap divisorChoices checkedRanks'
assert text.count(key)==1
text=text.replace(key,'remainingGap divisorChoices tablesFor checkedRanks')
target.parent.mkdir(parents=True,exist_ok=True)
target.write_text(text)
print(len(text.encode()),hashlib.sha256(text.encode()).hexdigest())
