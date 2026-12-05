"""Emit a bounded evaluator for the verified 444-row search using sixteen-row arrays."""
import argparse
import hashlib
from pathlib import Path
import re

p=argparse.ArgumentParser(description=__doc__)
p.add_argument('input',type=Path)
p.add_argument('out',type=Path)
a=p.parse_args()
rows=a.input.read_bytes()
if hashlib.sha256(rows).hexdigest()!='5041b08e20213ad39d746d3ec41385c806c9754aa90c59929df756f0d55b695a':
    p.error('input must be the immutable singleton table')
d=a.out;d.mkdir(exist_ok=True,parents=True)
base='W243ReplayRules'
rules=Path(__file__).with_name('CoreReplay.lean.in').read_text()+'\nend W243SingleVertex\n'
(d/(base+'.lean')).write_text(rules)
decls=re.findall(r'^private def certRow(\d+) : QuotientRow :=\n  (⟨[^\n]+⟩)',rows.decode(),re.M)
assert list(map(lambda el:int(el[0]),decls))==list(range(444))
blocks=[];names=[];checks=[]
for first in range(0,444,16):
    upper=min(444,first+16)
    mod=f'W243Numbers{first}';blocks.append(mod)
    data=f'import {base}\nnamespace W243SingleVertex\n'
    for i,literal in decls[first:upper]:
        data+=f'private noncomputable def certRow{i} : QuotientRow :=\n  {literal}\n'
    data+=f'noncomputable def shard{first} : Array QuotientRow := #['+','.join(f'certRow{i}' for i in range(first,upper))+']\nend W243SingleVertex\n'
    (d/(mod+'.lean')).write_text(data)
    names.append(f'  | {first//16} => (shard{first}).getD (i % 16) default\n')
    chunk=f'W243Result{first}';checks.append(chunk)
    data='import W243NumberedDB\nnamespace W243SingleVertex\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'
    for i in range(first,upper):
        data+=f'private theorem at{i} : rowOK singletonDB {i} = true := by decide\n'
    data+=f'theorem from{first} (i : Nat) (lo : {first} ≤ i) (hi : i < {upper}) : rowOK singletonDB i = true := by\n'
    def cases(left,right,indent):
        if right==left+1:
            return [indent+f'have eq : i = {left} := by omega',indent+'subst i',indent+f'exact at{left}']
        middle=(left+right)//2
        lines=[indent+f'by_cases before{middle} : i < {middle}']
        for x,y in [(left,middle),(middle,right)]:
            chunkLines=cases(x,y,indent+'  ')
            chunkLines[0]=indent+'· '+chunkLines[0][len(indent)+2:]
            lines+=chunkLines
        return lines
    data+='\n'.join(cases(first,upper,'  '))+'\nend W243SingleVertex\n'
    (d/(chunk+'.lean')).write_text(data)
bridge='W243NumberedDB'
body=''.join('import '+m+'\n' for m in blocks)+'\nnamespace W243SingleVertex\nnoncomputable def singletonDB (i : Nat) : QuotientRow :=\n  match i / 16 with\n'+''.join(names)+'''  | _ => default

private noncomputable def corruptRoot (moves : List (Nat × Nat × Nat)) (i : Nat) : QuotientRow :=
  if i = 443 then {singletonDB i with transitions := moves} else singletonDB i

set_option maxRecDepth 100000
example : rowOK (corruptRoot []) 443 = false := by decide
example : rowOK (corruptRoot [(0,886,0)]) 443 = false := by decide
example : rowOK (corruptRoot [(0,1,0)]) 443 = false := by decide
end W243SingleVertex
'''
(d/(bridge+'.lean')).write_text(body)
last='W243AllRows';s=''.join('import '+m+'\n' for m in checks)+'\nnamespace W243SingleVertex\n'
s+='theorem all_singleton_rows_verified (i : Nat) (bound : i < 444) : rowOK singletonDB i = true := by\n'
for first in range(0,444,16):
    upper=min(444,first+16)
    if upper<444:s+=f'  by_cases below{upper} : i < {upper}\n  · exact from{first} i (by omega) below{upper}\n'
    else:s+=f'  exact from{first} i (by omega) bound\n'
s+='\n#print axioms all_singleton_rows_verified\n#print axioms selections_complete\nend W243SingleVertex\n'
(d/(last+'.lean')).write_text(s)
(d/'modules.txt').write_text('\n'.join([base,*blocks,bridge,*checks,last])+'\n')
