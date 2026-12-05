from pathlib import Path
import json,hashlib,re
b=Path(__file__).resolve().parent;h=b.parent/'w99fixed17/frontier/dual/mixed/after103';rows=json.loads((h/'budget47-table.json').read_text())['exceptions']
def chunks(rows):
 lines=[];names=[]
 for i in range(0,len(rows),32):
  name=f'extraBlock{i//32}';names.append(name)
  lines.append(f'def {name} : Array (Nat × Nat) := #['+','.join(f'({p},{d})' for p,d in rows[i:i+32])+']')
 def tree(xs):
  if len(xs)==1:return xs[0]
  mid=len(xs)//2;return '('+tree(xs[:mid])+' ++ '+tree(xs[mid:])+')'
 lines.append('def extraEntries : Array (Nat × Nat) := '+tree(names))
 return '\n'.join(lines)+'\n'
p=next((b/'candidate').glob('*.lean'));s=p.read_text()
idx=s.index('def extraBlock0 ') if 'def extraBlock0 ' in s else s.index('def extraEntries ');end=s.index('def extraFind ',idx);s=s[:idx]+chunks(rows)+s[end:];p.write_text(s)
q=json.loads((b/'guide-statistics.json').read_text());q['new_sha256']=hashlib.sha256(s.encode()).hexdigest();q['new_bytes']=len(s.encode());q['lookup_blocks']=(len(rows)+31)//32;(b/'guide-statistics.json').write_text(json.dumps(q,indent=2)+'\n')
sm=b/'GuidedElaboration.lean';s=sm.read_text();idx=s.index('def extraBlock0 ') if 'def extraBlock0 ' in s else s.index('def extraEntries ');end=s.index('def extraFind ',idx);sm.write_text(s[:idx]+chunks(rows)+s[end:])
# Direct kernel build of the lookup in isolation, including representative first, center, last and miss.
n=next(i for i in range(5,200) if all(k!=i for k,f in rows))
lookup=chunks(rows)+s[s.index('def extraFind ',idx):s.index('#print axioms exploreGuided',idx)]
test='import Init.Data.Array.Lemmas\nimport Init.Data.Nat.Basic\n'+lookup
for k,v in (rows[0],rows[len(rows)//2],rows[-1],[n,None]):
 test+=f'example : extraJump {k} = '+('none' if v is None else 'some '+str(v))+' := by decide +kernel\n'
test+='#print axioms extraJump\n';(b/'HintBlocksSmoke.lean').write_text(test)
print(q['new_sha256'],q['new_bytes'],q['lookup_blocks'],flush=True)
