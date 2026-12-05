"""Generate direct numeric RUP rules with compact bit-position numerals and shared clause constants."""
import argparse,hashlib,json
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('cnf',type=Path);p.add_argument('proof',type=Path);p.add_argument('out',type=Path);p.add_argument('start',type=int);p.add_argument('count',type=int);q=p.parse_args()
with q.cnf.open() as f:
 total=int(f.readline().split()[3]);db={i:tuple(map(int,l.split()))[:-1] for i,l in enumerate(f,1)}
assert len(db)==total
all_used=set();steps=[]
with q.proof.open() as f:
 for n,l in enumerate(f):
  parts=list(map(int,l.split()));i=parts[0];pivot=parts.index(0,1);c=tuple(parts[1:pivot]);h=parts[pivot+1:-1]
  assert all(j in db for j in h) and i not in db
  db[i]=c
  if n>=q.start:
   steps.append((i,h));all_used.update(h);all_used.add(i)
  if len(steps)==q.count:break
assert len(steps)==q.count
ids=sorted(all_used);loc={v:k for k,v in enumerate(ids)}
def term(c):
 bits=sorted({2*(abs(x)-1)+int(x>0) for x in c})
 return 'maskBits%['+','.join(map(str,bits))+']'
name=q.out.stem
out=['import PackedRup','import MaskLiteral','',f'namespace Green17Packed.{name}','open Green17PackedRup',
 'set_option maxHeartbeats 0','set_option maxRecDepth 100000','']
for g in ids:out.append(f'private def m{loc[g]} : Nat := '+term(db[g]))
out+=['','def rules : List (Nat × List Nat) := [',',\n'.join('  (m'+str(loc[g])+',['+','.join('m'+str(loc[h]) for h in hs)+'])' for g,hs in steps),']','',
  'theorem checked : rules.all (fun rule => run rule.1 rule.2) = true := by decide +kernel','',
  'theorem valid_rule (v : Nat → Bool) (opp : ∀ j, v j=true → v (opposite j)=false)',
  '    (rule : Nat × List Nat) (mem : rule∈rules) (prior : ∀ r∈rule.2, Satisfied v r) : Satisfied v rule.1 :=',
  '  justified v opp rule.1 rule.2 prior (List.all_eq_true.mp checked rule mem)','','#print axioms checked','#print axioms valid_rule']
if not db[steps[-1][0]]:
 g,roots=steps[-1];ls='['+','.join('m'+str(loc[h]) for h in roots)+']'
 out+=['',f'def finalInputs : List Nat := {ls}',
       'theorem final_root (v : Nat → Bool) (opp : ∀ j, v j=true → v (opposite j)=false)',
       '    (prior : ∀ r∈finalInputs, Satisfied v r) : False := by',
       '  have ok : run 0 finalInputs=true := by decide +kernel',
       '  simpa [Satisfied] using justified v opp 0 finalInputs prior ok','#print axioms final_root']
out+=['',f'end Green17Packed.{name}',''];s='\n'.join(out);q.out.write_text(s)
rece={'start':q.start,'steps':len(steps),'source_bytes':len(s.encode()),'sha256':hashlib.sha256(s.encode()).hexdigest(),'positive_hints':sum(len(h) for _,h in steps),'unique_masks':len(ids),'source_global_ids':ids,'output_global_ids':[g for g,_ in steps],'real_empty':not db[steps[-1][0]]}
q.out.with_suffix('.json').write_text(json.dumps(rece,separators=(',',':'))+'\n');print({k:v for k,v in rece.items() if k not in ('source_global_ids','output_global_ids')})
