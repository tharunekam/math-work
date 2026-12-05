"""Generate an ordinary-kernel block of the real, dependency-trimmed prefix-count LRAT."""
from pathlib import Path
import argparse,json,hashlib
p=argparse.ArgumentParser();p.add_argument('cnf',type=Path);p.add_argument('lrat',type=Path);p.add_argument('output',type=Path);p.add_argument('start',type=int);p.add_argument('steps',type=int);opts=p.parse_args()
def mask(c):
    out=0
    for x in c:out|=1<<(2*(abs(x)-1)+int(x>0))
    return out
with opts.cnf.open() as f:
    nbase=int(f.readline().split()[3]);db={i+1:mask(list(map(int,l.split()))[:-1]) for i,l in enumerate(f)}
assert nbase==len(db)
block=[];before=set();known=set()
with opts.lrat.open() as f:
    for ordinal,l in enumerate(f):
        xs=list(map(int,l.split()));g=xs[0];cut=xs.index(0,1);c=mask(xs[1:cut]);hs=xs[cut+1:-1]
        assert g not in db and all(h in db for h in hs)
        if ordinal>=opts.start:
            before.update(h for h in hs if h not in known)
            block.append((g,c,hs));known.add(g)
        db[g]=c
        if len(block)==opts.steps:break
assert len(block)==opts.steps
inputs=sorted(before);rel={g:i for i,g in enumerate(inputs)};masks=[db[g] for g in inputs];hint=[]
for g,c,hs in block:
    hint.append([rel[h] for h in hs]);rel[g]=len(masks);masks.append(c)
B=len(inputs);N=len(block);last=len(masks)-1;name=opts.output.stem
def ls(a):return '['+','.join(map(str,a))+']'
def nat(x):
    if not x:return '0'
    shift=(x&-x).bit_length()-1
    return hex(x>>shift)+(f' <<< {shift}' if shift else '')
text=['import PackedTable','',f'namespace Green17Packed.{name}','open Green17PackedRup',
      'set_option maxHeartbeats 0','set_option maxRecDepth 100000','def rows : Array Nat := #[',',\n'.join('  '+nat(c) for c in masks),']','',
      'def refs : Array (List Nat) := #[',',\n'.join('  '+ls(h) for h in hint),']',
      'def db (i : Nat) := rows[i]?.getD 0',f'def deps (i : Nat) := refs[i-{B}]?.getD []','',
      f'theorem complete : (List.range\' {B} {N}).all (step db deps) = true := by decide +kernel','',
      f'theorem sound (v : Nat → Bool) (opp : ∀ j, v j=true → v (opposite j)=false)',
      f'    (prior : ∀ i, i<{B} → Satisfied v (db i)) :',
      f'    ∀ i, i≤{last} → Satisfied v (db i) := by',
      f'  apply through db deps {B} {last} v opp prior',
      '  intro i lo hi;apply List.all_eq_true.mp complete i;apply List.mem_range\'_1.mpr;constructor <;> omega','',
      '#print axioms complete','#print axioms sound']
if not block[-1][1]:
    text+=['',f'theorem closes (v : Nat → Bool) (opp : ∀ j, v j=true → v (opposite j)=false)',
           f'    (prior : ∀ i, i<{B} → Satisfied v (db i)) : False := by',
           f'  have proved := sound v opp prior {last} (Nat.le_refl _)',
           f'  have empty : db {last}=0 := by decide +kernel',
           '  simpa [empty,Satisfied] using proved','#print axioms closes']
text+=['',f'end Green17Packed.{name}',''];out='\n'.join(text);opts.output.write_text(out)
manifest={'start_ordinal_zero_based':opts.start,'steps':N,'input_rows':B,'input_global_dimacs_ids':inputs,'output_global_dimacs_ids':[q[0] for q in block],'hints':sum(map(len,hint)),'contains_terminal':not block[-1][1],'source_bytes':len(out.encode()),'source_sha256':hashlib.sha256(out.encode()).hexdigest()}
opts.output.with_suffix('.json').write_text(json.dumps(manifest,separators=(',',':'))+'\n')
print({k:manifest[k] for k in ['start_ordinal_zero_based','steps','input_rows','hints','contains_terminal','source_bytes','source_sha256']})
