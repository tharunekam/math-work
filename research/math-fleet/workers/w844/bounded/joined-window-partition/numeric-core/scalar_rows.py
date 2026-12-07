"""Prepare the original 88 segment certificates as scalar prime-group contributions."""
from pathlib import Path
import argparse,json,hashlib,re
p=Path(__file__).resolve().parent
ap=argparse.ArgumentParser();ap.add_argument('--width',default=24,type=int);ap.add_argument('--quick',action='store_true');args=ap.parse_args()
env={'__file__':str(p/'row_numbers.py')};s=(p/'row_numbers.py').read_text().split('rows=[]')[0].replace('(ix+1)%48==0','True');exec(s,env)
primes=env['nums']['MLm'];groups=[primes[i:i+args.width] for i in range(0,len(primes),args.width)];ends=[];t=0
for ps in groups:t+=len(ps);ends.append(t)
canonical=(p.parent/'fixed-plane-repair'/'proofs/OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H4.R1.H3.R1.H1.lean').read_text()
checkpoints=[[int(x) for x in q] for q in re.findall(r'private theorem delta(\d+) : W844MiddleSlice4_1.W844Large4.runL (\d+) (\d+) (\d+) = \((-?\d+) : ℤ\)',canonical)]
assert len(checkpoints)==30 and sum(q[2] for q in checkpoints)==88
header='module\npublic import ScalarBlockChain\n\n@[expose] public section\nnamespace W844MiddleSlice4_1.ScalarRows\nopen W844Large4 ScalarBlockChain\n'
defs=[]
for k,ps in enumerate(groups):defs.append(f'def p{k} : List Nat := ['+','.join(map(str,ps))+']')
defs+=['def groups : List (List Nat) := ['+','.join(f'p{k}' for k in range(len(groups)))+']',
'''def origin (S : Nat) : Boundary := ⟨RLm,2^S-1,false⟩

def entry (S A : Nat) : Nat → Boundary
  | 0 => origin S
  | i+1 => forward 30110134441897 31110 A S (entry S A i) (groups[i]!)

noncomputable abbrev Gate (S A i : Nat) (v : Int) : Prop :=
  score 30110134441897 31110 A S PLm NLm (entry S A i) (groups[i]!) = v

noncomputable abbrev raw (S A : Nat) : Int :=
  Joined.evaluate 31110 A S (Prepared.rows 30110134441897 31110 S PLm NLm MLm RLm) (2^S-1)
''']
# Avoid an Inhabited List instance from indexing the big integer elements.
main_end='end W844MiddleSlice4_1.ScalarRows\n'
(p/'ScalarRows.lean').write_text(header+'\n\n'.join(defs)+'\n'+main_end)
def calculate(A,S):
 total,states=env['run'](A,S)
 acc=[0]+[states[min(k,len(states)-1)][3] for k in ends]
 vals=[b-a for a,b in zip(acc,acc[1:])];assert sum(vals)==total
 return {'A':A,'S':S,'values':vals,'sum':total,'stop_before':len(states)-1}
rows=[];chunks=[]
for end,S,n,A,total in checkpoints:
 if args.quick and A!=983040:continue
 chain=[calculate(A+k*S,S) for k in range(n)];assert sum(x['sum'] for x in chain)==total,(A,total)
 chunks.append({'A':A,'S':S,'n':n,'sum':total,'end':end});rows.extend(chain)
options='set_option maxRecDepth 200000 in\nset_option maxHeartbeats 4000000 in\n'
forms=[]
for j,row in enumerate(rows):
 S,A=row['S'],row['A'];values=row['values'];parts=[]
 for i,v in enumerate(values):
  parts.append(options+f'private noncomputable def c{j}_{i} : PLift (Gate {S} {A} {i} ({v})) := ⟨by decide +kernel⟩')
 plan='['+','.join(f'(p{i},({v}))' for i,v in enumerate(values))+']'
 ps='⟨'+', '.join(f'c{j}_{i}.down' for i in range(len(values)))+', trivial⟩'
 parts.append(options+f'theorem s{A} : raw {S} {A} = ({row["sum"]} : Int) :=\n  collect 30110134441897 31110 {A} {S} PLm NLm (origin {S})\n    {plan} {ps}')
 forms.append('\n\n'.join(parts))
prefix='ScalarQuick' if args.quick else 'ScalarFull'
text=f'module\npublic import ScalarRows\n\n@[expose] public section\nnamespace W844MiddleSlice4_1.ScalarRows\nopen ScalarBlockChain W844Large4\n'+'\n\n'.join(forms)+'\n'+main_end
(p/(prefix+'.lean')).write_text(text)
(p/(prefix+'.json')).write_text(json.dumps({'width':args.width,'groups':groups,'checkpoints':chunks,'rows':rows,'source_sha256':hashlib.sha256(text.encode()).hexdigest(),'source_bytes':len(text.encode()),'canonical_template_sha256':hashlib.sha256(canonical.encode()).hexdigest(),'scope':'Each scalar sum is enumerated independently; only native receipts may establish a formal result.'},indent=2)+'\n')
print(prefix,len(rows),'segments,',sum(len(x['values']) for x in rows),'scalar equalities,',len(text.encode()),'UTF8 bytes')
