"""Generate small Lean modules whose endpoint equalities verify all 117,324 ticks."""
from argparse import ArgumentParser
from hashlib import sha256
import json
from pathlib import Path

p=ArgumentParser()
p.add_argument("--output",type=Path,required=True)
p.add_argument("--ticks",type=int,default=2048)
p.add_argument("--blocks-per-module",type=int,default=6)
args=p.parse_args()
assert 0<args.ticks<=2048 and 1<=args.blocks_per_module<=8
d=args.output;d.mkdir(parents=True,exist_ok=True)
mask=(1<<87868)-1
value=1
target=117324
records=[(0,1)]
for t in range(1,target+1):
    value=((value<<2)^((value<<1)|value))&mask
    if t%args.ticks==0 or t==target:
        records.append((t,value))
manifest={}
def save(name,text):
    out=d/(name+'.lean')
    raw=(text.rstrip()+'\n').encode()
    out.write_bytes(raw)
    manifest[name]={"sha256":sha256(raw).hexdigest(),"bytes":len(raw)}
ns='W51.Gap16Packed.Chain'
prev='Rule30Gap16ChainBase'
save(prev,f"""import Rule30Gap16Packed
namespace {ns}

def cap : Nat := ((1 <<< 87867) <<< 1) - 1
def state0 : Nat := 1
theorem end0 : ticks cap 0 1=state0 := rfl

theorem append_ticks (m a b x : Nat) :
    ticks m (a+b) x = ticks m b (ticks m a x) := by
  induction a generalizing x with
  | zero => simp only [Nat.zero_add,ticks]
  | succ a ih =>
    rw [Nat.succ_add]
    exact ih (advance m x)

end {ns}
""")
for group,first in enumerate(range(1,len(records),args.blocks_per_module),1):
    last=min(len(records)-1,first+args.blocks_per_module-1)
    name=f"Rule30Gap16Chain{group:02}"
    parts=[f'import {prev}\nnamespace {ns}\n']
    for i in range(first,last+1):
        t=records[i-1][0];u,x=records[i];n=u-t
        visibility='' if i==last else 'private '
        parts.extend([f'{visibility}def state{i} : Nat := {hex(x)}',
          'set_option maxRecDepth 64000 in',
          'set_option maxHeartbeats 40000000 in',
          f'private theorem advance{i} : ticks cap {n} state{i-1}=state{i} := by decide +kernel',
          f'{visibility}theorem end{i} : ticks cap {u} 1=state{i} :=',
          f'  (append_ticks cap {t} {n} 1).trans',
          f'    ((congrArg (ticks cap {n}) end{i-1}).trans advance{i})\n'])
    parts.extend([f'#print axioms end{last}',f'end {ns}'])
    save(name,'\n'.join(parts));prev=name
last=len(records)-1
name="Rule30Gap16Singleton"
save(name,f"""import {prev}

namespace {ns}

private def checkRow (x : Nat) : Bool :=
  let y := ticks cap 16 x
  let z := ticks cap 16 y
  (x % (1 <<< 87867) == y % (1 <<< 87867)) && (x == z) &&
    (x.testBit 87867 != y.testBit 87867)

private theorem finish (t x : Nat) (h : ticks cap t 1 = x)
    (ok : checkRow x = true) : verifies 16 87867 t = true := by
  change checkRow (ticks cap t 1) = true
  exact (congrArg checkRow h).trans ok

set_option maxRecDepth 64000 in
set_option maxHeartbeats 40000000 in
private theorem final_mask : checkRow state{last} = true := by decide +kernel

/-- The actual singleton reaches an exact 32-tick repeat through bit 87,867,
with just the highest bit changing at 16 ticks. -/
theorem sixteen : verifies 16 87867 117324 = true :=
  finish 117324 state{last} end{last} final_mask

#print axioms sixteen
end {ns}
""")
(d/'manifest.json').write_text(json.dumps({'spacing':16,'depth':87867,'endpoint':target,'ticks_per_block':args.ticks,
    'blocks':len(records)-1,'blocks_per_module':args.blocks_per_module,'sources':manifest},indent=2)+'\n')
print(len(records)-1,len(manifest),sum(x['bytes'] for x in manifest.values()))
