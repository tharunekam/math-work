"""Emit a direct Lean proof of a named reflected case from the dependency-trimmed geometric hints."""
from pathlib import Path
import argparse,json,lzma
p=argparse.ArgumentParser(description=__doc__);p.add_argument('witness',type=Path);p.add_argument('id',type=int);p.add_argument('out',type=Path);a=p.parse_args()
ss=json.loads(lzma.decompress(a.witness.read_bytes()))['P'+str(a.id)]
ops=[];units=[]
def numbers(xs):return '['+','.join(map(str,xs))+']'
def flush():
    if units:ops.append('.units '+numbers(units));units.clear()
for item in ss:
    tag,lit,*ids=item
    if tag=='F':
        flush();code=2*(abs(lit)-1)+int(lit>0);ops.append(f'.forced {code} '+numbers(ids))
    elif tag=='X':units.append(lit);flush()
    else:units+=ids
name='Probe'+str(a.id)
msg=f'''import ProbeRules
namespace W40{name}
open W40ProbeRules W40GuardedRows W40PairData W40Rules W40Reflection W40Coloring W40FullPairs
def ops : List Operation := [{','.join(ops)}]
abbrev p := cube (left (record {a.id}))
abbrev q := cube (right (record {a.id}))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
def closed : PLift ((evaluate rankedRow ops (seed (given p q))).isNone = true) := ⟨by decide +kernel⟩
theorem target {{h : Coloring}} (a : Holds h p) (b : Holds (mirror h) q) : Target h := geometric closed.down a b
end W40{name}
#print axioms W40{name}.target
'''
(a.out/(name+'.lean')).write_text(msg)
