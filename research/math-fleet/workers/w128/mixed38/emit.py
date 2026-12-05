"""Emit separately kernel-certified subtrees and a semantic proof joining them."""
from pathlib import Path
import json

ROOT=Path(__file__).resolve().parent
WINS=['left','core','right']

def render(t):
    tag=t[0]
    if tag=='conflict': return f'(.conflict {t[1]} {t[2]})'
    if tag=='bound': return f'(.pack .{WINS[t[1]]} ['+','.join(f'({a},{d})' for a,d in t[2])+'])'
    return f'(.split {t[1]} {render(t[2])} {render(t[3])})'

def emit(tree):
    parts=[]
    statements=[]
    units=0
    idx=0
    def flush():
        nonlocal units,statements
        if not statements:return
        name=f'MixedPart{len(parts):03}'
        head='import MixedCheck\n\nnamespace FourTermInterval.Mixed38\n\nset_option maxRecDepth 32768\nset_option maxHeartbeats 0\n\n'
        (ROOT/(name+'.lean')).write_text(head+'\n\n'.join(statements)+'\n\nend FourTermInterval.Mixed38\n')
        parts.append(name)
        statements=[]
        units=0
    def size(t):
        return 1 if t[0]!='split' else 1+size(t[2])+size(t[3])
    def go(t,y,z):
        nonlocal idx,units
        n=size(t)
        if n<=24:
            if statements and units+n>150:flush()
            k=idx
            idx+=1
            units+=n
            statements.append(f'private def part{k} : Cert := {render(t)}\n\ntheorem branch{k} : Branch {y} {z} :=\n  sound part{k} _ _ (by decide +kernel)')
            return f'branch{k}'
        i=t[1]
        return f'(split {i} {go(t[2],[i]+y,z)} {go(t[3],y,[i]+z)})'
    joined=go(tree,[],[])
    flush()
    out='\n'.join('import '+p for p in parts)+'''
namespace FourTermInterval.Mixed38

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem combined : Branch [] [] :=
  '''+joined+'''

/-- No selector avoiding four-term progressions on the 38-position interval
can attain all three overlapping cardinality requirements. -/
theorem incompatible {s : Nat → Bool} (hf : Free s 38)
    (left : 18 ≤ count s 0 32) (core : 15 ≤ count s 6 26)
    (right : 18 ≤ count s 6 32) : False := by
  apply combined s hf _ (by simp) (by simp)
  intro w
  cases w
  · exact left
  · exact core
  · exact right

#print axioms incompatible

end FourTermInterval.Mixed38
'''
    (ROOT/'Mixed38.lean').write_text(out)
    print(f'{len(parts)} shards, {idx} subproofs')

if __name__=='__main__':emit(json.loads((ROOT/'build/tree.json').read_text()))
