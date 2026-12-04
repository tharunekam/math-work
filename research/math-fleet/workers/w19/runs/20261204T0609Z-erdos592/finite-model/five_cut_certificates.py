"""Emit independently checkable event words, batched by their first two heights."""
from itertools import product
from pathlib import Path
import sys
import json
from fixed_word_cover import proposal, lean_list

def write_batch(out, high):
    prefix = tuple(1+int(v) for v in divmod(high, 3))
    label = 'W19FiveCutBatch' + str(high)
    dictionary = {}
    rows = []
    for suffix in product(range(1,4), repeat=5):
        x, y = (prefix+suffix)[:4], (prefix+suffix)[4:]
        result = proposal(x,y)
        if result is None:
            raise ValueError((x,y))
        left,right,word=result
        codes = []
        for e in word:
            if e not in dictionary:
                dictionary[e]='move'+str(len(dictionary))
            codes.append(dictionary[e])
        name='case' + ''.join(map(str,x+y))
        rows.append((name,left,right,codes))
    lean=['/- SPDX-License-Identifier: Apache-2.0',
          'Physical certificates for the five-left-cut case, compiled from requested shapes.',
          'The soundness of each event stream is checked by the kernel.','-/',
          'import W19SmallTableLookup','namespace '+label,
          'open W19ExactBoard W19ExactWord W19SmallTableLookup','']
    lean += [f'private def {n} : Event := {e}' for e,n in dictionary.items()]
    for n,l,r,codes in rows:
        lean.append(f'private def {n} : Raw := ({lean_list(l)},{lean_list(r)},{lean_list(codes)})')
    lean+=['private structure Part (n : ℕ) where','  entries : List Raw',
           '  length_eq : entries.length=n','  valid : entries.all (fun e => accepts e.1 e.2.1 e.2.2)=true',
           'private def join {n m : ℕ} (a : Part n) (b : Part m) : Part (n+m) :=',
           '  ⟨a.entries++b.entries,by rw [List.length_append,a.length_eq,b.length_eq],',
           '    by rw [List.all_append,a.valid,b.valid]; rfl⟩']
    parts=[]
    for idx in range(0,len(rows),9):
        name=f'group{idx//9}';parts.append(name)
        lean.extend([f'private def {name} : Part 9 :=',
            '  ⟨'+lean_list([r[0] for r in rows[idx:idx+9]])+',rfl,rfl⟩'])
    while len(parts)>1:
        parts=[f'(join {parts[i]} {parts[i+1]})' if i+1<len(parts) else parts[i] for i in range(0,len(parts),2)]
    lean.extend([f'private def allEntries : Part 243 := {parts[0]}','def entries : List Raw := allEntries.entries',
        'theorem checked : entries.all (fun e => accepts e.1 e.2.1 e.2.2)=true := allEntries.valid',
        'theorem size : entries.length=243 := allEntries.length_eq','end '+label,''])
    (out/(label+'.lean')).write_text('\n'.join(lean))
    (out/(label+'Audit.lean')).write_text(f'import {label}\n#print axioms {label}.checked\n#print axioms {label}.size\n')
    return dict(module=label,profiles=len(rows),unique_events=len(dictionary),maximum_length=max(len(r[-1]) for r in rows))

if __name__=='__main__':
    target=Path(sys.argv[1])
    print(json.dumps([write_batch(target,i) for i in range(9)],indent=2))
