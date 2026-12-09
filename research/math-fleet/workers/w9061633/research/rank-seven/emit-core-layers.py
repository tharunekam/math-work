"""Emit a factored kernel proof of the enumerator's exact 352 rows.

The producer selects proposed transitions. Lean proves their full equality to
the original pivot operation at every reached state before using a transition.
"""
from collections import defaultdict
from itertools import combinations
from pathlib import Path
import json

root=Path(__file__).resolve().parent
destination=root/'batches'
destination.mkdir(exist_ok=True)
edges=list(combinations(range(6),2))
cells={mask:sum(1<<i for i,(a,b) in enumerate(edges) if mask>>a&1 and mask>>b&1)
       for mask in range(64)}
def qs(mask):
    return [i for i in range(15) if mask>>i&1]
def form(values):
    return json.dumps(values,separators=(',',':'))
def succ(mask):
    return [(row, mask ^ bits) for row,bits in cells.items()
            if bits & (mask & -mask) and bits & mask == bits]
states=defaultdict(set)
def reach(mask,fuel):
    if mask in states[fuel]:
        return
    states[fuel].add(mask)
    if fuel and mask:
        for _,tail in succ(mask):
            reach(tail,fuel-1)
reach(32767,13)
assert sum(map(len,states.values()))==482
intro='namespace E19Seven\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n'
steps={}
for fuel in range(14):
    prev='SevenCoreStep' if fuel==0 else f'SevenCoreLayer{fuel-1:02}'
    doc=[f'import {prev}',intro]
    for mask in sorted(states[fuel]):
        inp=form(qs(mask));tag=f'cached{fuel}_{mask}';lemma='reaches'+tag
        left=f'partitions highSites pairCells {fuel} {inp}'
        if not mask or not fuel:
            result='[[]]' if mask==0 else '[]'
            doc.extend([f'def {tag} : List (List Nat) := {result}',
                        f'theorem {lemma} : {left}={tag} := rfl'])
            continue
        choices=succ(mask)
        if mask not in steps:
            steps[mask]=f'stepMask{mask}'
            alternatives='['+','.join(f'({row},{form(qs(tail))})' for row,tail in choices)+']'
            doc.append(f'theorem {steps[mask]} : successors highSites {qs(mask)[0]} {inp}={alternatives} := by decide +kernel')
        child=fuel-1
        alternatives=' ++ '.join([*(f'(cached{child}_{tail}.map ({row}::·))' for row,tail in choices),'[]'])
        doc.extend([f'def {tag} : List (List Nat) := {alternatives}',
                    f'theorem {lemma} : {left}={tag} := by',
                    f'  rw [expose_step, {steps[mask]}]'])
        expr=' ++ '.join([*(f'((partitions highSites pairCells {child} {form(qs(tail))}).map ({row}::·))'
                              for row,tail in choices),'[]'])
        doc.append('  change '+expr+' = '+tag)
        terms=['reachescached'+str(child)+'_'+str(tail) for _,tail in choices]
        if terms:
            doc.append('  rw ['+', '.join(terms)+'] <;> rfl')
        else:
            doc.append('  rfl')
    doc.append('end E19Seven\n')
    (destination/f'SevenCoreLayer{fuel:02}.lean').write_text('\n'.join(doc))
