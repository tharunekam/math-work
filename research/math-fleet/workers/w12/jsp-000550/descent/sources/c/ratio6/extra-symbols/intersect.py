import ast
import functools
import itertools
import json
import operator
import sys
from pathlib import Path

lines = Path(sys.argv[1]).read_text().splitlines()
def rows(prefix):
    return [ast.literal_eval(row[len(prefix):]) for row in lines if row.startswith(prefix)]
def xor_sum(mask, values):
    return functools.reduce(operator.xor, (c for k, c in enumerate(values) if mask >> k & 1), 0)
def span(basis):
    return {xor_sum(mask, basis) for mask in range(1 << len(basis))}

records = rows('CUBIC LOCAL ')
assert len(records) == 22
assert rows('EXACT TAG RELATION ') == [[240, 2]]
rank, size, characters = rows('COHOMOLOGY ')[0]
assert rank == 8 and size == 9
kernel = {m for m in range(512) if all(not(sum(c for i,c in enumerate(row[-1]) if m>>i&1)%2)
                                        for row in characters)}
assert kernel == {0,240}
results = {}
for target,selmer_basis in [(0,[1,2,304]),(43,[1,4,8,304])]:
    lower, upper = set(range(512)), set(range(512))
    partial = []
    for p, place, factors, columns, first, second in records:
        subgroup = (first if target == 0 else second)[0]
        allowed = {m for m in range(512) if xor_sum(m, columns) in subgroup}
        lower &= allowed
        if len(subgroup) == 2**(factors-1):
            upper &= allowed
        else:
            partial.append([p,place,factors-1,len(subgroup)])
    assert lower == upper == span(selmer_basis+[240])
    results[str(target)] = {'basis_masks_mod_relation_240':selmer_basis, 'dimension':len(selmer_basis),
                            'coefficient_masks_in_nine_presentations':len(upper),'partial_local_images':partial}
assert [[p,n,m] for p,n,m in rows('LOCAL SYMBOLS ')] == [[3,4,[0]],[7,10,[0]],[71,18,[0]]]
assert [v[1] for v in rows('FIXED GOOD ')] == [0]*5
print(json.dumps({'generated_global_dimension':8,'unique_binary_relation':240,
                  'intersections':results,'common_new_class':304},sort_keys=True,indent=2))
