"""Choose and independently check a covering subset of the six-site obstructions."""
from collections import Counter
from pathlib import Path
import argparse
import hashlib
import json

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('constraints',type=Path)
parser.add_argument('out',type=Path)
a=parser.parse_args()
constraints={frozenset(map(int,line.split())) for line in a.constraints.read_text().splitlines()}
if not constraints or any(not row for row in constraints):raise ValueError('missing or empty covering constraint')
# Singleton constraints are forced. Each later choice covers the largest number
# of remaining concrete types. Remove any choice subsequently made redundant.
chosen={next(iter(row)) for row in constraints if len(row)==1}
remaining={row for row in constraints if row.isdisjoint(chosen)}
while remaining:
    popularity=Counter(i for row in remaining for i in row)
    pick=max(popularity,key=lambda i:(popularity[i],-i));chosen.add(pick)
    remaining={row for row in remaining if pick not in row}
for i in sorted(chosen,reverse=True):
    if all(row & (chosen-{i}) for row in constraints):chosen.remove(i)
if not all(row&chosen for row in constraints):raise ValueError('uncovered completion')
result={'number_of_constraints':len(constraints),'forced':sorted(next(iter(row)) for row in constraints if len(row)==1),'chosen_ids':sorted(chosen),'input_sha256':hashlib.sha256(a.constraints.read_bytes()).hexdigest()}
a.out.write_text(json.dumps(result,indent=2)+'\n')
print(f'{len(chosen)} six-site patterns cover all {len(constraints)} constraints; {len(result["forced"])} forced singleton sets')
