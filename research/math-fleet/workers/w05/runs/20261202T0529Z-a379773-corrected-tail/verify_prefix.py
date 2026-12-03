"""Recompute the positive OEIS indexing at the last nonpowerful record."""
import json
from records import records

BOUND = 293388480000
candidates, rows = records(BOUND)
assert len(rows) == 68
assert rows[-1] == (BOUND,(9,5,4,3,1),450)
assert rows[-2] == (161363664000,(7,5,3,3,2),444)
assert BOUND % 11 == 0 and BOUND % 121 != 0
print(json.dumps({'positive_records_through_B':len(rows),'canonical_candidates':candidates,
                  'last_two':rows[-2:],'last_three_nonpowerful':[(i,n) for i,(n,e,_) in enumerate(rows,1) if e[-1]==1][-3:]},indent=2))
