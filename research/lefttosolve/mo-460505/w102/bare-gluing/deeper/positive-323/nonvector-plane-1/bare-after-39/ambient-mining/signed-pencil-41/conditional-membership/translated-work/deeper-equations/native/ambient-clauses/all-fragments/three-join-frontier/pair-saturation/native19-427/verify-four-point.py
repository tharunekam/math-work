"""Verify the physical four-point contradiction for the specimen-323 native pair 427/870."""
from hashlib import sha256
from pathlib import Path
import json
import sys

N = 2187
def sub(x,y):
    return sum(((x//k-y//k)%3)*k for k in (1,3,9,27,81,243,729))
ledger = Path(sys.argv[1]).read_bytes()
assert len(ledger)==3481*N
digest=sha256(ledger).hexdigest()
assert digest=='312e3b238929a37fd53649503901a6cc3d7dde8ab8b27261344360d0348b8a50'
f,g,shift=20,33,4
inside=[4,1442,1536,1833]
assert len(set(inside))==4
common=[[x,sub(x,shift)] for x in inside]
for x,y in common:
    assert ledger[f*N+x]==ledger[g*N+y]==1
x=0;y=sub(x,shift)
assert ledger[f*N+x]==1 and ledger[g*N+y]==2
print(json.dumps({'specimen':323,'native_pair':[[19,427],[33,870]],'marked_planes':[f,g],'translation':shift,'four_common_points':common,'inside_left_exterior_right':[x,y],'ledger_sha256':digest,'result':'native pair excluded'},sort_keys=True))
