"""Independently compare preserved source and the 42 embedded table rows to the checked JSON."""
from pathlib import Path
import json,re
import hashlib
d=Path(__file__).resolve().parent
origin=(d/'../e107-fleet/final-best/Hybrid-optimized.lean').read_bytes()
plain=(d/'SplitIntegrated.lean').read_bytes()
part=(d/'SplitPartitioned.lean').read_bytes()
assert hashlib.sha256(origin).hexdigest()=='af6d6b48dae8b7fcdbd35a570a155189585e9195ecea82a47cf3abfbc35a88c8'
begin=b'private def splitChainUnpack'
pos=plain.index(begin)
assert plain[:pos]==origin[:origin.index(b'private def complete (i : Fin 990)')]
assert origin[origin.index(b'\n    \x28\x28caseDB selectedBase'):].split(b'\n  apply invalid',1)[1] == plain.split(b'\n  apply invalid',1)[1]
assert plain.split(b'\nprivate def complete (i : Fin 990)')[1].split(b'  have invalid :=')[0].split(b'private instance (i : Fin 990)')[1]==origin.split(b'private instance (i : Fin 990)')[1].split(b'  have invalid :=')[0]
data=json.loads((d/'all-pivots.json').read_bytes());start=plain.index(b'private def splitHints');end=plain.index(b'private def complete',start)
rows=[(int(a),int(b),int(y,16),int(n,16)) for a,b,y,n in re.findall(rb'\| (\d+) => some \((\d+), (0x[0-9a-f]+), (0x[0-9a-f]+)\)',plain[start:end])]
assert len(rows)==len(data['rows'])==42
def unpack(t):return [(t>>(8+14*i))%16384 for i in range(t%256)]
for (a,b,y,n),r in zip(rows,data['rows'],strict=True):
    assert [a,b,unpack(y),unpack(n)]==[r['caseIndex'],r['pivot'],r['trueParents'],r['falseParents']]
assert plain.split(b'set_option maxHeartbeats 0 in\nset_option maxRecDepth 131072 in\nprivate theorem every_case')[0]==part.split(b'private abbrev E107Window')[0]
assert origin.split(b'\ntheorem result :')[1]==part.split(b'\ntheorem result :')[1]
print('Matched 42 indices and pivots, 84 parent lists, all 7630 entries, preexisting matrix/solvers, universal target and registered solution.')
