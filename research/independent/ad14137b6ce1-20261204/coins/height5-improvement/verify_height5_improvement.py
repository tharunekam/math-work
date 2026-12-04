"""Replay the improved finite gates, retaining the archived dimension-19 tail."""
from pathlib import Path
from fractions import Fraction as F
import hashlib
import json
import search_height5 as core

HERE = Path(__file__).resolve().parent
data = json.loads((HERE/'selected.json').read_text())
rooms = {int(s): F(v) for s, v in data['room'].items()}
checks = []
for row in data['rows']:
    s, W, d = row['s'], row['W'], row['d']
    banned, _, protected = core.banned_prefix(s, row['bits'], row['milli'])
    K = 2*(d-1-(banned & ((1 << d)-1) & ~1).bit_count())
    assert K == row['K'] == 0
    weights = core.weights(core.event_segments(core.residuals(s), W), d, row['shift'])
    bound = sum(b*n for b,n in weights.items())
    assert bound == row['upper_bound'] < W
    value = F(W+14, 1 << s) + max(F(row['milli'],1000), rooms[s+1], core.room(4,s), core.room(3,s-1))
    assert value == rooms[s] > rooms[s+1]
    checks.append({'s':s, 'W':W, 'upper_bound':bound, 'passed':True})
    print(json.dumps(checks[-1]), flush=True)
assert rooms[19] == core.room(5,19)
assert rooms[14] == F(31585037,32768000) < 1
assert rooms[13] == F(35741037,32768000) < F(1091,1000)
data.update({'status':'all six exact gates and room recurrence replayed',
             'all_checks_passed':True, 'lean_certificate':False, 'root_solved':False,
             'checks':checks, 'input_sha256':{}})
for path in [HERE/'search_height5.py', HERE/'verify_height5_improvement.py',
             core.ARCHIVE/'audit/height4-tight-room.json',
             core.ARCHIVE/'resume-departure/height5_corridor.json']:
    data['input_sha256'][str(path.relative_to(HERE.parent))] = hashlib.sha256(path.read_bytes()).hexdigest()
(HERE/'height5-improvement-receipt.json').write_text(json.dumps(data,indent=2)+'\n')
print('All six gates passed; room at dimension14:', rooms[14], float(rooms[14]))
