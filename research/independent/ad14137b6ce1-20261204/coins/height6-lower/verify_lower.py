"""Replay the lower-dimension extension using both checked finite tables."""
from pathlib import Path
from fractions import Fraction as F
import hashlib
import json
import search_height6_lower as core

HERE=Path(__file__).resolve().parent
receipt=json.loads((HERE/'lower-corridor-receipt.json').read_text())
rooms={int(s):F(v) for s,v in receipt['room'].items()}
base=json.loads((HERE.parent/'height6/height6-corridor-receipt.json').read_text())
assert rooms[19]==F(base['room']['19'])
for row in receipt['rows']:
    s,W,d=row['s'],row['W'],row['d']
    banned,_,_=core.banned_prefix(s,row['bits'],row['milli'])
    K=2*(d-1-(banned&((1<<d)-1)&~1).bit_count())
    assert K==row['K']==0
    ws=core.weights(core.event_segments(core.residuals(s),W),d,row['shift'])
    bound=sum(b*n for b,n in ws.items())
    assert bound==row['upper_bound']<W
    value=F(W+30,1<<s)+max(F(row['milli'],1000),rooms[s+1],core.room(5,s),core.room(4,s-1),core.room(3,s-2))
    assert value==rooms[s]>rooms[s+1]
    print(s,'passed',str(value),float(value),flush=True)
assert rooms[17]==F(2556989,2621440)<1
receipt['input_sha256']['height6-lower/verify_lower.py']=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
(HERE/'lower-corridor-receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
