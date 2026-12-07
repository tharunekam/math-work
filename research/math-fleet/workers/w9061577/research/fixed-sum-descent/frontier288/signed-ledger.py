"""Reconcile every signed native class record through absolute value 288."""
import json
from math import isqrt
from pathlib import Path

folder=Path(__file__).resolve().parent
worker=folder.parent.parent.parent
ledger=json.loads((folder/'signed-ledger.json').read_text())
native={int(j):v for j,v in ledger['original'].items()}
direct={int(j):p for j,p in ledger['direct'].items()}
extra={int(j):sha for j,sha in ledger['extras'].items()}
full={j for k in range(257,289) for j in (-k,k)}
assert set(native)==full
for j,clauses in native.items():
    report=json.loads((worker/'verification/midpoint-extension'/str(j)/'local.json').read_text())
    assert report['n']==8782 and report['j']==j and report['survivors']==clauses
    assert sorted(map(int,report['traces']))==list(range(1,report['nonneutral_classes']+1))
for j,p in direct.items():
    assert p>1 and all(p%d for d in range(2,isqrt(p)+1)) and j%p==0
    assert all((z**3-z-210768)%p for z in range(p))
simple={j for j,c in native.items() if not c}
assert (len(simple),len(direct),len(extra))==(45,8,11)
assert simple.isdisjoint(direct) and simple.isdisjoint(extra) and set(direct).isdisjoint(extra)
assert simple|set(direct)|set(extra)==full
for case,rec in ledger['lastForms'].items():
    log=(worker/rec['log']).read_text()
    if case=='m278_1':
        report=json.loads((worker/'verification/minus278-hensel/small/exponents.json').read_text())
        assert report['result']['contradiction'] is not None
    elif case=='m278_9':
        assert '["certified-nonprincipal"' in log
    else:
        report=json.loads((worker/Path(rec['log']).parent/'exponents.json').read_text())
        assert report['result']['contradiction']==rec['contradiction']
print('64 new signed rows partition as 45 native, 8 original congruence, 11 additional descents.')
print('Together with the prior 513 signed rows: all 577 of -288 through +288, no exceptions.')
