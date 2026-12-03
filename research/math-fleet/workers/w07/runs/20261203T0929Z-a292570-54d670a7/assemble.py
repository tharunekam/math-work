#!/usr/bin/env python3
"""Assemble the current A292570 H1 drafts without asserting successful checking."""
from pathlib import Path
import datetime
import hashlib
import json

ROOT=Path(__file__).resolve().parent
PARTS=[
    'symbolic/Interface.lean',
    'classification/Classification.lean',
    'symbolic/Bridge.part',
    'coverage/Masks.part',
    'symbolic/RowData.part',
    'symbolic/RowChecks.part',
    'coverage/Halves.part',
    'coverage/Lanes.part',
    'coverage/Packed.part',
    'coverage/Fast.part',
    'coverage/SplitSound.part',
    'coverage/FastBlocks.part',
]
records=[];text=[]
for rel in PARTS:
    data=(ROOT/rel).read_bytes()
    records.append({'path':rel,'bytes':len(data),'sha256':hashlib.sha256(data).hexdigest()})
    s=data.decode()
    if rel=='classification/Classification.lean':
        lines=s.splitlines(keepends=True)
        assert lines[0].strip()=='import OMAReductions.R_oeis_a292570_R1'
        s=''.join(lines[1:]).lstrip('\n')
    text.append(s.rstrip()+'\n')
text.append('theorem OMA.solution : OMA.R_oeis_a292570_R1.H1 :=\n  A292570.solution_of_cover A292570.actualCovers\n')
source='\n'.join(text)
assert source.count('import OMAReductions.R_oeis_a292570_R1')==1
assert source.count('theorem OMA.solution :')==1
out=ROOT/'proofs/oeis-a292570.R1.H1.lean'
out.parent.mkdir(parents=True,exist_ok=True)
out.write_text(source)
manifest={'assembled_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),
          'state':'draft_uncompiled','target':'OMA.R_oeis_a292570_R1.H1',
          'source':str(out.relative_to(ROOT)),'bytes':len(source.encode()),
          'sha256':hashlib.sha256(source.encode()).hexdigest(),'parts':records,
          'scope':'The exact finite H1. This assembly operation provides no Lean acceptance or upstream merge evidence.'}
(ROOT/'assembly.json').write_text(json.dumps(manifest,indent=2)+'\n')
print(json.dumps({k:v for k,v in manifest.items() if k!='parts'},indent=2))
