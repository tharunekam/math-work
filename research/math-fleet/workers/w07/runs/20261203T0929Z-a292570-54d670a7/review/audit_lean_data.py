#!/usr/bin/env python3
"""Independently bind emitted Lean constants to the fully audited raw certificate."""
from pathlib import Path
import datetime
import hashlib
import json
import math
import re

ROOT=Path(__file__).resolve().parents[1]
raw=ROOT/'generator/templates.txt'
data=ROOT/'symbolic/RowData.part'
masks=ROOT/'coverage/Masks.part'
codes=[int(x) for x in raw.read_text().split()]
assert len(codes)==1784
blocks={int(k):int(v,16) for k,v in re.findall(r'\|\s*(\d+)\s*=>\s*0x([0-9a-fA-F]+)',data.read_text())}
assert sorted(blocks)==list(range(56))
s=masks.read_text()
def unary(name):
    body=s.split('def '+name+' :',1)[1].split('\ndef ',1)[0]
    vals={int(k):int(v) for k,v in re.findall(r'\|\s*(\d+)\s*=>\s*(\d+)',body)}
    assert sorted(vals)==list(range(10))
    return [vals[i] for i in range(10)]
starts=unary('actualStart');ends=unary('actualFinish')
body=s.split('def actualEdge :',1)[1].split('\ndef ',1)[0]
edgeMap={(int(a),int(b)):int(v) for a,b,v in re.findall(r'\|\s*(\d+)\s*,\s*(\d+)\s*=>\s*(\d+)',body)}
edges=[[edgeMap.get((a,b),0) for b in range(10)] for a in range(10)]
assert all(0<=x<2**1784 for x in starts+ends+sum(edges,[]))
checks=0
for i,code in enumerate(codes):
    rank,ci=divmod(code,1024);available=list(range(10));partner=[]
    assert rank<math.factorial(10)
    for d in range(10):
        at,rank=divmod(rank,math.factorial(9-d));partner.append(available.pop(at))
    incoming=[(ci>>d)&1 for d in range(10)]
    out=[(d+partner[d]+incoming[d])//10 for d in range(10)]
    result=[(d+partner[d]+incoming[d])%10 for d in range(10)]
    final=sum(out)-sum(incoming)
    assert final in (0,1)
    assert set(result+([1] if final else []))==set(range(10))
    expected=sum(x<<(4*d) for d,x in enumerate(partner))+(ci<<40)+(final<<50)
    emitted=(blocks[i//32]>>(51*(i%32)))&((1<<51)-1)
    assert expected==emitted,('row mismatch',i)
    for a in range(10):
        if (starts[a]>>i)&1: assert incoming[a]==0,('start',i,a)
        if (ends[a]>>i)&1:
            assert out[a]==final and partner[a]!=0 and (final!=0 or result[a]!=0),('finish',i,a)
        for b in range(10):
            if (edges[a][b]>>i)&1: assert out[a]==incoming[b],('edge',i,a,b)
        checks+=12
rows=starts+ends+sum(edges,[])
export=ROOT/'review/lean-mask-words.txt'
export.write_text('\n'.join(' '.join(str((x>>(64*k))&((1<<64)-1)) for k in range(28)) for x in rows)+'\n')
receipt={'reviewed_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'reviewer':'root-54d670a7-independent-from-Lean-authors','result':'pass',
 'scope':'Exact emitted packed row constants and every set start/finish/edge bit; independent of the Lean kernel. Coverage is checked separately.',
 'rows':len(codes),'packed_blocks':len(blocks),'masks':len(rows),'bit_implications_examined':checks,
 'bounds':'All masks <2^1784; raw ranks <10!; all emitted 51-bit row words equal independently decoded raw templates.',
 'files':{str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest() for p in [raw,data,masks,export,Path(__file__)]}}
(ROOT/'review/lean-data-audit.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt,indent=2))
