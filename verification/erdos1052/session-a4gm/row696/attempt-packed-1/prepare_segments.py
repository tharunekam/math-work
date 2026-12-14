#!/usr/bin/env python3
"""Stage untrusted row696 cursors and create full-field kernel obligations."""
from pathlib import Path
import hashlib,json,re
repo=Path('/workspace/scratch/423311be99f4/math-work')
ev=repo/'verification/erdos1052/session-a4gm/row696'
gen=ev/'generation/attempt3'
dest=repo/'lemmas/E1052SessionA4gm/Row696'
m=json.loads((gen/'checkpoints.json').read_text())
b=json.loads((ev/'preflight/binding.json').read_text())
assert m['status']=='UNTRUSTED_WITNESSES_ONLY'
assert m['packet_index']==696 and m['base']==18593 and m['original_table_index']==594
assert m['mode']=='ordinary' and m['cut_exponent']==47
assert int(m['cell_decimal'])==int(b['row']['certificate'],16)
cs=m['checkpoints']
assert cs[0]['pending_count']==1 and int(cs[0]['word_decimal'])==int(m['cell_decimal'])>>7
assert cs[-1]['pending_count']==0 and int(cs[-1]['word_decimal'])==0
assert m['segments']==len(cs)-1==33
assert m['total_fuel_budget']==cs[-1]['cumulative_fuel_budget']==812
raw=(gen/'Checkpoints.lean').read_bytes()
assert hashlib.sha256(raw).hexdigest()=='e0d47fc22fb79e4528d4f545c9d4a445326535f752379a1a82d338e01d87445e'
assert re.findall(r'^def (c\d+) :',raw.decode(),re.M)==[c['name'] for c in cs]
assert not re.search(r'\b(?:axiom|sorry|admit|native_decide|unsafe)\b',raw.decode())
(dest/'Checkpoints.lean').write_bytes(raw)
files=[{'path':str((dest/'Checkpoints.lean').relative_to(repo)),'sha256':hashlib.sha256(raw).hexdigest(),'status':'untrusted literal data'}]
for i,(a,z) in enumerate(zip(cs,cs[1:])):
    fuel=z['fuel_from_previous']
    assert z['index']==a['index']+1 and 0<fuel<=32
    assert z['cumulative_fuel_budget']==a['cumulative_fuel_budget']+fuel
    s=f'''import lemmas.E1052SessionA4gm.Row696.Checkpoints

/-! Exact full-field packed segment {i} for original row696.
The generated endpoint is accepted only through this kernel decision. -/
namespace E1052SessionA4gm.Row696

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked{i:03d} : checkPackedSegment WitegSingleExceptions.filter
    18593 53 .ordinary (2 ^ 47) {fuel}
    Checkpoints.{a["name"]} Checkpoints.{z["name"]} = true := by
  decide +kernel

end E1052SessionA4gm.Row696
'''
    p=dest/f'Seg{i:03d}.lean'
    p.write_text(s)
    files.append({'path':str(p.relative_to(repo)),'sha256':hashlib.sha256(s.encode()).hexdigest(),'fuel':fuel,'status':'unverified kernel obligation'})
(ev/'attempt-packed-1/segment-source-manifest.json').write_text(json.dumps({'status':'obligations_only_until_compiled_and_replayed','files':files},indent=2)+'\n')
print(json.dumps({'segments':len(cs)-1,'total_fuel':812,'source_bytes':len(raw)}))

