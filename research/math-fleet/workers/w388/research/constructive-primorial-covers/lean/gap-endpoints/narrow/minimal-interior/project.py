"""Rebuild the unchanged generated numeral and proof terms using explicit core imports."""
from pathlib import Path
import hashlib,json,shutil
here=Path(__file__).resolve().parent
orig=Path('/tmp/w388-clean-pr435/native')
ep=Path('/tmp/w388-dec7-1044-pr428/endpoint-arithmetic/narrow')
pinned=json.loads((orig/'slices.json').read_bytes())
manifest=json.loads((orig/'slices.json').read_bytes())
provenance={}
H=lambda b:hashlib.sha256(b).hexdigest()
for n in manifest['order']:
 f=n+'.lean';raw=(orig/f).read_bytes()
 assert H(raw)==pinned['sources'][f] and raw.startswith(b'import ')
 new=b'prelude\n'+raw;(here/f).write_bytes(new);manifest['sources'][f]=H(new)
 provenance[n]={'original':H(raw),'narrow':H(new)}
(here/'slices.json').write_text(json.dumps(manifest,indent=2)+'\n')
(here/'source-projection.json').write_text(json.dumps(provenance,indent=2)+'\n')
for n in ['EndpointAnchorEquality','EndpointPair','ExplicitEndpointGap']:
 shutil.copyfile(ep/(n+'.lean'),here/(n+'.lean'))
s=(ep/'run-endpoint.py').read_text().replace("LEAN_PATH='.:..:../../sliced:../..:/dev/shm/w16-lean-core-4331'","LEAN_PATH='.:/tmp/w388-dec7-1044-pr428/endpoint-arithmetic/narrow:/tmp/w388-dec7-1044-pr428/endpoint-arithmetic:/tmp/w388-dec7-1044-pr428:/dev/shm/w16-lean-core-4331'").replace("(len(audit)>=1 or name=='EndpointAnchor')","(len(audit)>=1 or name=='Bit10070Anchor')")
(here/'run-kernel.py').write_text(s)
print(len(manifest['order']))
