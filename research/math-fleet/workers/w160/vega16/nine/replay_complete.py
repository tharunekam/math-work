"""Check the completed nine-vertex proof packet from its two immutable inputs."""
from hashlib import sha256
from pathlib import Path
import json
from energy_packet import replay
from replay_router import check

ROOT=Path(__file__).parent
router=ROOT/'router-certificate.json'
energy=ROOT/'energy-certificate.json'
routing=check(router)
assert routing==json.loads((ROOT/'router-receipt.json').read_text())
data=json.loads(energy.read_bytes())
assert data['router_sha256']==routing['sha256']
receipt=replay(data,json.loads(router.read_bytes()))
receipt['sha256']=sha256(energy.read_bytes()).hexdigest()
assert receipt==json.loads((ROOT/'energy-receipt.json').read_text())
assert receipt['simplices']==190 and not receipt['missing']
print(json.dumps({'routing':routing,'energy':receipt},indent=2))
