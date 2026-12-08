from hashlib import sha256
from pathlib import Path
import json
root = Path(__file__).resolve().parent
host = root.parent / 'local-quotient' / 'HostCubicBase.lean'
if not host.exists():
    host = root.parent / 'host-cubic' / 'HostCubicBase.lean'
paths = [host]
paths += [root / (x + '.lean') for x in ('ExteriorFiniteSum','ExteriorGraphTransfer','ExteriorCoreNorm','ExteriorPairGraph','LowExteriorHosts','ExteriorClassBalance','LowFamilyOrder')]
paths += [root.parent / 'quotient-spectrum' / 'ExteriorIncidenceCounts.lean']
paths += [root / (x + '.lean') for x in ('ExteriorWeightProfile','LowQuotientGraph','ActiveExteriorBound','LowHostExclusion')]
parts = []
hashes = {}
for p in paths:
    src = p.read_text()
    hashes[p.name] = sha256(src.encode()).hexdigest()
    body = src[src.index('namespace Erdos552.'):].split('#print axioms')[0].strip()
    parts.append(body)
output = root / 'TwoExteriorSmallDegrees.lean'
prelude = 'module\n\npublic import Init\n\n@[expose] public section\n\n'
output.write_text(prelude+'\n\n'.join(parts)+'\n\n#print axioms Erdos552.ExteriorGraph.host_degree_five_or_seven_impossible\n')
hashes[output.name] = sha256(output.read_bytes()).hexdigest()
(root / 'small-degree-sources.json').write_text(json.dumps(hashes,indent=2)+'\n')
