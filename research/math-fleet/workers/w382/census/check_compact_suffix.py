"""Compile eight generated physical suffix theorems against genuine pinned interval bounds."""
from hashlib import sha256
import json,os,sys
from pathlib import Path
from native_project import configure
from accepted_capacities import restore_capacities
from generate_compact_suffix import emit, DENSE, PILOT
here=Path(__file__).resolve().parent
build,prior,lean=(Path(path).resolve() for path in sys.argv[1:4])
stock,compiler,restore=configure(build,prior,lean)
restore('Extrema')
restore('WindowBound90')
origin=restore_capacities(build,compiler)
assert len(origin['capacities'])==46
raw=(here/'compact-dense.tsv').read_bytes()
assert sha256(raw).hexdigest()=='df1c1247a3540ba50a511b3c1dc7591484b19f6f40f4d0b7b014cdf9724705ba'
programs={int(w):code for w,upper,code in (l.split('\t') for l in raw.decode('ascii').splitlines())}
records=emit(build,programs)
modules=['PhysicalCapsCore','PhysicalCapsGenuine']+['PhysicalCaps'+str(w) for w in DENSE+PILOT]+['PhysicalEight']
for name in modules:stock.kernel(build,name)
ns='Erdos142Interval90.PhysicalCaps.'
audit=stock.audit(build,'AuditPhysicalEight',[('PhysicalEight',ns+'bound'+str(w)) for w in DENSE+PILOT])
receipt={'compiler':compiler,'source':os.environ['GITHUB_SHA'],'capacities_artifact':15966876837,
    'regions':records,'axioms':audit,'exit_status':0,
    'commands':{n:json.loads((build/(n+'.command')).read_text()) for n in modules},
    'sources':{n:sha256((build/(n+'.lean')).read_bytes()).hexdigest() for n in modules}}
(build/'compact-suffix-receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt),flush=True)
