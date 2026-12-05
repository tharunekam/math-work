"""Rebuild the unrestricted 137-column confirmation of the 505-prime exclusion."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import json
import subprocess
import sys

here = Path(__file__).resolve().parent
parser = ArgumentParser(description=__doc__)
parser.add_argument('--source-root',type=Path,default=here/'../../../..')
parser.add_argument('--exceptional',type=Path,default=here/'pisano-spectrum-six.json')
parser.add_argument('--parity',type=int,choices=[0,1],required=True)
parser.add_argument('--output',type=Path,required=True)
parser.add_argument('--build-only',action='store_true')
args = parser.parse_args()
source = args.source_root.resolve()/'period-upper'
out = args.output.resolve()
out.mkdir(parents=True,exist_ok=True)
pr = args.parity
table = json.loads((source/'period-table-480.json').read_text())
exceptional = {int(p):r['T'] for r in json.loads(args.exceptional.read_text())['periods'] for p in r['primes']}
small = {int(p):t for p,t in table['periods']}
assert len(small)==463 and len(exceptional)==42 and not small.keys() & exceptional.keys()
universe = small | exceptional
retained = {int(p):t for p,t in json.loads((source/f'480-{pr}-conditioned.json').read_text())['core']} | exceptional
assert len(retained)==137
tablefile = out/f'combined-table-{pr}.json'
tablefile.write_text(json.dumps({'periods':[(str(p),t) for p,t in sorted(universe.items())]}))
case = {'parity':pr,'core':[str(p) for p in sorted(retained)],'samples':24576,'seed':35117,'table':str(tablefile)}
receipt = out/f'direct-case-{pr}.json'
receipt.write_text(json.dumps(case))
packed = out/f'direct-{pr}.pack'
subprocess.run([sys.executable,str(source/'pack-core.py'),str(receipt),str(packed)],check=True)
print(json.dumps({'parity':pr,'sha256':sha256(packed.read_bytes()).hexdigest()}),flush=True)
if not args.build_only:
    exe = out/f'direct-check-{pr}'
    subprocess.run(['c++','-O3','-std=c++17',str(source/'check-packed.cpp'),'-o',str(exe)],check=True)
    v = json.loads(subprocess.check_output([str(exe),str(packed)]))
    assert v['feasible'] is False and v['core']==137 and v['samples']==24576
    print(json.dumps(v))
