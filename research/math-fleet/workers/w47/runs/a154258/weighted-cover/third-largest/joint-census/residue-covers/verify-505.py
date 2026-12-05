"""Extend the verified 480-period exclusions by 42 primes, then test both parities."""
from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from math import gcd, lcm
from pathlib import Path
import json
import struct
import subprocess

parser = ArgumentParser(description=__doc__)
here = Path(__file__).resolve().parent
parser.add_argument('--source-root', type=Path, default=here / '../../../..')
parser.add_argument('--exceptional', type=Path, default=here / 'pisano-spectrum-six.json')
parser.add_argument('--output', required=True, type=Path)
parser.add_argument('--parity', required=True, choices=[0, 1], type=int)
parser.add_argument('--build-only', action='store_true')
args = parser.parse_args()
source = args.source_root.resolve() / 'period-upper'
args.output.mkdir(parents=True, exist_ok=True)
out = args.output.resolve()
parity = args.parity
spec = spec_from_file_location('verified_period_core', source / 'verify-core.py')
core_tools = module_from_spec(spec)
spec.loader.exec_module(core_tools)

def read(path):
    return json.loads(path.read_bytes())

catalogue = dict((int(p), t) for p, t in read(source / 'period-table-480.json')['periods'])
extra = {int(p): row['T'] for row in read(args.exceptional)['periods'] for p in row['primes']}
assert len(catalogue) == 463 and len(extra) == 42 and not catalogue.keys() & extra.keys()
catalogue.update(extra)
original = read(source / f'480-{parity}-input.json')
conditioned = read(source / f'480-{parity}-conditioned.json')
active = catalogue.copy()
for layer in original['layers']:
    removed = {int(row['p']) for row in layer['primes']}
    assert removed <= active.keys() and removed.isdisjoint(extra)
    outside_stride = lcm(6, *(t for p, t in active.items() if p not in removed))
    for row in layer['primes']:
        assert gcd(active[int(row['p'])], outside_stride) == row['g']
    active = {p:t for p,t in active.items() if p not in removed}
assert set(active) == set(map(int,original['core'])) | set(extra)
for layer in conditioned['layers']:
    removed = {int(row['p']) for row in layer['parts']}
    assert len(removed) == 31 and removed == {p for p,t in active.items() if t % 11 == 0}
    outside_stride = lcm(6, *(t for p, t in active.items() if p not in removed))
    assert outside_stride == 9 * int(layer['stride']) and outside_stride % layer['B'] == 0
    for row in layer['parts']:
        t = active[int(row['p'])]
        assert gcd(t,outside_stride) == row['g'] and (t // row['g'])**2 == row['d']
    assert layer['cap'] == (120 if parity == 0 else 115) and layer['scale'] == 121
    active = {p:t for p,t in active.items() if p not in removed}
assert len(active) == 137 and set(active) == {int(p) for p,t in conditioned['core']} | set(extra)

groups = [{p:t for p,t in active.items() if t % power == 0} for power in (25, 243)]
assert not groups[0].keys() & groups[1].keys()
retained = {p:t for p,t in active.items() if all(p not in group for group in groups)}
stride = lcm(6, *retained.values())
assert stride == 725760 and len(retained) == 105

def section(prime, period):
    g = gcd(period, stride)
    x, y = 0, 1
    fib = []
    for _ in range(period):
        fib.append(x)
        x, y = y, (x+y) % prime
    assert (x, y) == (0, 1)
    squares = [(v*v)%prime for v in fib]
    @lru_cache(maxsize=40000)
    def peak(a, b):
        frequencies = Counter((u+v)%prime for u in fib[a::g] for v in squares[b::g])
        return max(frequencies.values())
    return g, period//g, peak

sections = [[section(p,t) for p,t in group.items()] for group in groups]
denominators = [lcm(*(e*e for _,e,_ in models)) for models in sections]
assert denominators == [25, 81]
assert all(e == 5 for _,e,_ in sections[0]) and all(9 % e == 0 for _,e,_ in sections[1])
sample_size, seed = 24576, 35117
ss, tt = core_tools.pair_sample(sample_size*3, parity, seed)
rows, chosen = [], []
for index, (s, t) in enumerate(zip(ss,tt)):
    s, t = int(s), int(t)
    caps = []
    for models, denominator in zip(sections,denominators):
        cap = sum(peak(s%g,t%g) * (denominator//(e*e)) for g,e,peak in models)
        if cap >= denominator:
            break
        caps.append(cap)
    if len(caps) == len(groups):
        chosen.append(index)
        rows.append((s,t,*caps))
    if len(chosen) == sample_size:
        break
assert len(chosen) == sample_size
selected_s, selected_t = ss[chosen], tt[chosen]
stem = f'point505-{parity}'
trace = ''.join(f'{s}\t{t}\t{a}\t{b}\n' for s,t,a,b in rows).encode()
(out / f'{stem}.tsv').write_bytes(trace)
packed = out / f'{stem}.pack'
with packed.open('wb') as data:
    data.write(struct.pack('<II',sample_size,len(retained)))
    for prime,period in sorted(retained.items()):
        labels,width = core_tools.residue_labels(prime,period,selected_s,selected_t)
        assert 1 <= width <= sample_size and labels.min() == 0 and labels.max() < width
        data.write(struct.pack('<I',width))
        data.write(labels.astype('<u2').tobytes())
receipt = {'parity':parity,'sample':sample_size,'examined':index+1,'seed':seed,
           'stride':stride,'retained':len(retained),'deleted':[len(g) for g in groups],
           'denominators':denominators,'max_caps':[max(r[2] for r in rows),max(r[3] for r in rows)],
           'matrix_sha256':sha256(packed.read_bytes()).hexdigest(),
           'sample_certificate_sha256':sha256(trace).hexdigest()}
print(json.dumps(receipt), flush=True)
if not args.build_only:
    executable = out / f'check-packed-{parity}'
    subprocess.run(['c++','-O3','-std=c++17',str(source / 'check-packed.cpp'),'-o',str(executable)],check=True)
    verdict = json.loads(subprocess.check_output([str(executable),str(packed)]))
    assert verdict['feasible'] is False and verdict['core'] == 105 and verdict['samples'] == sample_size
    print(json.dumps(verdict), flush=True)
