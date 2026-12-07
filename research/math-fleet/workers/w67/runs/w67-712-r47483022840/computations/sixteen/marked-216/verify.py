"""Compare whole-row and individual-pair searches at the marked E171 predecessor."""
from hashlib import sha256
import gzip
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

def parse(data):
    return {k: int(v) for k, v in re.findall(r'(\w+)=(\d+)', data.decode())}

def run(args, data=None):
    return subprocess.run([str(a) for a in args], input=data, capture_output=True, check=True)

base = Path(__file__).resolve().parent
packed = Path(sys.argv[1]).read_bytes()
source = gzip.decompress(packed) if packed.startswith(b'\x1f\x8b') else packed
digest = sha256(source).hexdigest()
assert digest == '2b34b1a767c177eecfca5ed404fc82c4d54c89f92a931613291a28df5819dd85'
assert source.count(b'\n') == 320
with tempfile.TemporaryDirectory() as tmp:
    d = Path(tmp)
    run(['gcc','-O3','-march=native',base/'chain.c',base/'emit_flags.c','-o',d/'chain'])
    for name in ['binary','flags']:
        run(['g++','-O3','-march=native','-std=c++20',base/(name+'.cpp'),'-o',d/name])
    f = run([d/'flags'], source)
    assert f.stdout.count(b'\n') == 52
    a = run([d/'chain',12,171,2**64-1,'/dev/stdin','-','-'], f.stdout)
    b = run([d/'binary',12,171], f.stdout)
    assert a.stdout == b.stdout == b''
    first, second = parse(a.stderr), parse(b.stderr)
    assert first['parents'] == 52 and first['links'] == 0 and first['complete'] == 1
    assert second['flags'] == 52 and second['extensions'] == 0
assert 8*170+5*168+174 == 2374 < 11*216
assert 7*132+5*130+134 == 1708 < 10*171
assert 8*217+6*215+220 == 3246 < 12*271
assert 8*272+7*270+275 == 4341 < 13*334
print(json.dumps(dict(E133_marked6_sha256=digest, source_types=320, eligible_flags=52,
                      whole_row=first, binary=second, E171_marked7_maximum_centre_degree=36,
                      order14_eight_destinations_upper=215, order15_eight_destinations_upper=270,
                      order16_eight_destinations_upper=333), indent=2))
