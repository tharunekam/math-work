"""Hash the original Git files, retain the complete accepted proof, and stage research modules."""
import hashlib
import json
from pathlib import Path
import sys

inputs, dst, artifacts = map(Path, sys.argv[1:])
assets = Path(__file__).resolve().parent
sources = json.loads((assets / 'SOURCES.json').read_text())
artifacts.mkdir(parents=True, exist_ok=True)
(dst / 'OMAReductions').mkdir(parents=True, exist_ok=True)
(dst / 'OMAStatements').mkdir(parents=True, exist_ok=True)
receipts = {}


def checked(entry):
    raw = (inputs / entry['path']).read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    blob = hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()
    assert (blob, digest, len(raw)) == (entry['blob'], entry['sha256'], entry['bytes']), entry['path']
    receipts[entry['path']] = {'sha256': digest, 'gitBlob': blob, 'bytes': len(raw)}
    return raw


for reduction in sources['reductions']:
    module = 'R_' + Path(reduction['path']).stem.replace('.', '_')
    (dst / 'OMAReductions' / (module + '.lean')).write_bytes(checked(reduction))
statement = dst / 'OMAStatements/S_wp_birch_and_swinnerton_dyer_conjecture.lean'
statement.write_bytes(checked(sources['registeredStatement']))
old = checked(sources['historicalFile'])
suffix = (assets / 'PrivateExport.lean.inc').read_bytes()
assert old.endswith(b'  exact OMA_B6_Core.finite_sha_prime K E 3 Nat.prime_three\n')
assert b'private lemma finite_shaMultiple_p' in old
(dst / 'PriorShaKernel.lean').write_bytes(old + suffix)
(dst / 'RegisteredPrimeKernel.lean').write_bytes((assets / 'RegisteredPrimeKernel.lean').read_bytes())
(artifacts / 'source-readback.json').write_text(json.dumps(receipts, indent=2) + '\n')
modules = ['OMAReductions/' + 'R_' + Path(row['path']).stem.replace('.', '_') for row in sources['reductions']]
(artifacts / 'order.txt').write_text('\n'.join(modules + ['OMAStatements/S_wp_birch_and_swinnerton_dyer_conjecture', 'PriorShaKernel', 'RegisteredPrimeKernel'])+'\n')
