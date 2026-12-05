"""Stage a separate Type* experiment after stage_replay.py's exact-source checks."""
from hashlib import sha1, sha256
import json
from pathlib import Path
import sys

modules, report_dir, baseline = map(Path, sys.argv[1:])
manifest = json.loads((baseline / 'SOURCES.json').read_text())
entry = manifest['historicalFile']
source = modules / 'PriorShaKernel.lean'
raw = source.read_bytes()
original, suffix = raw[:entry['bytes']], raw[entry['bytes']:]
assert sha256(original).hexdigest() == entry['sha256']
assert sha1(b'blob ' + str(len(original)).encode() + b'\0' + original).hexdigest() == entry['blob']
assert suffix == (baseline / 'PrivateExport.lean.inc').read_bytes()

# The five historical Type 0 binders restrict the arithmetic input. Leave the
# final registered source, all historical arguments and every proof term untouched.
lines = original.splitlines(keepends=True)
changes = []
for lineno, binder in [(1326, '(K₀ : Type)'), (1359, '{K₀ : Type}'), (3009, '{K₀ : Type}'),
                       (4046, '{K₀ : Type}'), (7524, '(K : Type)')]:
    old = lines[lineno - 1].decode()
    assert old.count(binder) == 1
    new = old.replace(binder, binder.replace('Type', 'Type*'))
    changes.append({'line': lineno, 'before': old.strip(), 'after': new.strip()})
    lines[lineno - 1] = new.encode()
assert suffix.count(b'K : Type)') == 2 and suffix.count(b'K : Type}') == 2
suffix = suffix.replace(b'K : Type)', b'K : Type*)').replace(b'K : Type}', b'K : Type*}')
source.write_bytes(b''.join(lines) + suffix)

adapter = modules / 'RegisteredPrimeKernel.lean'
text = adapter.read_text()
assert text.count('{K : Type}') == 1
text = text.replace('{K : Type}', '{K : Type*}').replace('a number field in Type 0', 'a number field in any universe')
# An explicit parameter u prevents an accidentally monomorphic export from satisfying this check.
text += """
universe w147u
example (K : Type w147u) [Field K] [NumberField K] (E : Affine K) [E.IsElliptic]
    (p : ℕ) (hp : p.Prime) : Finite {x : sha E //
      W147PrimeKernel.scaleClass E p x = W147PrimeKernel.zeroClass E} :=
  W147PrimeKernel.finite_prime_kernel E p hp

set_option pp.universes true in
#check @W147PrimeKernel.finite_prime_kernel
"""
adapter.write_text(text)
report = {'canonical': manifest['canonical'], 'historicalGitBlob': entry['blob'],
          'originalSha256': entry['sha256'], 'changesToHistoricalSource': changes,
          'derivedProviderSha256': sha256(source.read_bytes()).hexdigest(),
          'derivedAdapterSha256': sha256(adapter.read_bytes()).hexdigest(),
          'registeredStatementGitBlob': manifest['registeredStatement']['blob']}
(report_dir / 'universe-probe-source.json').write_text(json.dumps(report, indent=2, ensure_ascii=False) + '\n')
