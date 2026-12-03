"""Stage one hash-bound w10 root proof from the triggering Git commit."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys


def git(repo, *args):
    return subprocess.check_output(['git', '-C', str(repo), *args])


def stage(evidence, checker, results, revision):
    if not re.fullmatch('[0-9a-f]{40}', revision):
        raise ValueError('invalid evidence commit')
    prefix = 'research/math-fleet/workers/w10'
    request = json.loads(git(evidence, 'show', f'{revision}:{prefix}/checker/request.json'))
    if not isinstance(request, dict) or set(request) != {'run', 'target', 'sha256'}:
        raise ValueError('request must contain run, target and sha256')
    run, target, digest = (request[k] for k in ('run', 'target', 'sha256'))
    if not (isinstance(run, str) and re.fullmatch(r'[A-Za-z0-9][A-Za-z0-9_-]{0,127}', run)):
        raise ValueError('invalid run directory')
    if not (isinstance(target, str) and re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_.'-]{0,219}", target)):
        raise ValueError('invalid target identifier')
    if not (isinstance(digest, str) and re.fullmatch(r'[0-9a-f]{64}', digest)):
        raise ValueError('invalid SHA256 digest')
    proof = f'proofs/{target}.lean'
    source = f'{prefix}/runs/{run}/{proof}'
    entry = git(evidence, 'ls-tree', revision, '--', source).split(b'\t', 1)[0].split()
    if len(entry) != 3 or entry[:2] != [b'100644', b'blob']:
        raise ValueError('expected one regular, non-executable proof file')
    blob = entry[2].decode('ascii')
    size = int(git(evidence, 'cat-file', '-s', blob))
    if not 0 < size <= 524288:
        raise ValueError('proof length is outside official bounds')
    data = git(evidence, 'cat-file', 'blob', blob)
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError('proof digest mismatch')
    destination = checker / proof
    destination.parent.mkdir(exist_ok=True)
    with destination.open('xb') as output:
        output.write(data)
    results.mkdir(exist_ok=True)
    (results / 'request.json').write_text(json.dumps(request, indent=2) + '\n')
    provenance = {'file': proof, 'source': source, 'sha256': digest, 'blob': blob,
                  'evidence_commit': revision, 'checker_commit': git(checker, 'rev-parse', 'HEAD').decode().strip()}
    (results / 'inputs.json').write_text(json.dumps(provenance, indent=2) + '\n')
    return proof


if __name__ == '__main__':
    print(stage(*(Path(x) for x in sys.argv[1:4]), sys.argv[4]))
