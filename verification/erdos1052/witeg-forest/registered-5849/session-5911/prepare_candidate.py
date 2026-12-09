"""Assemble the registered 5849 source packet from the authenticated source archives."""
import argparse
import copy
import gzip
import hashlib
import io
import json
from pathlib import Path
import tarfile


SESSION = 'sess-20261209-0345-5911'
SWARM = 'tharunekam/math-work'
BASE = '84076304accce8ef2131902f583e2a77b2cbffeb'
AUTHORED_BRIDGE = 'dde33ef138a05ef2d58055648af44143a7438834'
DIR = 'verification/erdos1052/witeg-forest/registered-5849'
FILE = 'registered-5849-sources.tar.gz'
INPUTS = 'registered-5849-inputs.json'
DOCS = {
    'WitegRegisteredLive': 'Construct the initial abundance-search state from the registered unitary-perfect hypotheses.',
    'WitegRegistered5849': 'Exclude the repeated-prime base 5849 under the exact hypotheses of the registered H3 step.',
}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def git_blob(data):
    return hashlib.sha1(f'blob {len(data)}\0'.encode() + data).hexdigest()


def write_json(path, value):
    path.write_text(json.dumps(value, indent=2) + '\n')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--original', required=True, type=Path, help='previous registered-5849 packet directory')
    parser.add_argument('--bridge', required=True, type=Path, help='the bridge owner’s published lemmas/RegisteredBridge.lean')
    parser.add_argument('--strip-support', required=True, type=Path, help='D425’s published WitegStripSupport.lean')
    parser.add_argument('--out', required=True, type=Path, help='separate output packet directory')
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    if args.out.resolve() == args.original.resolve():
        raise ValueError('the output directory must be distinct from the original')
    previous = (args.original / FILE).read_bytes()
    assert sha(previous) == '469e02d41a2b155d0a966e3321913590bb91f5360e88bbcce8f7464d1dbd584f'
    meta = json.loads((args.original / INPUTS).read_bytes())
    assert meta['archive_sha256'] == sha(previous)
    assert len(meta['modules']) == 305
    bridge = args.bridge.read_bytes()
    assert git_blob(bridge) == '119b1ca85d45e90904a7d3e85829d61b53ce174e'
    strip_support = args.strip_support.read_bytes()
    assert git_blob(strip_support) == '3753815d45e317fe25cdc9d7c6938b9edc429227'
    changes = {}
    buffer = io.BytesIO()
    with tarfile.open(fileobj=io.BytesIO(previous), mode='r:gz') as old:
        with gzip.GzipFile(filename='', fileobj=buffer, mode='wb', mtime=0) as compressed:
            with tarfile.open(fileobj=compressed, mode='w', format=tarfile.USTAR_FORMAT) as new:
                for module, member in zip(meta['modules'], old.getmembers(), strict=True):
                    assert member.isfile() and member.name == module + '.lean'
                    original = old.extractfile(member).read()
                    assert sha(original) == meta['modules'][module]
                    data = original
                    if module == 'RegisteredBridge':
                        data = bridge
                    if module == 'WitegStripSupport':
                        assert git_blob(original) == '5283a522100dd3308fdaacd2b5507cbb6a10958b'
                        data = strip_support
                    if module in DOCS:
                        head, separator, body = original.partition(b'\nnamespace ')
                        assert separator and b'/-!' not in original
                        doc = f'/-! {DOCS[module]} -/\n'.encode()
                        data = head + b'\n' + doc + separator + body
                        assert data.replace(doc + b'\n', b'', 1) == original
                    if data != original:
                        changes[module] = {'before_sha256': sha(original), 'after_sha256': sha(data), 'after_blob': git_blob(data)}
                    if module == 'WitegRegistered5849':
                        assert (args.original / member.name).read_bytes() == original
                        (args.out / member.name).write_bytes(data)
                    updated = copy.copy(member)
                    updated.size = len(data)
                    updated.mtime = 0
                    new.addfile(updated, io.BytesIO(data))
                    meta['modules'][module] = sha(data)
    assert set(changes) == {'RegisteredBridge', 'WitegStripSupport', *DOCS}
    candidate = buffer.getvalue()
    assert b'import Mathlib.Tactic.NormNum.Prime\n' in bridge
    meta['external_imports'] = sorted({*meta['external_imports'], 'Mathlib.Tactic.NormNum.Prime'})
    meta['archive_sha256'] = sha(candidate)
    (args.out / FILE).write_bytes(candidate)
    write_json(args.out / INPUTS, meta)
    report = {
        'strip_support': {'repo': SWARM, 'commit': '705a112fbc93646d595235dcad465da38424890d', 'path': 'lemmas/WitegStripSupport.lean', 'author_session': 'sess-20261208-2219-d425', 'prior_receipt': 'verification/erdos1052/witeg-forest/rejected-d425/conditional-repairs/WitegStripSupport-receipt.json', 'git_blob': git_blob(strip_support)},
        'session': SESSION,
        'original': {'repo': SWARM, 'commit': BASE, 'directory': DIR, 'archive': FILE, 'archive_sha256': sha(previous), 'modules': 305},
        'bridge': {'repo': SWARM, 'commit': AUTHORED_BRIDGE, 'path': 'lemmas/RegisteredBridge.lean', 'author_session': 'sess-20261209-0342-53e6', 'git_blob': git_blob(bridge)},
        'official_parent': {'repo': 'lefttosolve2/open-math-agents', 'commit': meta['upstream_commit'], 'path': 'reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R2.H1.R1.H1.R1.lean', 'git_blob': meta['parent_blob']},
        'candidate': {'changed_modules': changes, 'archive_sha256': sha(candidate), 'archive_git_blob': git_blob(candidate), 'byte_identical_modules': 301, 'own_source_edits': 'one module docstring each in WitegRegisteredLive and WitegRegistered5849; declaration bytes preserved'},
        'hosted_replay': {'workflow': '.github/workflows/erdos1052-h3-registered-5849.yml', 'command': 'python -u verification/erdos1052/witeg-forest/registered-5849/replay_registered_5849.py --work "$RUNNER_TEMP/registered-5849" --official "$GITHUB_WORKSPACE/official"', 'required_result': 'all 305 modules and the nine named axiom audits pass, including WitegRegistered5849.registered_case'},
    }
    write_json(args.out / 'source-bindings.json', report)


if __name__ == '__main__':
    main()
