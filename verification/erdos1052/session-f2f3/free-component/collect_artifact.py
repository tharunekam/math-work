#!/usr/bin/env python3
"""Authenticate and retain one hosted free-component result, without executing it.

The GitHub API metadata and immutable input hashes are independent inputs. This
reader distinguishes transfer/receipt consistency from a successful proof gate.
"""
import argparse
import datetime
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import urllib.request
import zipfile


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def relative(name):
    p = PurePosixPath(name)
    require(name and not p.is_absolute() and '..' not in p.parts and '\\' not in name,
            'unsafe archive path: ' + repr(name))
    return p


def put(path, raw):
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists():
        require(path.is_file() and path.read_bytes() == raw, 'existing evidence differs: ' + str(path))
    else:
        path.write_bytes(raw)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--metadata', type=Path, required=True)
    ap.add_argument('--artifact-id', type=int, required=True)
    ap.add_argument('--run-id', type=int, required=True)
    ap.add_argument('--attempt', type=int, default=1)
    ap.add_argument('--launch-commit', required=True)
    ap.add_argument('--source-commit', required=True)
    ap.add_argument('--manifest-sha256', required=True)
    ap.add_argument('--driver-sha256', required=True)
    ap.add_argument('--out', type=Path, required=True)
    args = ap.parse_args()
    for value in [args.launch_commit, args.source_commit]:
        require(re.fullmatch('[0-9a-f]{40}', value), 'full immutable commit required')
    for value in [args.manifest_sha256, args.driver_sha256]:
        require(re.fullmatch('[0-9a-f]{64}', value), 'exact independent SHA256 required')
    metadata_raw = args.metadata.read_bytes()
    metadata = json.loads(metadata_raw)
    artifacts = metadata['artifacts'] if isinstance(metadata, dict) else metadata
    matches = [a for a in artifacts if a['id'] == args.artifact_id]
    require(len(matches) == 1, 'unique API artifact ID')
    artifact = matches[0]
    expected_name = f'free-component-f2f3-{args.run_id}-{args.attempt}'
    require(artifact['name'] == expected_name and not artifact['expired'], 'artifact name/expiration')
    require(artifact['workflow_run']['id'] == args.run_id and
            artifact['workflow_run']['head_sha'] == args.launch_commit, 'API run/head binding')
    require(re.fullmatch(r'sha256:[0-9a-f]{64}', artifact['digest']), 'API artifact digest required')
    url = os.environ['FREE_COMPONENT_ARTIFACT_URL']
    require(url.startswith('https://'), 'HTTPS materialized artifact reference required')
    with urllib.request.urlopen(url, timeout=60) as response:
        zipped = response.read(artifact['size_in_bytes'] + 1)
    require(len(zipped) == artifact['size_in_bytes'], 'API ZIP length')
    require('sha256:' + digest(zipped) == artifact['digest'], 'API ZIP digest')
    members = {}
    with zipfile.ZipFile(io.BytesIO(zipped)) as archive:
        for item in archive.infolist():
            relative(item.filename)
            require(not stat.S_ISLNK(item.external_attr >> 16), 'archive symlink forbidden')
            if item.is_dir():
                continue
            require(item.filename not in members, 'duplicate archive member')
            members[item.filename] = archive.read(item)
    for required in ['receipt.json', 'launch.json', 'manifest.json', 'verify.py',
                     'inventory.py', 'dependencies.json']:
        require(required in members, 'required evidence member missing: ' + required)
    receipt = json.loads(members['receipt.json'])
    manifest = json.loads(members['manifest.json'])
    launch = json.loads(members['launch.json'])
    require(digest(members['manifest.json']) == args.manifest_sha256 ==
            launch['manifest_sha256'] == receipt['manifest_sha256'], 'manifest hash binding')
    require(digest(members['verify.py']) == args.driver_sha256 == receipt['driver_sha256'],
            'driver hash binding')
    require(receipt['launch_commit'] == args.launch_commit and
            str(receipt['run_id']) == str(args.run_id) and
            str(receipt['run_attempt']) == str(args.attempt), 'native run binding')
    require(receipt['source_commit'] == manifest['source_commit'] == launch['source_commit'] ==
            args.source_commit, 'native source binding')
    require(receipt['phase'] == manifest['phase'] == launch['phase'], 'phase binding')
    require(receipt['stock_verdict'] is None, 'research packet must not claim a stock verdict')
    require(digest(members['dependencies.json']) == manifest['dependencies_manifest_sha256'],
            'dependency manifest binding')
    def check(name, record):
        require(name in members, 'recorded file missing: ' + name)
        raw = members[name]
        require(len(raw) == record['bytes'] and digest(raw) == record['sha256'],
                'recorded byte/hash mismatch: ' + name)
    for command in receipt['commands']:
        for stream in ['stdout', 'stderr']:
            record = command[stream]
            check(str(relative(record['path'])), record)
    for module, record in receipt['sources'].items():
        name = 'sources/' + module.replace('.', '/') + '.lean'
        check(name, record)
        if 'git_blob' in record:
            raw = members[name]
            blob = hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()
            require(blob == record['git_blob'], 'source Git blob mismatch: ' + module)
    for objects in receipt['objects'].values():
        for record in objects:
            check('objects/' + str(relative(record['path'])), record)
    status = receipt['status']
    require(status in ['FAILED', 'DEVELOPMENT_COMPILE_FAILED', 'DEVELOPMENT_COMPILE_PASSED_ONLY',
                       'VERIFIED_PHYSICAL_COMPONENT_RESEARCH'], 'terminal result required')
    if status != 'FAILED':
        require(set(receipt['sources']) == {'CanonicalR1'} |
                {m['module'] for m in manifest['modules']}, 'complete staged source inventory')
        require(receipt.get('sources_stable_at_end') is True, 'final source-stability check missing')
    if status == 'VERIFIED_PHYSICAL_COMPONENT_RESEARCH':
        require(receipt['phase'] == 'final' and receipt.get('final_gate') is True, 'final phase gate')
        require(digest(members['sources/Signatures.lean']) == manifest['signature_sha256'],
                'explicit signature source hash')
        require(all(c['exit_code'] == 0 for c in receipt['commands']), 'nonzero command in final receipt')
        expected = {n for m in manifest['modules'] if m['owned'] for n in m['audited_declarations']}
        require(set(receipt['axioms']) == expected, 'final axiom inventory incomplete')
        require(all(set(a) <= {'propext', 'Classical.choice', 'Quot.sound'}
                    for a in receipt['axioms'].values()), 'unapproved final axiom')
        labels = {c['label'] for c in receipt['commands']}
        for module in ['CanonicalR1', *[m['module'] for m in manifest['modules']], 'Signatures']:
            require('kernel-' + module in labels, 'missing final selected-module kernel replay')
    elif status.startswith('DEVELOPMENT_'):
        require(receipt['phase'] == 'development' and receipt.get('final_gate') is False,
                'development must not claim a final gate')
    for name, raw in members.items():
        put(args.out / 'artifact' / str(relative(name)), raw)
    put(args.out / 'artifact.zip', zipped)
    put(args.out / 'api-artifacts.json', metadata_raw)
    report = {
        'schema_version': 1, 'operator_session': 'sess-20261211-2242-f2f3',
        'authenticated_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
        'scope': 'GitHub transfer and exact receipt/source/log/object consistency; no new Lean execution.',
        'artifact_id': artifact['id'], 'artifact_name': artifact['name'],
        'api_metadata_sha256': digest(metadata_raw), 'zip_bytes': len(zipped), 'zip_sha256': digest(zipped),
        'run_id': args.run_id, 'run_attempt': args.attempt, 'launch_commit': args.launch_commit,
        'source_commit': args.source_commit, 'manifest_sha256': args.manifest_sha256,
        'driver_sha256': args.driver_sha256, 'collector_sha256': digest(Path(__file__).read_bytes()),
        'receipt_sha256': digest(members['receipt.json']), 'producer_status': status,
        'command_count': len(receipt['commands']), 'source_count': len(receipt['sources']),
        'object_module_count': len(receipt['objects']), 'all_recorded_file_hashes_match': True,
        'stock_verdict': None,
        'failed_modules': receipt.get('failed_modules', []),
        'skipped_modules': receipt.get('skipped_modules', []),
        'producer_failure': receipt.get('failure'),
    }
    report_path = args.out / 'authentication.json'
    if report_path.exists():
        old = json.loads(report_path.read_text())
        require(old['zip_sha256'] == report['zip_sha256'] and
                old['receipt_sha256'] == report['receipt_sha256'], 'prior authentication drift')
        report = old
    else:
        put(report_path, (json.dumps(report, indent=2) + '\n').encode())
    print(json.dumps(report, indent=2))
    for command in receipt['commands']:
        if command['exit_code'] != 0:
            print('\nFAILED COMMAND:', command['label'])
            for stream in ['stdout', 'stderr']:
                print(members[command[stream]['path']].decode(errors='replace'))


if __name__ == '__main__':
    main()
