#!/usr/bin/env python3
"""Independently authenticate the downloaded row737 archive; never execute Lean."""
from pathlib import Path, PurePosixPath
from datetime import datetime, timezone
import hashlib, json, re, stat, zipfile, zlib

ROOT = Path('/workspace/scratch/67c9953d4cb1/audit/row737-run49251298860')
EXPECTED = json.loads((ROOT / 'zip-expected.json').read_text())
FINAL = EXPECTED['final']
ARCHIVE = ROOT / 'artifact.zip'
SOURCE = Path('/workspace/scratch/67c9953d4cb1/e1052')
OUT = SOURCE / 'verification/erdos1052/session-3beb/rows737-739-740/runs/49251298860/row737'
OUT.mkdir(parents=True, exist_ok=True)
def digest(b):
    return hashlib.sha256(b).hexdigest()
def blob(b):
    return hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()
def write_once(path, b):
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists():
        assert path.read_bytes() == b, str(path) + ' already differs'
    else:
        path.write_bytes(b)
def json_bytes(x):
    return (json.dumps(x, indent=2, sort_keys=True) + '\n').encode()
zip_bytes = ARCHIVE.read_bytes()
assert len(zip_bytes) == EXPECTED['artifact']['size_in_bytes']
assert 'sha256:' + digest(zip_bytes) == EXPECTED['artifact']['digest']
with zipfile.ZipFile(ARCHIVE) as z:
    infos = z.infolist()
    names = [x.filename for x in infos]
    assert len(names) == len(set(names)) == 400
    members = {}
    for info in infos:
        parts = PurePosixPath(info.filename).parts
        assert not info.filename.startswith('/') and '..' not in parts
        assert not info.is_dir() and not stat.S_ISLNK(info.external_attr >> 16)
        b = z.read(info)
        assert len(b) == info.file_size
        assert (zlib.crc32(b) & 0xffffffff) == info.CRC
        members[info.filename] = dict(path=info.filename, bytes=len(b),
            compressed_bytes=info.compress_size, crc32=f'{info.CRC:08x}', sha256=digest(b))
    text_checks = []
    for x in EXPECTED['text_files']:
        name = 'results/' + x['path']
        b = z.read(name)
        assert len(b) == x['bytes'] and digest(b) == x['sha256'] and blob(b) == x['git_blob']
        text_checks.append(x['path'])
        write_once(OUT / 'text' / x['path'], b)
    source_checks = []
    for x in EXPECTED['source_checks']:
        name = 'results/' + x['snapshot_path']
        b = z.read(name)
        assert len(b) == x['bytes'] and digest(b) == x['sha256'] and blob(b) == x['git_blob_sha1']
        assert digest(b) == x['snapshot_sha256']
        source_checks.append(dict(path=x['path'], bytes=len(b), sha256=digest(b),
                                  git_blob_sha1=blob(b), source_commit=FINAL['source_commit']))
    object_checks = []
    for p, x in EXPECTED['objects'].items():
        b = z.read('results/build/' + p)
        assert len(b) == x['bytes'] and digest(b) == x['sha256']
        object_checks.append(dict(path=p, bytes=len(b), sha256=digest(b)))
    assert len(object_checks) == 38 and len(source_checks) == 40 and len(text_checks) == 314
    expected_oleans = {'results/build/' + p for p in EXPECTED['objects']}
    assert {n for n in names if n.endswith('.olean')} == expected_oleans
    assert not any(n.endswith(('.olean.server', '.olean.private')) for n in names)
    root_source = 'lemmas/E1052H3Ced9/remaining/PureNumericDefault.lean'
    guard_source = 'verification/erdos1052/session-3beb/rows737-739-740/foundation/Row737ExplicitContracts3beb.lean'
    assert z.read('results/build/PureNumericDefault.lean') == z.read('results/source-snapshot/' + root_source)
    assert z.read('results/build/E1052RecoveryContractsRow737.lean') == z.read('results/source-snapshot/' + guard_source)
    checker = z.read('results/verifier-source.py')
    assert len(checker) == FINAL['verifier_source']['bytes']
    assert digest(checker) == FINAL['verifier_source']['sha256']
    assert blob(checker) == FINAL['verifier_source']['git_blob_sha1']
    assert checker == (SOURCE / 'verification/erdos1052/session-3beb/rows737-739-740/checker/run_checks.py').read_bytes()
    sdk_body = z.read('results/sdk-objects.json')
    assert len(sdk_body) == FINAL['sdk_inventory']['bytes']
    assert digest(sdk_body) == FINAL['sdk_inventory']['sha256']
    assert FINAL['evidence_files']['sdk-objects.json'] == dict(bytes=len(sdk_body), sha256=digest(sdk_body))
    sdk = json.loads(sdk_body)
    assert len(sdk) == FINAL['sdk_inventory']['object_count'] == 7496
    for p, x in sdk.items():
        assert not p.startswith('/') and '..' not in PurePosixPath(p).parts
        assert isinstance(x['bytes'], int) and x['bytes'] >= 0 and re.fullmatch(r'[0-9a-f]{64}', x['sha256'])
    for binary, sha in FINAL['toolchain']['binary_sha256'].items():
        assert sdk['bin/' + binary]['sha256'] == sha
    imports = json.loads(z.read('results/imports.json'))
    for module in imports['graph']['PureNumericDefault']:
        assert 'lib/lean/' + module.replace('.', '/') + '.olean' in sdk
    assert z.read('results/process.lock') == b''
    request_body = z.read('setup/request.json')
    assert digest(request_body) == EXPECTED['request_sha256']
    request = json.loads(request_body)
    assert request_body == (SOURCE / 'verification/erdos1052/session-3beb/rows737-739-740/checker/request.prepared.json').read_bytes()
    assert z.read('setup/runtime.exit') == b'0\n'
    assert z.read('setup/lean-version.txt').decode().strip() == FINAL['toolchain']['version']
    runtime_log = z.read('setup/runtime.log').decode()
    assert '/home/runner/work/_temp/lean-4.33.1-linux.tar.zst: OK' in runtime_log
    assert '/home/runner/work/_temp/lean-4.33.1-linux/bin/lean: OK' in runtime_log
    assert '/home/runner/work/_temp/lean-4.33.1-linux/bin/leanchecker: OK' in runtime_log
    expected_members = {'results/' + x['path'] for x in EXPECTED['text_files']}
    expected_members |= {'results/' + x['snapshot_path'] for x in EXPECTED['source_checks']}
    expected_members |= expected_oleans
    expected_members |= {'results/build/PureNumericDefault.lean', 'results/build/E1052RecoveryContractsRow737.lean',
        'results/sdk-objects.json', 'results/verifier-source.py', 'results/process.lock',
        'setup/runtime.exit', 'setup/runtime.log', 'setup/request.json', 'setup/lean-version.txt'}
    assert set(names) == expected_members
    write_once(OUT / 'artifact-text/sdk-objects.json', sdk_body)
    for p in ['runtime.exit', 'runtime.log', 'request.json', 'lean-version.txt']:
        write_once(OUT / 'artifact-text/setup' / p, z.read('setup/' + p))
    write_once(OUT / 'artifact-text/verifier-source.py', checker)
    boundary = (
        'The actual ZIP and all 400 member bodies were downloaded and read. The 40 copied input sources, '
        '38 generated native project objects, two build-source copies and verifier source are inside this ZIP '
        'and their bytes were independently hashed. The complete 7,496-entry SDK inventory document is also '
        'inside this ZIP and its document bytes were independently hashed; the SDK release archive and SDK '
        'object/binary payloads themselves are outside this ZIP. Those external runtime payloads remain bound '
        'by the reviewed producer checksum checks and the sealed inventory, and were not independently '
        'downloaded or rehashed during this artifact review. No Lean execution or workflow rerun was performed.')
    review = dict(
        status='PASS_INDEPENDENT_ZIP_AUTHENTICATION',
        session_id='sess-20261214-0600-3beb',
        reviewer='/root/swarm_audit',
        reviewed_at_utc=datetime.now(timezone.utc).isoformat(),
        run_id=49251298860, run_attempt=1, job_id=151521773824, row=737,
        controls_commit='8223439d0dde70f1d175973f78713ca4f01efeb3',
        source_commit=FINAL['source_commit'],
        artifact=dict(id=EXPECTED['artifact']['id'], name=EXPECTED['artifact']['name'],
                      bytes=len(zip_bytes), sha256=digest(zip_bytes),
                      api_digest_matches_actual=True, api_size_matches_actual=True),
        member_count=len(members), total_member_bytes=sum(x['bytes'] for x in members.values()),
        all_zip_crc32_checks_passed=True, all_members_unique_safe_regular=True,
        exact_member_set_verified=True, text_log_files_matched=len(text_checks),
        bound_input_sources_verified=source_checks, generated_objects_verified=object_checks,
        forbidden_sidecars_absent=True, original_and_guard_copies_equal=True,
        verifier_body_matches_reviewed_control=True, request_body_matches_reviewed_request=True,
        sdk_inventory=dict(document_bytes=len(sdk_body), document_sha256=digest(sdk_body),
                           object_count=len(sdk), runtime_binary_entries_match_pins=True,
                           fresh_root_sdk_imports_present=True, payloads_inside_zip=False),
        runtime_setup_exit_code=0, explicit_native_rerun=False, boundary=boundary,
        members=[members[p] for p in sorted(members)])
    write_once(OUT / 'zip-authentication.json', json_bytes(review))
    md = f"""# Row737 ZIP authentication

**PASS.** Artifact {EXPECTED['artifact']['id']} for run 49251298860, attempt 1, job 151521773824 was actually downloaded and read.

- ZIP: {len(zip_bytes):,} bytes; SHA256 `{digest(zip_bytes)}`, equal to both GitHub API metadata and the upload log.
- All 400 members have unique safe regular paths, valid CRC32 values and independently computed SHA256 values.
- All 314 reconstructed text receipt files match their ZIP member bodies exactly.
- All 40 copied input sources match the frozen source commit `{FINAL['source_commit']}`, including their SHA256, Git blob SHA1 and byte counts.
- All 38 generated native objects match the sealed object manifest. The exact object set is present and no server/private sidecars exist.
- The two build-source copies, verifier body, finalized request and runtime setup records match their reviewed bindings.
- The complete SDK inventory document contains 7,496 entries and hashes to `{digest(sdk_body)}`.

## Exact verification boundary

{boundary}

The complete member hash manifest is in `zip-authentication.json`. The full SDK inventory document and runtime setup receipts are retained in `artifact-text/`. The compressed ZIP remains at the local analysis path; it is not duplicated in the Git receipt commit. GitHub retains the original artifact with its authenticated digest.
"""
    write_once(OUT / 'zip-authentication.md', md.encode())
    print(json.dumps({k: review[k] for k in ['status','artifact','member_count','total_member_bytes','text_log_files_matched','sdk_inventory','boundary']}, indent=2))
