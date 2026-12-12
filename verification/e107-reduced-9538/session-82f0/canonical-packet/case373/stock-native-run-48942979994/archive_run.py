"""Losslessly archive accepted Case373 evidence for sess-20261211-2255-82f0.

Transport only: no Lean run, no new acceptance test, no object extraction.
"""
from pathlib import Path
from datetime import datetime, timezone
import gzip
import hashlib
import json
import shutil
import zipfile

SESSION = 'sess-20261211-2255-82f0'
RUN, JOB, WORKFLOW, ARTIFACT = 48942979994, 150532116969, 450800285, 16604233156
HEAD = '0441ed776c053db294c617203e41fa13f69db518'
SRC = Path(__file__).resolve().parent
REPO = Path('/workspace/scratch/91ecf0fdc17d/proofscope-e107-82f0')
SCOPE = REPO / 'verification/e107-reduced-9538/session-82f0/canonical-packet/case373'
DEST = SCOPE / f'stock-native-run-{RUN}'
READER = SCOPE / 'independent-review/artifact-reader'
ZIP_SHA = 'a9296336f9468f5eb08b094ffc8a7b44c95a9b407cffeefb01727d688ddc70ba'
ZIP_BYTES, PART_BYTES = 34721281, 8 * 1024 * 1024
AUDIT_SHA = '62c72064fb1f7fba51922061a8035b77ec44439479433c8372f6d45bb0035690'
READER_SHA = '46a694b701cc9fc9367a6e4c3f71bf57acf279e149d4f62919f48b8943edaea7'

def fp(b):
    return {'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()}

def file_fp(p):
    size = p.stat().st_size
    h, g = hashlib.sha256(), hashlib.sha1(b'blob ' + str(size).encode() + b'\0')
    with p.open('rb') as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b''):
            h.update(block)
            g.update(block)
    return {'bytes': size, 'sha256': h.hexdigest(), 'git_blob': g.hexdigest()}

def save(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes((json.dumps(value, indent=2, sort_keys=True) + '\n').encode())

audit = json.loads((SRC / 'independent-audit.json').read_bytes())
assert file_fp(SRC / 'independent-audit.json')['sha256'] == AUDIT_SHA
assert audit['complete'] is True and audit['failure'] is None and audit['checks'] == 2109
assert audit['run_id'] == RUN and audit['head_sha'] == HEAD
assert audit['artifact_id'] == ARTIFACT and audit['artifact_sha256'] == ZIP_SHA
assert audit['stock_stages'] == 4
assert audit['strict_compiler_passes'] == audit['independent_kernel_passes'] == 5
assert audit['exact_type_checks'] == 4 and len(audit['public_axiom_reports']) == 8
assert len(audit['commands']) == 14 and audit['trusted_files'] == 104
assert file_fp(READER / 'audit_artifact.py')['sha256'] == READER_SHA
original = file_fp(SRC / 'original-artifact.zip')
assert original['sha256'] == ZIP_SHA and original['bytes'] == ZIP_BYTES
assert not DEST.exists(), 'Do not overwrite a previously frozen archive'
DEST.mkdir(parents=True)
for rel in ('independent-audit.json', 'job.log', 'download-receipt.json', 'archive_run.py'):
    shutil.copyfile(SRC / rel, DEST / rel)
for dirname in ('metadata', 'authenticated-text'):
    for path in sorted((SRC / dirname).rglob('*')):
        if path.is_file():
            output = DEST / path.relative_to(SRC)
            output.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(path, output)

# Write consecutive original bytes directly to the authoritative archive.
# No scratch part copy or base64 upload duplicate is created.
parts = DEST / 'original-artifact.parts'
parts.mkdir()
rows, offset = [], 0
with (SRC / 'original-artifact.zip').open('rb') as stream:
    while block := stream.read(PART_BYTES):
        name = f'part-{len(rows):03d}.bin'
        (parts / name).write_bytes(block)
        rows.append({'path': name, 'offset': offset, **fp(block)})
        offset += len(block)
assert len(rows) == 5 and offset == ZIP_BYTES
reassembled, total = hashlib.sha256(), 0
for row in rows:
    path = parts / row['path']
    assert file_fp(path) == {key: row[key] for key in ('bytes', 'sha256', 'git_blob')}
    with path.open('rb') as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b''):
            reassembled.update(block)
            total += len(block)
assert total == ZIP_BYTES and reassembled.hexdigest() == ZIP_SHA
save(parts / 'manifest.json', {
    'schema': 'exact-original-artifact-binary-parts-v1', 'session': SESSION,
    'artifact_id': ARTIFACT, 'run_id': RUN, 'run_attempt': 1,
    'original_name': f'e107-packet-case373-82f0-{RUN}-1.zip', 'original': original,
    'format': 'Raw consecutive original ZIP bytes, no added headers or transformations.',
    'part_size_limit': PART_BYTES, 'parts': rows, 'reassembly_stream_verified': True,
})

# Reuse the frozen reader's authenticated member identities. Hash only the
# remaining metadata members to complete the original ZIP inventory.
known_rows = json.loads(gzip.decompress((SRC / 'authenticated-text/member-identities.json.gz').read_bytes()))
known = {row['path']: {key: row[key] for key in ('bytes', 'sha256', 'git_blob')} for row in known_rows}
index = []
with zipfile.ZipFile(SRC / 'original-artifact.zip') as archive:
    candidates = [info.filename for info in archive.infolist() if info.filename.endswith('/result/summary.json')]
    assert len(candidates) == 1
    prefix = candidates[0][:-len('summary.json')]
    for info in archive.infolist():
        rel = info.filename[len(prefix):] if info.filename.startswith(prefix) else None
        if rel in known:
            identity = known[rel]
            assert identity['bytes'] == info.file_size
        else:
            h, g = hashlib.sha256(), hashlib.sha1(b'blob ' + str(info.file_size).encode() + b'\0')
            with archive.open(info) as stream:
                for block in iter(lambda: stream.read(1024 * 1024), b''):
                    h.update(block)
                    g.update(block)
            identity = {'bytes': info.file_size, 'sha256': h.hexdigest(), 'git_blob': g.hexdigest()}
        index.append({'path': info.filename, 'compressed_bytes': info.compress_size,
                      'compression': info.compress_type, 'crc32': f'{info.CRC:08x}',
                      'directory': info.is_dir(), **identity})
assert len(index) == audit['zip_members'] == 255
index_bytes = (json.dumps(index, sort_keys=True) + '\n').encode()
(DEST / 'zip-member-index.json.gz').write_bytes(gzip.compress(index_bytes, mtime=0))

summary = json.loads((DEST / 'authenticated-text/summary.json').read_bytes())
native = []
for module, state in summary['native'].items():
    native.append({'module': module, 'source': state['source'],
                   'object_files': len(state['objects']),
                   'object_and_sidecar_bytes': sum(row['bytes'] for row in state['objects'].values()),
                   'compiler_seconds': state['compiler']['seconds'],
                   'kernel_seconds': state['kernel']['seconds']})
jobs = json.loads((DEST / 'metadata/jobs-final.json').read_bytes())
job = next(row for row in jobs['jobs'] if row['id'] == JOB)
step = next(row for row in job['steps'] if row['name'] == 'Check the exact Case373 chain with both gates')
def elapsed(row):
    return (datetime.fromisoformat(row['completed_at']) - datetime.fromisoformat(row['started_at'])).total_seconds()
save(DEST / 'resource-profile.json', {
    'session': SESSION, 'run_id': RUN, 'actual_head': HEAD,
    'commands': audit['commands'], 'native_modules': native,
    'total_recorded_command_seconds': sum(row['seconds'] for row in audit['commands']),
    'maximum_measured_command_rss_kib': max(row['max_rss_kib'] for row in audit['commands']),
    'combined_gate_step': {**step, 'elapsed_seconds': elapsed(step)},
    'job_timing': {'started_at': job['started_at'], 'completed_at': job['completed_at'], 'elapsed_seconds': elapsed(job)},
    'measurement_scope': 'Actual /usr/bin/time -v for each whole wrapped command; not a prediction for larger packets.',
    'native_objects_extracted': False,
})
save(DEST / 'archive-verification.json', {
    'session': SESSION, 'observed_utc': datetime.now(timezone.utc).isoformat(),
    'status': 'AUTHENTICATED_CASE373_PASS_ORIGINAL_BYTES_PRESERVED',
    'run_id': RUN, 'job_id': JOB, 'workflow_id': WORKFLOW, 'attempt': 1,
    'activation_head': HEAD,
    'source_and_gate_checkpoint': 'aa6f85034df913859c436111b3e038ba0347aba7',
    'reader_checkpoint': 'd2bc55dac30596ae3b0bd86d7c75d388eec019e7',
    'original_artifact': original, 'part_count': 5, 'part_stream_reassembly_verified': True,
    'all_zip_members_indexed': audit['zip_members'], 'checksummed_result_members': audit['checksummed_result_files'],
    'reader_static_assertion_sites': 100, 'reader_evaluated_assertions': audit['checks'],
    'retained_original_text_members': audit['retained_text_files'],
    'audit': file_fp(DEST / 'independent-audit.json'),
    'raw_summary': file_fp(DEST / 'authenticated-text/summary.json'),
    'reader': file_fp(READER / 'audit_artifact.py'),
    'zip_member_index': file_fp(DEST / 'zip-member-index.json.gz'),
    'scope': 'Genuine canonical conditional root, quadrant [256,512), intermediate [366,376), and leaves 373–375. All other range hypotheses remain explicit.',
    'stock_stages': 4, 'strict_compiler_fresh_kernel_pairs': 5, 'exact_type_examples': 4, 'named_axiom_audits': 8,
    'canonical_ancestors': 6, 'trusted_upstream_files': 98,
    'new_lean_execution_by_auditor': False, 'native_objects_extracted': False,
    'root_problem_proved': False, 'all_990_canonical_leaves_proved': False, 'publication_performed': False,
    'evidence_limit': audit['evidence_limit'],
})

readme = '''# E107 Case373: authenticated acceptance

Session: sess-20261211-2255-82f0

Run 48942979994, attempt 1, job 150532116969, workflow 450800285,
activation 0441ed776c053db294c617203e41fa13f69db518.

The independently reviewed reader with 100 static check sites authenticated
the original artifact with 2,109 evaluated assertions. All four stock stages,
five strict compiler/fresh-kernel pairs, four exact-type examples, and eight
ordered named axiom reports passed. Only propext, Classical.choice, and
Quot.sound occur in these reports. The six genuine canonical ancestors,
all 98 trusted upstream files, runtime pins, controls and candidate bytes match.

This checks the conditional root, the [256,512) quadrant reduction, the
[366,376) intermediate reduction, and the exact leaves i=373,374,375. All other range
hypotheses remain explicit. It does not prove all 990 leaves or the registered
problem, and performs no publication.

The historical checked upstream pin remains
e1153699066dbbc514af8075a7af96bf1d6ac733. The separate current-main comparison
records equality of the mathematical inputs and invoked checker closure;
the historical complete tools-tree pin has not been silently refreshed.

The original 34,721,281-byte artifact is stored as five raw consecutive parts
under original-artifact.parts/. Concatenation has SHA256
a9296336f9468f5eb08b094ffc8a7b44c95a9b407cffeefb01727d688ddc70ba.
The full member index and part manifest preserve every original ZIP byte.
No ZIP member or native object was rewritten. Objects were streamed inside
the ZIP for hashing; no object was extracted into the workspace.

The frozen reader and exact source inputs are in the sibling
independent-review/artifact-reader/ directory, durably recorded at d2bc55da.
The 77 retained original text members are preserved byte-for-byte under
authenticated-text/. job.log is the connector-decoded GitHub job log;
original command stdout/stderr/resources remain in the ZIP and retained tree.
The unchanged stock checker retains only the last 6000 inner Lean-log
characters; the complete outer command streams are preserved.

The combined gate step ran 06:45:38–07:03:23 UTC (1065 seconds). The job ran
06:42:21–07:03:29 UTC (1268 seconds). resource-profile.json records every
measured command and module, without extrapolating future runtime or memory.

For a repeat audit, concatenate part-000.bin through part-004.bin in manifest
order, verify the recorded size and SHA256, and supply the reconstructed ZIP
to the frozen reader with --metadata metadata/ and
--sources ../independent-review/artifact-reader/sources/.
'''
(DEST / 'README.md').write_bytes(readme.encode())
files = [path for path in sorted(DEST.rglob('*')) if path.is_file() and path.name != 'staging-manifest.json']
manifest = {'session': SESSION, 'status': 'AUTHENTICATED_CASE373_PASS_READY_FOR_NATIVE_READBACK',
            'run_id': RUN, 'archive_root': str(DEST.relative_to(REPO)),
            'files': [{'path': str(path.relative_to(REPO)), **file_fp(path)} for path in files]}
save(DEST / 'staging-manifest.json', manifest)
save(SRC / 'archive-ready.json', {
    'session': SESSION, 'repository': str(REPO),
    'manifest': {'path': str((DEST / 'staging-manifest.json').relative_to(REPO)), **file_fp(DEST / 'staging-manifest.json')},
    'file_count_excluding_manifest': len(files), 'archive_bytes': sum(path.stat().st_size for path in files),
    'original_zip_cache_retained': str(SRC / 'original-artifact.zip'),
    'retire_cache_only_after_native_part_reassembly_readback': True,
})
print((SRC / 'archive-ready.json').read_text())
