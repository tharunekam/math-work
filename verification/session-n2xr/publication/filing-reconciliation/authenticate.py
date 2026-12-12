#!/usr/bin/env python3
"""Read-only verification of an existing public filing and accepted proof bytes.

No private key, credential, network request, publication, or Lean run is used.
The original complete checker artifact is independently archived elsewhere.
"""
import base64
import datetime
import hashlib
import json
from pathlib import Path
import zipfile

HERE = Path(__file__).resolve().parent
RUN = HERE.parents[1] / 'stock-run-48915412494'
PATH = 'proofs/Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R3.H1.R2.H1.lean'
SOURCE_SHA = '3900e4f360ea71dff97c25ae535409860cd44d3a3b1a73f0ca45cddefe3cd409'
BLOB = '39c726bdf4a8ca45ba101a460c9cd6bca2aa35d5'
COMMIT = 'fe0c9fe5ca86b0d7f9fe746e85dfb12fd8b729ab'
TREE = '93b024d561903560899db51c1c3c3cc7d8654b81'
BASE = 'c222c2e6059b7489cb6a4632beb43a73ba3f210b'
ENV = '09b7bcfda92fe8b3095ed966'
ZIP_SHA = '5190e92bd7e68e5fab5ef47535c90fd521488ff003e38b753bb7b5c3fafe37ff'
def sha(b): return hashlib.sha256(b).hexdigest()
def read(name): return json.loads((HERE / name).read_bytes())
def blob(b): return hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()

source = (HERE / 'accepted-fork-source.lean').read_bytes()
assert (len(source), sha(source), blob(source)) == (523692, SOURCE_SHA, BLOB)
api = read('accepted-fork-source-api-readback.json')
assert api['ref'] == COMMIT and api['sha'] == BLOB and api['proof_path'] == PATH
archive = (RUN / 'artifact.zip').read_bytes()
assert sha(archive) == ZIP_SHA
with zipfile.ZipFile(RUN / 'artifact.zip') as z:
    assert source == z.read('submission.lean')
    for item in ('receipt.json', 'verdict.json'):
        assert z.read(item) == (HERE / ('accepted-stock-' + item)).read_bytes()
receipt = read('accepted-stock-receipt.json')
verdict = read('accepted-stock-verdict.json')
assert receipt['source_sha256'] == SOURCE_SHA and receipt['source_bytes'] == len(source)
assert receipt['proof_blob'] == BLOB and receipt['tested_commit'] == COMMIT
assert receipt['tested_tree'] == TREE and receipt['base_commit'] == BASE
assert receipt['exit_code'] == 0 and receipt['verification_mode'] == 'submission_replay'
assert receipt['verdict'] == verdict and verdict['file'] == PATH
assert verdict['ok'] is True and verdict['verdict'] == 'accepted' and verdict['errors'] == []
assert receipt['submission_binding']['parents'] == [BASE]
assert receipt['submission_binding']['proof_bytes'] == 523692
assert receipt['submission_binding']['proof_sha256'] == SOURCE_SHA
assert receipt['submission_binding']['proof_blob'] == BLOB
assert receipt['submission_binding']['diff'] == 'A\t' + PATH

queue_http = read('signed-queue-http.json')
assert queue_http['http_status'] == 200
assert sha(queue_http['body'].encode()) == queue_http['sha256']
queue = json.loads(queue_http['body'])
assert queue['enabled'] is True and queue['live'] is True
assert list(queue['earliest']) == [PATH]
q = queue['earliest'][PATH]
assert q == {'seq': 85121, 'handle': 'tharunekam', 'receivedAt': '2026-12-12T02:49:46.553Z'}
for name in ('e64-live-receipt', 'h3-live-receipt', 'live-envelope'):
    http = read(name + '-http.json')
    raw = (HERE / (name + '.json')).read_bytes()
    assert http['status'] == 200 and http['bytes'] == len(raw) and http['sha256'] == sha(raw)
signed = read('e64-live-receipt.json')
env = read('live-envelope.json')
assert env['id'] == ENV and env['handle'] == 'tharunekam'
assert env['received_at'] == q['receivedAt'] and env['state'] == 'live'
assert env['files'] == env['accepted'] == 3 and env['rejected'] == []
entries = [x for x in env['receipts'] if x['path'] == PATH]
assert len(entries) == 1
entry = entries[0]
assert entry['seq'] == signed['seq'] == q['seq'] == 85121
assert entry['gitBlob'] == BLOB and entry['sha256'] == SOURCE_SHA
assert entry['state'] == signed['state'] == 'queued'
assert entry['handle'] == signed['handle'] == 'tharunekam'
assert entry['receivedAt'] == signed['receivedAt'] == q['receivedAt']
assert entry['submission'] == ENV and signed['submission'] == '/api/submissions/' + ENV
assert signed['path'] == PATH
line = ' '.join(['r1', str(entry['seq']), entry['receivedAt'], entry['handle'], PATH,
                 BLOB, SOURCE_SHA, ENV, entry['sigDigest'], entry['prevHash']])
assert signed['line'] == line and signed['entryHash'] == entry['entryHash'] == sha(line.encode())
manifest_line = 'file ' + PATH + ' ' + BLOB + ' ' + SOURCE_SHA
assert env['manifest'].splitlines().count(manifest_line) == 1
assert (HERE / 'manifest.txt').read_bytes() == env['manifest'].encode()
assert (HERE / 'signature.sshsig').read_bytes() == env['signature'].encode()
sig = base64.b64decode(''.join(x for x in env['signature'].splitlines() if not x.startswith('-----')), validate=True)
assert sig.startswith(b'SSHSIG') and sha(sig) == entry['sigDigest']
signature_check = read('signature-check.json')
assert signature_check['exit_code'] == 0 and signature_check['stdin_sha256'] == sha(env['manifest'].encode())
assert signature_check['stdout'] == (HERE / 'signature-check.stdout').read_text()
assert signature_check['stderr'] == (HERE / 'signature-check.stderr').read_text() == ''

h3 = read('h3-live-receipt.json')
h3_release = read('peer-h3-release.json')
assert h3_release['status'] == 'SUBMITTED_QUEUED' and h3_release['ownership'] == 'COMPLETED_RELEASED'
assert h3_release['receipt_id'] == h3['seq'] == 85120
assert h3_release['raw_receipt_sha256'] == sha((HERE / 'h3-live-receipt.json').read_bytes())
assert h3_release['raw_envelope_sha256'] == sha((HERE / 'live-envelope.json').read_bytes())
assert h3['entryHash'] == entry['prevHash']
h3_entries = [x for x in env['receipts'] if x['path'] == h3_release['path']]
assert len(h3_entries) == 1
assert h3_entries[0]['gitBlob'] == h3_release['source_git_blob']
assert h3_entries[0]['sha256'] == h3_release['source_sha256']
assert h3_entries[0]['state'] == h3['state'] == 'queued'

result = {
    'schema': 'exact-signed-filing-source-reconciliation-v1',
    'session_id': 'sess-20261211-2304-n2xr',
    'scope': 'parent_signed_receipt_reconciliation_n2xr',
    'authentication': 'PASS', 'publication_status': 'SUBMITTED_QUEUED',
    'observed_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'receipt_id': 85121, 'receipt_url': 'https://lefttosolve.com/r/85121',
    'submission_id': ENV, 'handle': 'tharunekam', 'received_at': q['receivedAt'],
    'path': PATH, 'source_bytes': len(source), 'source_sha256': sha(source), 'source_git_blob': blob(source),
    'complete_fork_source_retrieved_and_rehashed': True,
    'complete_fork_source_equals_original_accepted_zip': True,
    'accepted_fork_commit': COMMIT, 'accepted_fork_tree': TREE, 'canonical_base': BASE,
    'accepted_stock_run': 48915412494, 'accepted_zip_sha256': ZIP_SHA,
    'accepted_raw_receipt_sha256': sha((HERE / 'accepted-stock-receipt.json').read_bytes()),
    'accepted_raw_verdict_sha256': sha((HERE / 'accepted-stock-verdict.json').read_bytes()),
    'entry_hash': entry['entryHash'], 'signature_digest': entry['sigDigest'],
    'receipt_entry_hash_matches_sha256_line': True,
    'unique_signed_manifest_line': manifest_line,
    'embedded_public_key_signature_check_exit_code': signature_check['exit_code'],
    'account_key_ownership_independently_verified': False,
    'per_file_state': signed['state'], 'envelope_accepted_ingress_count': env['accepted'],
    'raw_receipt_sha256': sha((HERE / 'e64-live-receipt.json').read_bytes()),
    'raw_envelope_sha256': sha((HERE / 'live-envelope.json').read_bytes()),
    'peer_h3_release_commit': '666f99319614427f0a5d4fb389fb94762d5210d3',
    'peer_h3_current_status': h3_release['status'],
    'peer_h3_reconciliation_scope_released': True,
    'processing_acceptance_observed': False, 'upstream_merge_observed': False,
    'new_filing_or_lean_run_performed': False,
    'limits': [
        'Envelope accepted=3 is ingress count; per-file state remains queued, not proof-processing acceptance.',
        'The SSH signature matches the public manifest and its embedded public key. No credential or private key was accessed; independent GitHub-account key ownership was not checked.',
        'The raw GitHub source URL returned HTTP 429; its failure is preserved. The GitHub connector subsequently returned the complete immutable source, which was rehashed and compared byte-for-byte with the original accepted ZIP.',
        'This reconciles the exact bounded E64 parent only, preserving child PR 259847 and all peer claims.',
        'No publisher host identity, scheduler execution, upstream merge, full Erdos64 result, or leaderboard credit is inferred.'
    ]
}
(HERE / 'authentication.json').write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps(result, indent=2))
