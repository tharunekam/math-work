from pathlib import Path
from datetime import datetime, timezone
import base64
import hashlib
import json

ROOT = Path.cwd()
OUT = ROOT / 'completed_runtime_evidence_publish'
PREFIX = 'research/math-fleet/workers/w08/runs/20261130T0851Z/'
entries = []
receipts = {}

def digest(data):
    return hashlib.sha256(data).hexdigest()

def add(path, data):
    content = data.decode('utf-8')
    entries.append({'path': path, 'mode': '100644', 'type': 'blob', 'content': content})
    return {'path': path, 'bytes': len(data), 'sha256': digest(data)}

for name in ('a267861', 'a275656', 'a401368'):
    prefix = PREFIX + name + '/official-success/'
    metadata = ROOT / 'run-evidence' / (name + '-metadata')
    official = ROOT / 'run-evidence' / (name + '-official')
    review = ROOT / (name + '_review')
    expected = json.loads((metadata / 'expected.json').read_text())
    audit = json.loads((official / 'AUDIT.json').read_text())
    assert audit['status'] == 'PASS_ACTUAL_OFFICIAL_ARTIFACT_AUDIT'
    assert audit['source_commit_S'] == expected['source_commit_S']
    assert audit['workflow_commit_W'] == expected['workflow_commit_W']
    assert audit['proof_sha256'] == expected['proof_sha256']
    archive = (metadata / 'artifact.zip').read_bytes()
    assert len(archive) == expected['actual_artifact']['size_in_bytes']
    assert 'sha256:' + digest(archive) == expected['actual_artifact']['digest']
    manifest = []
    for source in sorted(official.rglob('*')):
        if source.is_file():
            manifest.append(add(prefix + str(source.relative_to(official)), source.read_bytes()))
    manifest.append(add(prefix + 'expected.json', (metadata / 'expected.json').read_bytes()))
    manifest.append(add(prefix + 'artifact.zip.base64', base64.b64encode(archive) + b'\n'))
    for filename in ('HOSTED_INDEPENDENT_REVIEW.md', 'HOSTED_INDEPENDENT_REVIEW.json'):
        manifest.append(add(prefix + filename, (review / filename).read_bytes()))
    auditor = ROOT / (name + '_verification') / 'verify_artifact.py'
    assert digest(auditor.read_bytes()) == audit['auditor_sha256']
    manifest.append(add(prefix + 'verify_artifact.py', auditor.read_bytes()))
    receipt = {
        'schema_version': 1,
        'repository': 'tharunekam/open-math-agents',
        'target_id': expected['target_id'],
        'proof_source_commit_S': expected['source_commit_S'],
        'workflow_commit_W': expected['workflow_commit_W'],
        'proof_sha256': expected['proof_sha256'],
        'run_id': expected['actual_run']['id'],
        'job_id': expected['actual_job']['id'],
        'run_attempt': expected['actual_run']['run_attempt'],
        'artifact_id': expected['actual_artifact']['id'],
        'artifact_sha256': digest(archive),
        'actual_artifact_audit': audit['status'],
        'compiled_sha256': audit['compiled_sha256'],
        'statement_guard': audit['statement_guard'],
        'axioms': audit['axioms'],
        'independent_review_sha256': digest((review / 'HOSTED_INDEPENDENT_REVIEW.json').read_bytes()),
        'catalogue_pr_accepted': False,
        'parent_conjecture_closed': False,
        'archive_encoding': 'RFC4648 base64; decode artifact.zip.base64 to recover the exact authenticated archive',
        'files': manifest,
    }
    add(prefix + 'ACTUAL_VERIFICATION_RECEIPT.json', (json.dumps(receipt, indent=2) + '\n').encode())
    receipts[name] = receipt

assert len(entries) == len({entry['path'] for entry in entries})
content = (json.dumps(entries, indent=2, ensure_ascii=False) + '\n').encode()
(OUT / 'CONTENT_ENTRIES.json').write_bytes(content)
(OUT / 'PACKAGE_BINDINGS.json').write_text(json.dumps({
    'schema_version': 1,
    'created_at': datetime.now(timezone.utc).isoformat(),
    'entries': len(entries),
    'bytes': len(content),
    'characters': len(content.decode()),
    'sha256': digest(content),
    'targets': {name: {key: value for key, value in receipt.items() if key != 'files'} for name, receipt in receipts.items()},
    'stable_request_driver_workflow_modified': False,
}, indent=2) + '\n')
print((OUT / 'PACKAGE_BINDINGS.json').read_text())
