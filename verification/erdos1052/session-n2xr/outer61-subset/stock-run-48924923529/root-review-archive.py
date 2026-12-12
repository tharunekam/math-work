"""Root publication gate: bind the original actual-fork artifact to exact bytes.

Read-only toward proof, raw artifact and compiler output. Does not run Lean.
"""
from pathlib import Path, PurePosixPath
import hashlib, importlib.util, json, re, zipfile
from datetime import datetime, timezone

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
ARCHIVE = HERE / 'archive'
checks = []
def check(name, condition):
    if not condition:
        raise AssertionError(name)
    checks.append(name)
def sha(data):
    return hashlib.sha256(data).hexdigest()
def blob(data):
    return hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()
def read_json(name):
    return json.loads((HERE / name).read_text())

source_sha = 'e53c986afef19239a5c29ade6802535c1e3abec88aee1d09c8c41badac09f978'
fork = '5dd8a0aba524b192d578bdd835a4765744977a53'
tree = '05ca1320b99e68e147e58d29acb07ae4dd801ed0'
base = '3a940323db2da627117089ffd0895be86517d379'
worker = 'cef3d622e457234987c04b8fdce783efdab7878f'
zip_sha = '9f96f510a027d24b2df06a54a47d60ef41f8b7cb9c09d5195da6e6d398020fae'
raw_zip = (HERE / 'artifact.zip').read_bytes()
meta = read_json('artifact-metadata.json')
check('original ZIP and GitHub artifact metadata',
      len(raw_zip) == meta['size_in_bytes'] == 152826 and sha(raw_zip) == zip_sha
      and meta['digest'] == 'sha256:' + zip_sha and meta['id'] == 16595169897
      and meta['workflow_run']['id'] == 48924923529
      and meta['workflow_run']['head_sha'] == worker)
with zipfile.ZipFile(HERE / 'artifact.zip') as z:
    names = z.namelist()
    check('25 distinct safe regular members', len(names) == len(set(names)) == 25
          and all(not n.endswith('/') and not PurePosixPath(n).is_absolute()
                  and '..' not in PurePosixPath(n).parts for n in names))
    for n in names:
        check('ZIP byte equality: ' + n, z.read(n) == (ARCHIVE / n).read_bytes())
index = read_json('archive/SHA256SUMS.json')
check('complete 24-entry artifact index', len(index) == 24
      and {x['path'] for x in index} == set(names) - {'SHA256SUMS.json'})
for x in index:
    raw = (ARCHIVE / x['path']).read_bytes()
    check('indexed bytes/hash: ' + x['path'], len(raw) == x['bytes'] and sha(raw) == x['sha256'])
source = (ARCHIVE / 'submission.lean').read_bytes()
check('exact proof source identity', len(source) == 457496 and sha(source) == source_sha
      and blob(source) == '89999144a3303ebbb0bb440a00663fa657407a03')
check('same source as initial accepted run', source ==
      (ROOT / 'stock-run-48920464075/archive/submission.lean').read_bytes())
original = (ROOT / 'original-source.lean').read_bytes()
check('only two-space lexical repair', source.count(b'j < i \xe2\x88\xa7 level j+1=level i') == 1
      and source.replace(b'j < i \xe2\x88\xa7 level j+1=level i', b'j<i \xe2\x88\xa7 level j+1=level i', 1) == original
      and sha(original) == '2b09476db38312d3d2919c0f444b5205c4c10165fa9211e4e1a46447f8440d52')
check('no textual proof escape tokens', not re.search(rb'\b(sorry|admit|axiom|unsafe|native_decide)\b', source))
receipt = read_json('archive/receipt.json')
verdict = read_json('archive/verdict.json')
commands = read_json('archive/commands.json')
check('official stock acceptance', receipt['exit_code'] == 0 and receipt['verdict'] == verdict
      and verdict['ok'] is True and verdict['verdict'] == 'accepted' and verdict['errors'] == []
      and verdict['theorem'] == 'OMA.solution')
check('actual fork verification mode and exact commit/tree/base',
      receipt['verification_mode'] == 'submission_replay'
      and receipt['submission_repository'] == 'tharunekam/open-math-agents'
      and receipt['submission_commit'] == receipt['tested_commit'] == fork
      and receipt['expected_clean_tree'] == receipt['tested_tree'] == tree
      and receipt['base_commit'] == base and receipt['worker_head'] == worker)
binding = read_json('archive/before-submission-binding.json')
check('before/after immutable actual fork binding', binding ==
      read_json('archive/after-submission-binding.json') == receipt['submission_binding']
      and binding['parents'] == [base] and binding['tested_commit'] == fork
      and binding['tested_tree'] == tree
      and binding['diff'] == 'A\t' + verdict['file']
      and binding['proof_sha256'] == source_sha
      and binding['canonical_objects']['tools'] == '83f9c965455be41ed173b8ee5ab2ce9eae341a31')
check('exact command records without retry', receipt['commands'] == commands
      and [x['name'] for x in commands] == ['lean-version', 'formal-pin', 'lint', 'stock-check']
      and all(x['exit_code'] == 0 for x in commands))
for command in commands:
    for stream in ('stdout', 'stderr'):
        check('raw command stream: ' + command['name'] + '.' + stream,
              sha((ARCHIVE / (command['name'] + '.' + stream)).read_bytes()) == command[stream + '_sha256'])
stock = commands[-1]
check('unchanged stock checker command and cwd', stock['command'] ==
      ['bash','-x','tools/check.sh',verdict['file'],'/home/runner/work/math-work/math-work/results/verdict.json']
      and stock['cwd'] == '/home/runner/work/math-work/math-work/checker'
      and stock['seconds'] == 1256.694420818)
check('canonical tool identity unchanged across run',
      read_json('archive/before-trusted-inputs.json') == read_json('archive/after-trusted-inputs.json')
      == receipt['trusted_inputs'])
check('pinned toolchain', receipt['formal_commit'] == '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
      and receipt['mathlib_commit'] == '0df444a360eaa60ab8c11dca51a86af692955474'
      and receipt['lean_version'] == 'Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)\n')
parser_path = HERE / 'audit/parse_stock_diagnostics.py'
check('reviewed read-only parser identity', sha(parser_path.read_bytes()) ==
      'c401f36665d36ec4d230b0b3db4f9bb42f12e884483df4711c561afa49776ddb')
spec = importlib.util.spec_from_file_location('outer61_root_parser', parser_path)
parser = importlib.util.module_from_spec(spec)
spec.loader.exec_module(parser)
parsed = parser.parse_artifact(ARCHIVE, source_sha)
check('complete unambiguous diagnostics', parsed['summary']['severity_counts'] == {'warning':7,'information':3}
      and parsed['summary']['unparsed_record_count'] == 0 and parsed['summary']['capture_count'] == 1)
audit = parsed['audit_observations']
check('position-bound guard nonce and allowed axiom audit',
      audit['expected_generated_lines'] == {'guard':4629,'nonce':4630,'axioms':4631}
      and audit['position_bound_guard_indices'] == [7] and audit['position_bound_nonce_indices'] == [8]
      and audit['position_bound_axiom_report_index'] == 9
      and audit['reported_axioms'] == ['Classical.choice','Quot.sound','propext']
      and audit['reported_axioms_outside_stock_allowlist'] == []
      and parsed['trace_metadata']['nonce'] == 'OMA_AUDIT_e24a8ebd46d763c5dea722cec401ed3e')
run = read_json('run-metadata.json')
check('terminal original run metadata', run['id'] == 48924923529 and run['head_sha'] == worker
      and run['status'] == 'completed' and run['conclusion'] == 'success' and run['run_attempt'] == 1)
check('complete saved raw job log identity', sha((HERE / 'job.log').read_bytes()) ==
      '0f78eeecb4be686b5a22621e98f83004b38fb4b0cfa4f9b974f897071892e222')
independent_raw = (HERE / 'terminal-independent-review/independent-review.json').read_bytes()
independent = json.loads(independent_raw)
check('separate reviewer actual-fork acceptance', sha(independent_raw) ==
      '3c18f0e4ffef92ab2615b70d25e3ca6da8661d2a512646dae9cb628e3e4ebc89'
      and independent['review_status'] == 'PASS_AUTHENTICATED_ACTUAL_FORK_STOCK_ACCEPTANCE'
      and independent['official_verdict'] == verdict and independent['raw_job_log_receipt_equal'] is True)
report = {
    'session_id':'sess-20261211-2304-n2xr', 'reviewer':'root',
    'reviewed_utc':datetime.now(timezone.utc).isoformat(), 'status':'PASS',
    'checks': checks, 'check_count':len(checks), 'run_id':48924923529,
    'job_id':150472963785, 'artifact_id':16595169897,
    'artifact_sha256':zip_sha, 'source_sha256':source_sha,
    'actual_fork_commit':fork, 'actual_fork_tree':tree, 'canonical_base':base,
    'official_verdict':verdict['verdict'], 'official_exit_code':receipt['exit_code'],
    'command':stock, 'diagnostics':parsed['summary'], 'axiom_audit':audit,
    'scope':'Registered finite prime-61 witness (45,61,2,33554432,{13,19,43,61}).',
    'full_erdos1052_proved':False, 'upstream_merged':False,
    'limitations':'Existing seven nonfatal warnings retained. This archive review is not a new Lean run. Fresh publication priority is a separate check.'
}
out = HERE / 'root-archive-review.json'
out.write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps({'status':'PASS','checks':len(checks),'report':str(out),'sha256':sha(out.read_bytes()),'git_blob':blob(out.read_bytes())}))
