"""Read-only authentication of selected completed workers from exact repair3 run49256521557."""
import argparse, hashlib, io, json, re, sys, tarfile, tempfile, urllib.request, zipfile
from pathlib import Path
sys.dont_write_bytecode = True
ROOT = Path('/workspace/scratch/40f6322d81f9')
BASE = ROOT / 'fin10-receipts/49256521557'
REPO = BASE / 'reader-pins/repository'
HARNESS = REPO / 'verification/erdos128/session-3kmy/full-harness'
def require(ok, message):
    if not ok: raise ValueError(message)
def bind(data):
    return {'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest(),
            'git_blob': hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()}
def check(data, expected):
    actual = bind(data)
    require(all(actual[k] == expected[k] for k in actual), 'Byte binding mismatch')
    return actual
def js(path): return json.loads(path.read_bytes())
parser = argparse.ArgumentParser()
parser.add_argument('--transports', required=True)
parser.add_argument('--output', required=True)
args = parser.parse_args()
transports = js(Path(args.transports))
# Earlier receipts supply only the unchanged immutable basis, never current worker acceptance.
baseline_dir = BASE / 'reader-pins/historical-basis'
historical_baseline = js(baseline_dir / 'verdict.json')
request_bytes = (HARNESS / 'requests/full-repair3-local.json').read_bytes()
require(hashlib.sha256(request_bytes).hexdigest() == '5b06d30a759ad385e124a3e10d6ab1160bf28b54c779c97b116c8ad9e70c584a', 'Wrong immutable repair3 request')
request = json.loads(request_bytes)
require(request['source_commit'] == 'a566d2f8ce0a2c83cfb3bdc16dc7d767861f9971'
        and request['source_tree'] == '152d47f6394e2304697e8acb77f9ac50963857bf', 'Wrong repair3 source/tree')
baseline = {
    'identity': {'repository':'tharunekam/math-work','run_id':'49256521557','run_attempt':'1',
                 'control_commit':'86bbe49ff89e03b4fc5b1e6bc17a63fe640b3936',
                 'workflow_ref':'tharunekam/math-work/.github/workflows/erdos128-fin10-full-session-3kmy.yml@refs/heads/swarm/problem-Erdos128.erdos_128'},
    'request':bind(request_bytes),'source_commit':request['source_commit'],'source_tree':request['source_tree'],
    'runtime_fingerprint':historical_baseline['runtime_fingerprint'],
    'runtime_fingerprint_sha256':'e20341dcfe82c9ec43ce66603ee0e5743ba3124d9451b6ffd3c560b6049499c9',
    'legacy_basis_sha256':'bbf231bb0ce78d02072e949da688c15d93a3698911adf67c4a74f8937d2785d4',
}
require(historical_baseline['runtime_fingerprint_sha256'] == baseline['runtime_fingerprint_sha256']
        and historical_baseline['legacy_basis_sha256'] == baseline['legacy_basis_sha256'], 'Historical immutable basis pin changed')
for name, item in request['harness_files'].items(): check((HARNESS / name).read_bytes(), item)
index_path = REPO / 'verification/erdos128/session-3kmy/history/source-index.json'
index_binding = next(x for x in request['data'] if x['path'].endswith('/source-index.json'))
check(index_path.read_bytes(), index_binding)
source_index = js(index_path)
require(len(request['overrides']) == 1 and request['overrides'][0]['module'] == 'Root552'
        and request['overrides'][0]['git_blob'] == '157a44660857db9f2b71bed1f2ec5929fc7c5752', 'Exact Root552 override required')
fresh_source_index = dict(source_index)
for entry in request['overrides']:
    fresh_source_index[entry['module']] = {k:entry[k] for k in ('bytes','sha256','git_blob')}
basis = js(baseline_dir / 'legacy-basis.json')
sys.path.insert(0, str(HARNESS))
from join import validate_commands
from bundle import context
from run import runtime_fingerprint
from validate import COMMON, canonical_digest, safe_path, validate_request, validate_partitions
require(canonical_digest(basis) == baseline['legacy_basis_sha256'], 'Baseline basis mismatch')
require(canonical_digest(baseline['runtime_fingerprint']) == baseline['runtime_fingerprint_sha256'], 'Pinned runtime mismatch')
validate_request(request)
plan = js(REPO / 'verification/erdos128/session-3kmy/history/source-plan.json')
imports = js(REPO / 'verification/erdos128/session-3kmy/history/source-imports.json')
partitions = validate_partitions(request, plan, imports)
require(set(basis) == set(list(COMMON)+partitions['numerical']), 'Exact original reused basis coverage')
artifact_reports = []
def bundle(row, part, role):
    artifact = row['artifact']
    require(artifact['name'] == f'e1283kmy-full-{part}-{role}-49256521557-1', 'Unexpected artifact name')
    require(not artifact['expired'], 'Expired artifact')
    require(artifact['workflow_run']['id'] == 49256521557
            and artifact['workflow_run']['head_sha'] == '86bbe49ff89e03b4fc5b1e6bc17a63fe640b3936'
            and artifact['workflow_run']['head_branch'] == 'swarm/problem-Erdos128.erdos_128', 'Wrong current run/event artifact')
    require(0 < artifact['size_in_bytes'] <= 50*1024*1024, 'Artifact exceeds bounded local download budget; inspect size before proceeding')
    require(bool(re.fullmatch(r'sha256:[a-f0-9]{64}',artifact['digest'])), 'Missing original artifact digest')
    folder = BASE / 'success-bundles' / f'{part}-{role}'
    folder.mkdir(parents=True, exist_ok=True)
    zip_path = folder / f"{artifact['id']}.zip"
    if zip_path.exists():
        raw_zip = zip_path.read_bytes()
    else:
        try:
            require(row['download']['file_uri']['download_url'].startswith('https://'), 'Non-HTTPS artifact transport')
            with urllib.request.urlopen(row['download']['file_uri']['download_url'], timeout=50) as response:
                raw_zip = response.read(artifact['size_in_bytes'] + 1)
        except Exception as error:
            raise RuntimeError('Artifact download failed: ' + type(error).__name__) from None
        require(len(raw_zip) == artifact['size_in_bytes'], 'Wrong ZIP length')
        require('sha256:' + hashlib.sha256(raw_zip).hexdigest() == artifact['digest'], 'Wrong original ZIP digest')
        zip_path.write_bytes(raw_zip)
    require(len(raw_zip) == artifact['size_in_bytes'] and 'sha256:' + hashlib.sha256(raw_zip).hexdigest() == artifact['digest'], 'Cached ZIP mismatch')
    archive_name = 'evidence.tar.gz' if part == 'receipt' else 'objects.tar.gz'
    with zipfile.ZipFile(io.BytesIO(raw_zip)) as archive:
        infos = archive.infolist()
        require(len(infos) == 2 and {i.filename for i in infos} == {'manifest.json', archive_name}, 'Unexpected ZIP members')
        require(all(not i.is_dir() and i.file_size <= 200_000_000 for i in infos), 'Invalid ZIP member')
        manifest_raw = archive.read('manifest.json')
        manifest = json.loads(manifest_raw)
        tar_bytes = archive.read(archive_name)
    require(manifest['schema_version'] == 1 and manifest['kind'] == 'E128_FIN10_FULL_BUNDLE' and manifest['part'] == part, 'Wrong bundle schema')
    require(manifest['archive']['path'] == archive_name, 'Wrong tar name')
    check(tar_bytes, manifest['archive'])
    expected = manifest['files']
    require(len(expected) < 30000 and sum(item['bytes'] for item in expected.values()) <= 2_000_000_000, 'Bundle too large')
    members = {}
    with tarfile.open(fileobj=io.BytesIO(tar_bytes), mode='r:gz') as archive:
        for member in archive:
            safe_path(member.name)
            require(member.isfile() and member.name in expected and member.name not in members, 'Unexpected tar member')
            require(member.size == expected[member.name]['bytes'] and 0 <= member.size <= 512_000_000, 'Wrong tar member size')
            data = archive.extractfile(member).read()
            check(data, expected[member.name])
            members[member.name] = data
    require(set(members) == set(expected), 'Missing tar members')
    (folder / 'manifest.json').write_bytes(manifest_raw)
    artifact_reports.append({'role':role,'part':part,'artifact_id':artifact['id'],
       'zip_bytes':len(raw_zip),'zip_sha256':hashlib.sha256(raw_zip).hexdigest(),
       'zip_git_blob':bind(raw_zip)['git_blob'],'manifest':bind(manifest_raw),
       'actual_tar_members_verified':len(members)})
    return manifest, members
roles = sorted({re.fullmatch(r'e1283kmy-full-(receipt|objects)-(s\d\d)-49256521557-1',r['artifact']['name']).group(2) for r in transports})
require(bool(roles), 'No current artifact pairs provided')
require(len(transports) == 2*len(roles)
        and len({r['artifact']['id'] for r in transports}) == len(transports)
        and len({r['artifact']['name'] for r in transports}) == len(transports),
        'Exactly one current receipt/object artifact pair per selected role is required')
seen_numerical, seen_deferred, workers = set(), set(), []
for role in roles:
    rows = {re.fullmatch(r'e1283kmy-full-(receipt|objects)-(s\d\d)-49256521557-1',r['artifact']['name']).group(1):r for r in transports if f'-{role}-' in r['artifact']['name']}
    require(set(rows) == {'receipt','objects'}, 'Missing receipt/object pair')
    receipt, rmembers = bundle(rows['receipt'], 'receipt', role)
    objects, omembers = bundle(rows['objects'], 'objects', role)
    verdict = json.loads(rmembers['proof/verdict.json'])
    runtime = json.loads(rmembers['proof/runtime.json'])
    require(verdict['kind'] == 'E128_FIN10_FULL_RECEIPT' and verdict['schema_version'] == 1 and verdict['role'] == role and verdict['status'] == 'passed', 'Worker did not pass')
    require(receipt['context'] == objects['context'] == context(verdict), 'Bundle/verdict context mismatch')
    for key in ('identity','request','source_commit','source_tree','runtime_fingerprint_sha256','legacy_basis_sha256'):
        require(verdict[key] == baseline[key], 'Cross-run/source/request/runtime/basis: ' + key)
    check(rmembers['proof/runtime.json'], verdict['runtime'])
    check(rmembers['proof/request.json'], verdict['request'])
    require(rmembers['proof/request.json'] == request_bytes, 'Request bytes differ')
    # The unchanged bundler excludes objects/, including Lean sources. Authenticate
    # each explicit repair through its retained git-show byte stream and old backup.
    current_commands = json.loads(rmembers['proof/commands.json'])
    for i, entry in enumerate(request['overrides']):
        matching = [c for c in current_commands if c['label'] == f'override-{i:03d}']
        require(len(matching) == 1, 'Missing or duplicate current source override command')
        row = matching[0]
        require(row['command'] == ['git','show',request['source_commit']+':'+entry['path']]
                and row['exit_code'] == 0 and not row.get('timed_out') and not row.get('launch_error'),
                'Wrong current source override command')
        check(rmembers['proof/'+row['stdout']['path']], entry)
        check(rmembers['proof/original-overridden/'+entry['module']+'.lean'], source_index[entry['module']])
    require(verdict['runtime_fingerprint'] == runtime_fingerprint(runtime) == baseline['runtime_fingerprint'] and canonical_digest(verdict['runtime_fingerprint']) == verdict['runtime_fingerprint_sha256'], 'Runtime fingerprint mismatch')
    require(json.loads(rmembers['proof/legacy-basis.json']) == basis and verdict['legacy_basis_unchanged_at_completion'] is True, 'Legacy basis mismatch')
    require(verdict['historical_boundaries'] == request['historical_boundaries'] and verdict['ordinary_reuse']['historical_old_raw_compile_log_boundary'] is False, 'Missing historical boundary')
    worker = next(x for x in request['workers'] if x['id'] == role)
    require([x['module'] for x in verdict['checked_common']] == list(COMMON), 'Common coverage mismatch')
    require([x['module'] for x in verdict['checked_numerical']] == worker['numerical'], 'Numerical coverage mismatch')
    require([x['module'] for x in verdict['compiled']] == worker['deferred'], 'Deferred coverage mismatch')
    require(verdict['current_kernel_checks'] == 8+len(worker['numerical'])+len(worker['deferred']) and verdict['strict_compile_count'] == len(worker['deferred']), 'Counter mismatch')
    with tempfile.TemporaryDirectory(prefix='validate-worker-', dir=BASE) as temp:
        proof = Path(temp)
        for name, data in rmembers.items():
            if name.startswith('proof/') and '/' not in name[len('proof/'):]:
                (proof / name[len('proof/'):]).write_bytes(data)
        validate_commands(proof, verdict, runtime)
    for checked in verdict['checked_common']+verdict['checked_numerical']:
        require({k:checked[k] for k in ('module','source','files')} == basis[checked['module']], 'Checked different reused source/objects')
    expected_files = {}
    for checked in verdict['compiled']:
        module = checked['module']
        require(checked['source'] == fresh_source_index[module] and module not in seen_deferred, 'Wrong or duplicate exact repair3 fresh source')
        require(module+'.olean' in checked['files'], 'Missing primary object')
        for name, binding in checked['files'].items():
            require(name in {module+s for s in ('.olean','.olean.private','.olean.server','.ir')} and name not in expected_files, 'Wrong or duplicate object name')
            check(omembers[name], binding)
            expected_files[name] = binding
        seen_deferred.add(module)
    require(objects['object_modules'] == verdict['compiled'] and objects['files'] == expected_files and set(omembers) == set(expected_files), 'Exact object coverage mismatch')
    require(seen_numerical.isdisjoint(worker['numerical']), 'Duplicate numerical assignment')
    seen_numerical.update(worker['numerical'])
    selected = BASE / 'verified-success-receipts' / role / 'proof'
    selected.mkdir(parents=True, exist_ok=True)
    for name in ('verdict.json','commands.json','runtime.json','request.json'):
        (selected / name).write_bytes(rmembers['proof/'+name])
    record = {'role':role,'status':'passed','current_common_kernels':8,
      'current_disjoint_numerical_kernels':len(worker['numerical']),
      'strict_fresh_compiles_and_kernels':len(worker['deferred']),
      'fresh_modules':worker['deferred'],'exact_object_files':expected_files,
      'raw_verdict':bind(rmembers['proof/verdict.json']),
      'raw_commands':bind(rmembers['proof/commands.json'])}
    workers.append(record)
    print(json.dumps({k:record[k] for k in ('role','status','current_disjoint_numerical_kernels','strict_fresh_compiles_and_kernels','fresh_modules')}), flush=True)
report = {'schema_version':1,'status':'SELECTED_SUCCESSFUL_WORKER_RECEIPT_OBJECT_PAIRS_AUTHENTICATED',
  'run_id':49256521557,'identity':baseline['identity'],'source_commit':baseline['source_commit'],
  'request_sha256':baseline['request']['sha256'],'runtime_fingerprint_sha256':baseline['runtime_fingerprint_sha256'],
  'legacy_basis_sha256':baseline['legacy_basis_sha256'],
  'unique_numerical_kernel_checks':len(seen_numerical),'unique_fresh_compiles_and_kernels':len(seen_deferred),
  'same_run_join_complete':False,'registered_stock_verdict':None,
  'limitation':'Only listed completed workers of49256521557/attempt1/sourcea566 were authenticated. The final full-donor join remains a separate gate. Earlier-run acceptance is not imported; only the immutable unchanged historical object/runtime basis is referenced. Older951 historical compile logs remain unauthenticated. These receipts cannot satisfy another source/run/attempt.',
  'original_first_wave_acceptance_reused':False,
  'Root552_override':request['overrides'][0],
  'artifacts':artifact_reports,'workers':workers}
Path(args.output).write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
print(json.dumps({'report':args.output,**bind(Path(args.output).read_bytes())}))
