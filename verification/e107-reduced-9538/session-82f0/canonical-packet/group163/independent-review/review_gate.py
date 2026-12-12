"""Independent bounded Group163 gate review; sess-20261211-2255-82f0.

No Lean or driver main execution. Only reviewed pure dependency logic is run.
"""
from pathlib import Path
from datetime import datetime, timezone
import ast
import copy
import difflib
import hashlib
import json
import os
import re
import subprocess

ROOT = Path('/workspace/scratch/91ecf0fdc17d')
REPO = ROOT / 'proofscope-e107-82f0'
HERE = Path(__file__).resolve().parent
GATE = HERE.parent / 'gate'
SESSION = 'sess-20261211-2255-82f0'
SOURCE_COMMIT = '212fd980a315c002ce69ff68e41ce13b5e395b74'
BASE_COMMIT = '3da5bdb2c33a4f55d8900728f133852e67f97c64'
assertions = 0

def need(condition, message):
    global assertions
    assertions += 1
    if not condition:
        raise AssertionError(message)

def fp(data):
    return {'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()}

def pin(row):
    return {key: row[key] for key in ('bytes', 'sha256', 'git_blob')}

def native(commit, path):
    return subprocess.run(['git', 'show', commit + ':' + path], cwd=REPO,
                          env={**os.environ, 'GIT_NO_LAZY_FETCH': '1'}, capture_output=True, check=True).stdout

def save(path, value):
    path.write_bytes((json.dumps(value, indent=2, sort_keys=True) + '\n').encode())

manifest_bytes = (GATE / 'staging-manifest.json').read_bytes()
need(fp(manifest_bytes)['sha256'] == 'e33c0d828eb0be5caea9d8af3d014df8fb4792006300a8e592615eeeb50937c5', 'Gate snapshot changed')
manifest = json.loads(manifest_bytes)
for row in manifest['files']:
    need(fp((REPO / row['path']).read_bytes()) == pin(row), 'Staged file changed: ' + row['path'])
need(len(manifest['files']) == 16, 'Unexpected gate file inventory')
review = json.loads((GATE / 'adaptation-review.json').read_bytes())
old_driver = (GATE / 'baseline/check.py').read_bytes()
driver = (GATE / 'check.py').read_bytes()
old_workflow = (GATE / 'baseline/e107-packet-group366-82f0.yml').read_bytes()
workflow = (GATE / 'e107-packet-group163-82f0.yml').read_bytes()
old_request_bytes = (GATE / 'baseline/request.json').read_bytes()
request_bytes = (GATE / 'request.json').read_bytes()
old_request, request = json.loads(old_request_bytes), json.loads(request_bytes)
case255_bytes = (GATE / 'baseline/case255.request.json').read_bytes()
need(fp(case255_bytes)['sha256'] == 'ab75bda134a7c84eadb2f94734573efd190ff629e23cea8e2875e14f83810316', 'Accepted Case255 reference changed')
need(native(SOURCE_COMMIT, 'verification/e107-reduced-9538/session-82f0/canonical-packet/case255/gate/request.json') == case255_bytes, 'Case255 reference is not native bytes')
case255 = json.loads(case255_bytes)
for name, blob in [('check.py', old_driver), ('request.json', old_request_bytes), ('e107-packet-group366-82f0.yml', old_workflow)]:
    path = 'verification/e107-reduced-9538/session-82f0/canonical-packet/group366/gate/' + name
    need(native(BASE_COMMIT, path) == blob, 'Baseline is not immutable Group366 bytes: ' + name)
for key in ('enabled', 'session', 'upstream', 'runtime', 'canonical', 'execution'):
    need(request[key] == old_request[key], 'Changed trusted block: ' + key)
need(len(request['canonical']) == 6 and len(request['upstream']['trusted_files']) == 98, 'Trusted input cardinality differs')
need(request['claim_commit'] == '5fb47eb2eca1a9b7b8233eb8102524291afe6e02', 'Wrong group claim')
need(request['provenance']['group163']['reviewed_source_checkpoint'] == SOURCE_COMMIT, 'Wrong source checkpoint')
need(request['proof_source_cap_bytes'] == 524288 and request['native_seed_stock_stage'] == 'leaf05', 'Wrong cap or seed')
prior = ROOT / 'e107-case255-auth-82f0/run-48941261611/independent-audit.json'
prior_bytes = prior.read_bytes()
prior_audit = json.loads(prior_bytes)
need(fp(prior_bytes)['sha256'] == 'd4fdb6669f15469693d07bec5094b5a2a02019ab4151c25926dd55a9637a0f0a', 'Changed prerequisite receipt')
need(prior_audit['complete'] and prior_audit['failure'] is None and prior_audit['run_id'] == 48941261611,
     'Case255 prerequisite not authenticated')

for field, actual, baseline in [('driver', driver, old_driver), ('workflow', workflow, old_workflow)]:
    rebuilt = baseline
    changes = review[field]['exact_changes']
    for row in changes:
        old, new = row['old'].encode(), row['new'].encode()
        need(rebuilt.count(old) == row['occurrences'], field + ' forward substitution count')
        rebuilt = rebuilt.replace(old, new)
    need(rebuilt == actual, field + ' contains an unrecorded change')
    inverse = actual
    for row in reversed(changes):
        old, new = row['old'].encode(), row['new'].encode()
        need(inverse.count(new) == row['occurrences'], field + ' inverse substitution count')
        inverse = inverse.replace(new, old)
    need(inverse == baseline, field + ' inverse does not restore accepted baseline')

inverse_request = copy.deepcopy(request)
for row in reversed(review['request']['json_diff']):
    keys = row['path'].strip('/').split('/')
    parent = inverse_request
    for key in keys[:-1]:
        parent = parent[int(key)] if isinstance(parent, list) else parent[key]
    key = int(keys[-1]) if isinstance(parent, list) else keys[-1]
    if 'added' in row:
        need(parent[key] == row['added'], 'Incorrect recorded JSON addition')
        del parent[key]
    elif 'removed' in row:
        need(key not in parent, 'Removed JSON key still present')
        parent[key] = row['removed']
    else:
        need(parent[key] == row['new'], 'Incorrect recorded JSON replacement')
        parent[key] = row['old']
need(inverse_request == old_request, 'Request has an unrecorded change')

patch = []
for old_name, new_name, before, after in [('check.py', 'check.py', old_driver, driver), ('request.json', 'request.json', old_request_bytes, request_bytes), ('e107-packet-group366-82f0.yml', 'e107-packet-group163-82f0.yml', old_workflow, workflow)]:
    patch.extend(difflib.unified_diff(before.decode().splitlines(True), after.decode().splitlines(True), fromfile='baseline/' + old_name, tofile=new_name))
need(''.join(patch).encode() == (GATE / 'adaptation.patch').read_bytes(), 'Published full patch is not the exact actual diff')
need(request['provenance']['group366'] == old_request['provenance']['group366'], 'Historical provenance rewritten')
need(request['provenance']['group163']['group366_gates_must_be_authenticated_before_activation'] is True and request['provenance']['group163']['group366_acceptance_claimed_by_this_request'] is False, 'Pending current run was misrepresented as acceptance')


def functions(data):
    text = data.decode()
    nodes = {node.name: node for node in ast.walk(ast.parse(text)) if isinstance(node, ast.FunctionDef)}
    return nodes, {name: ast.get_source_segment(text, node) for name, node in nodes.items()}

old_nodes, old_functions = functions(old_driver)
new_nodes, new_functions = functions(driver)
unchanged = []
for name, body in old_functions.items():
    if name == 'main':
        continue
    need(new_functions[name] == body, 'Changed original helper body: ' + name)
    unchanged.append({'name': name, 'sha256': hashlib.sha256(body.encode()).hexdigest()})
need(len(unchanged) == 17 and set(new_functions) == set(old_functions), 'Unexpected inherited helper inventory')
need(new_functions['candidate_ancestors'] == old_functions['candidate_ancestors'], 'Inherited dependency helper changed')

stages, validation, audits = request['stages'], request['validation_sources'], request['audits']
need([row['id'] for row in stages] == ['root', 'quadrant', 'intermediate', 'leaf03', 'leaf04', 'leaf05'], 'Stock stage order')
need([row['hypothesis_count'] for row in stages] == [4, 2, 3, 0, 0, 0], 'Original premise counts')
need([row['expected']['type'] for row in stages] == ['reduction'] * 3 + ['step'] * 3, 'Stock kinds')
need([row['id'] for row in validation] == ['wrapper03', 'wrapper04', 'wrapper05', 'close_group'], 'Validation order')
need([row['id'] for row in audits] == ['leaf03', 'leaf04', 'leaf05', 'combined'], 'Audit order')
need(stages[:3] == case255['stages'][:3], 'Changed common source or theorem bindings')
old_leaf = copy.deepcopy(case255['stages'][3]); old_leaf['id'] = 'leaf05'
need(stages[5] == old_leaf, 'Changed readonly Case255 leaf binding')
sources = stages + validation
bound_sources = []
for row in sources:
    blob = (REPO / row['source_path']).read_bytes()
    need(fp(blob) == pin(row), 'Source pin mismatch: ' + row['id'])
    need(native(SOURCE_COMMIT, row['source_path']) == blob, 'Source not in immutable checkpoint: ' + row['id'])
    need(re.findall(r'^import ([A-Za-z0-9_.]+)\s*$', blob.decode(), re.M) == row['imports'], 'Actual import list changed')
    need(row['bytes'] <= 524288, 'Per-file source cap exceeded')
    bound_sources.append({'id': row['id'], 'source_path': row['source_path'], 'module': row['module'], **fp(blob), 'imports': row['imports']})
for row in stages:
    source_text = (REPO / row['source_path']).read_bytes().decode()
    target = row['expected']['target']
    if row['expected']['type'] == 'reduction':
        local_type = ' → '.join(['H' + str(i) for i in range(1, row['hypothesis_count'] + 1)] + [target])
        actual = re.search(r'theorem main\s*:\s*(.*?)\s*:=', source_text, re.S)
        need(actual is not None and ' '.join(actual.group(1).split()) == local_type, 'Actual reducer statement differs: ' + row['id'])
    else:
        actual = re.search(r'theorem OMA\.solution\s*:\s*(.*?)\s*:=', source_text, re.S)
        need(actual is not None and actual.group(1).strip() == target, 'Actual leaf type differs: ' + row['id'])

modules = [row['module'] for row in sources] + [row['module'] for row in audits]
need(len(modules) == len(set(modules)) == 14, 'Native module collision')
need(set(modules).isdisjoint(row['module'] for row in request['canonical']), 'Canonical module collision')

# Reconstruct the public type and name inventory from the accepted genuine
# Case255 source contract and the independently reviewed exact wrapper source.
for index, audit in enumerate(audits[:3]):
    examples = copy.deepcopy(case255['audit']['examples'])
    examples[3] = {'type': stages[index + 3]['expected']['target'], 'term': 'OMA.solution'}
    need(audit['examples'] == examples, 'Original leaf type examples weakened')
    need(audit['axiom_names'] == case255['audit']['axiom_names'], 'Original ordered axiom names changed')
    need(audit['imports'] == [stages[index + 3]['module']], 'Original audit imports multiple leaves')
combined_examples = [{'type': row['target'], 'term': row['theorem']} for row in validation]
need(audits[3]['examples'] == combined_examples, 'Combined exact types differ')
need(audits[3]['axiom_names'] == [row['theorem'] for row in validation], 'Combined ordered axiom names differ')
need(audits[3]['imports'] == [validation[3]['module']], 'Combined audit bypasses closure module')
need([row['target'] for row in validation[:3]] == [row['expected']['target'] for row in stages[3:]], 'Wrapper target differs')
need(validation[3]['target'] == stages[2]['expected']['target'] and validation[3]['hypothesis_count'] == 0, 'Group conclusion or added premise differs')
need(all(row['imports'] == [stages[2]['module']] for row in validation[:3]), 'Wrapper imports an original leaf')
need(validation[3]['imports'] == [row['module'] for row in validation[:3]], 'Closure sibling graph differs')
need(sum(len(row['examples']) for row in audits) == 16 and sum(len(row['axiom_names']) for row in audits) == 28, 'Audit count differs')

# Run only the new pure helper (with the unchanged need helper). Do not import
# or execute the driver main, any filesystem helper, Lean, or stock checker.
environment = {}
pure_tree = ast.Module(body=[new_nodes['need'], new_nodes['candidate_ancestors']], type_ignores=[])
exec(compile(pure_tree, '<independent-pure-import-closure-review>', 'exec'), environment)
ancestor_fn = environment['candidate_ancestors']
canonical = {row['module'] for row in request['canonical']}
tests = []
for index, stage in enumerate(stages):
    result = ancestor_fn(stage, stages[:index + 1], canonical)
    expected = stages[:min(index, 3)]
    need(result == expected, 'Actual stock ancestor set differs: ' + stage['id'])
    tests.append({'case': 'actual-' + stage['id'], 'pass': True, 'ancestor_modules': [row['module'] for row in result]})

need(len(tests) == 6, 'Actual dependency graph count differs')
# Identical inherited helper retains the already-reviewed six negative/dedup cases.
prior_gate_review = (HERE.parent.parent / 'group366/independent-review/gate-review.json').read_bytes()
need(fp(prior_gate_review)['sha256'] == '60d304be045e5133685ceda5a781bc5c3199b2c52a8f9ff713b57addf9dc9a01', 'Previous helper safety review changed')

generated = []
for audit in audits:
    lines = ['import ' + name for name in audit['imports']]
    lines += ['', '/-! Exact Group163 ' + audit['id'] + ' public type and axiom contracts. -/', '']
    lines += ['example : ' + row['type'] + ' := ' + row['term'] for row in audit['examples']]
    lines.append('')
    for name in audit['axiom_names']:
        lines += ['#check ' + name, '#print axioms ' + name]
    raw = ('\n'.join(lines) + '\n').encode()
    generated.append({'id': audit['id'], 'module': audit['module'], 'imports': audit['imports'], **fp(raw),
                      'examples': len(audit['examples']), 'ordered_axiom_names': audit['axiom_names']})
need(len(stages) + 2 * len(modules) == 34, 'Raw command count differs')
need(not (REPO / request['workflow_path']).exists(), 'Live group workflow already exists before approval')
for row in manifest['files']:
    need(fp((REPO / row['path']).read_bytes()) == pin(row), 'Gate changed during review')

report = {'schema': 'e107-group163-independent-gate-review-v1', 'session_id': SESSION,
          'observed_utc': datetime.now(timezone.utc).isoformat(), 'status': 'GATE_SOURCE_REVIEW_PASS_NO_GROUP_EXECUTION',
          'claim_commit': request['claim_commit'], 'source_checkpoint': SOURCE_COMMIT,
          'gate_manifest': fp(manifest_bytes), 'driver': fp(driver), 'request': fp(request_bytes), 'workflow_draft': fp(workflow),
          'exact_driver_and_workflow_inverse': True, 'complete_request_deep_inverse': True,
          'unchanged_original_helpers': unchanged, 'all_104_trusted_bindings_unchanged': True,
          'pure_actual_import_closure_tests': tests, 'unchanged_helper_safety_review': fp(prior_gate_review), 'full_actual_patch_verified': True, 'bound_sources': bound_sources, 'generated_audit_contracts': generated,
          'native_seed_anchor': 'leaf05', 'source_cap_bytes': 524288,
          'strict_flags_and_runtime_unchanged': True, 'fresh_kernel_and_sidecar_resolution_helpers_unchanged': True,
          'isolated_original_audits_only_one_original_leaf_each': True,
          'combined_audit_imports_only_closure_and_namespace_wrappers': True,
          'expected_inventory': {'stock_stages': 6, 'native_sources': 10, 'generated_audits': 4,
                                 'strict_compiler_kernel_pairs': 14, 'exact_type_examples': 16,
                                 'ordered_axiom_reports': 28, 'source_positioned_audit_messages': 56, 'raw_commands': 34},
          'accepted_case255_prerequisite': {'run_id': 48941261611, **fp(prior_bytes)},
          'assertions_evaluated': assertions, 'driver_main_executed': False, 'new_lean_execution': False,
          'group163_proved': False, 'all_990_proved': False, 'publication_performed': False,
          'remaining_gate': 'Authenticated Group366 prerequisite PASS, immutable Group163 gate readback, one actual hosted run, and independent original-artifact authentication.'}
save(HERE / 'gate-review.json', report)
files = [HERE / 'review_gate.py', HERE / 'gate-review.json']
save(HERE / 'gate-review-staging.json', {'session_id': SESSION, 'status': report['status'],
     'files': [{'path': str(path.relative_to(REPO)), **fp(path.read_bytes())} for path in files]})
print(json.dumps({'review': fp((HERE / 'gate-review.json').read_bytes()),
                  'staging': fp((HERE / 'gate-review-staging.json').read_bytes()), 'assertions': assertions}))
