from pathlib import Path
import ast, copy, difflib, hashlib, json, subprocess

ROOT = Path('/workspace/scratch/40f6322d81f9')
BASE = ROOT / 'probe-finite-links-isolation8-controls'
OUT = Path(__file__).resolve().parent
REPO = ROOT / 'fin10-coordination'
SOURCE = '530855b421b0661541195e5502c9aa3a6dbae427'
TREE = 'abe8b5d2c788c4baea69597096a07fd43d00e968'

def binding(raw):
    return {'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()}

def git(*args):
    return subprocess.check_output(['git', *args], cwd=REPO)

def constants(raw):
    names = {'SOURCE_COMMIT', 'SOURCE_TREE', 'PROTOTYPE', 'ISOLATION_DERIVATIONS',
             'PROTOTYPE_SCOPE', 'AUDIT_THEOREMS', 'COMPILE_TARGETS'}
    return {n.targets[0].id: ast.literal_eval(n.value) for n in ast.parse(raw).body
            if isinstance(n, ast.Assign) and isinstance(n.targets[0], ast.Name)
            and n.targets[0].id in names}

oldraw = (BASE / 'probe_finite_links.py').read_bytes()
old = oldraw.decode()
c = constants(old)
assert binding(oldraw)['git_blob'] == 'b4ecdee29113a7d9e6abb978e8d364c24df5c6ac'
assert git('show', '-s', '--format=%T', SOURCE).decode().strip() == TREE
newproto = git('show', SOURCE + ':' + c['PROTOTYPE']['path'])
oldproto = git('show', c['SOURCE_COMMIT'] + ':' + c['PROTOTYPE']['path'])
pbind = binding(newproto)
assert pbind == {'bytes': 10382,
    'sha256': 'c24180ad1b873ace33a04b9fd34dbe9b59537a906bcd273388e475e191faacdd',
    'git_blob': 'e66c768eeac7ee1b20f38cd36caf847456d0516d'}
manifest_path = 'verification/erdos128/session-3kmy/geometry/source-manifest.json'
manifest_raw = git('show', SOURCE + ':' + manifest_path)
assert manifest_raw == git('show', c['SOURCE_COMMIT'] + ':' + manifest_path)
manifest = json.loads(manifest_raw)
entries = manifest['modules'] + [manifest['contract']]
assert len(entries) == 58
for entry in entries:
    assert git('rev-parse', SOURCE + ':' + entry['path']).decode().strip() == entry['git_blob']
replacements = [(json.dumps(c['SOURCE_COMMIT']), json.dumps(SOURCE)),
                (json.dumps(c['SOURCE_TREE']), json.dumps(TREE))]
for key in ('bytes', 'sha256', 'git_blob'):
    replacements.append((json.dumps(c['PROTOTYPE'][key]), json.dumps(pbind[key])))
new_specs = copy.deepcopy(c['ISOLATION_DERIVATIONS'])
for i, spec in enumerate(new_specs):
    if i == 6:
        spec['end_marker_utf8'] = '  simp only [List.map_append, List.map_map, Function.comp_def]\n'
    marker = spec['start_marker_utf8'].encode()
    assert newproto.count(marker) == 1
    start = newproto.index(marker)
    endmark = spec['end_marker_utf8'].encode()
    end = newproto.index(endmark, start) + len(endmark)
    raw = newproto[:end] + spec['appended_utf8'].encode()
    spec.update({'slice_end': end, **binding(raw)})
    if i < 6:
        assert spec == c['ISOLATION_DERIVATIONS'][i]
        assert raw == oldproto[:end] + spec['appended_utf8'].encode()
    else:
        for key in ('end_marker_utf8', 'slice_end', 'bytes', 'sha256', 'git_blob'):
            a, b = c['ISOLATION_DERIVATIONS'][i][key], spec[key]
            if a != b:
                replacements.append((json.dumps(a), json.dumps(b)))
    (OUT / (spec['module'] + '.lean')).write_bytes(raw)
new = old
for a, b in replacements:
    assert new.count(a) == 1, (a, new.count(a))
    new = new.replace(a, b, 1)
restored = new
for a, b in reversed(replacements):
    assert restored.count(b) == 1, (b, restored.count(b))
    restored = restored.replace(b, a, 1)
assert restored == old
cn = constants(new)
assert cn['ISOLATION_DERIVATIONS'] == new_specs
assert cn['PROTOTYPE'] == {**c['PROTOTYPE'], **pbind}
for key in ('AUDIT_THEOREMS', 'COMPILE_TARGETS', 'PROTOTYPE_SCOPE'):
    assert cn[key] == c[key]
old_ast, new_ast = ast.parse(old), ast.parse(new)
defs = lambda a: [ast.dump(n, include_attributes=False) for n in a.body
                 if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef))]
assert defs(old_ast) == defs(new_ast)
calls = lambda a: [ast.dump(n, include_attributes=False) for n in ast.walk(a)
                  if isinstance(n, ast.Call) and ast.unparse(n.func) == 'rec.run']
assert calls(old_ast) == calls(new_ast) and len(calls(new_ast)) == 9
compile(new, str(OUT / 'probe_finite_links.py'), 'exec')
(OUT / 'probe_finite_links.py').write_text(new)
wname = 'erdos128-finite-links-probe-session-3kmy.yml'
wold = (BASE / wname).read_text()
assert wold.count(c['SOURCE_COMMIT']) == 1
wnew = wold.replace(c['SOURCE_COMMIT'], SOURCE)
assert wnew.replace(SOURCE, c['SOURCE_COMMIT']) == wold
assert 'timeout-minutes: 300' in wnew
(OUT / wname).write_text(wnew)
(OUT / 'narrow.diff').write_text(''.join(difflib.unified_diff(
    old.splitlines(True), new.splitlines(True), fromfile='base/probe_finite_links.py',
    tofile='corrected/probe_finite_links.py')) + '\n' + ''.join(difflib.unified_diff(
    wold.splitlines(True), wnew.splitlines(True), fromfile='base/workflow.yml', tofile='corrected/workflow.yml')))
(OUT / 'derived-source-bindings.json').write_text(json.dumps(new_specs, indent=2, sort_keys=True) + '\n')
report = {
    'schema_version': 1, 'kind': 'FINITE_ROW_EIGHT_PREFIX_SOURCE_REPIN_STATIC_REVIEW',
    'status': 'passed_static_only', 'session_id': 'sess-20261214-0602-3kmy',
    'source_commit': SOURCE, 'source_tree': TREE, 'base_source_commit': c['SOURCE_COMMIT'],
    'prototype': cn['PROTOTYPE'], 'prototype_scope': cn['PROTOTYPE_SCOPE'],
    'base_helper': binding(oldraw), 'helper': binding(new.encode()),
    'base_workflow': binding(wold.encode()), 'workflow': binding(wnew.encode()),
    'first_six_prefix_specifications_and_source_bytes_unchanged': True,
    'all58_geometry_manifest_and_source_bindings_unchanged': True,
    'only_helper_changes_source_tree_prototype_and_last_two_prefix_bindings_and_parent_marker': True,
    'entire_prior_helper_restored_by_reversing_exact_scalar_replacements': True,
    'scalar_replacements': [{'old': a, 'new': b} for a, b in replacements],
    'all_top_level_function_and_class_ASTs_unchanged': True,
    'all_nine_command_call_ASTs_unchanged': True,
    'all_RSS_runtime_source_archive_and_object_gate_bodies_unchanged': True,
    'workflow_only_source_pin_changed': True,
    'diagnostic_only_prefix_compiles_required': 8,
    'diagnostic_only_prefix_kernels_required': 8,
    'original_full_prototype_gate': {'fresh_compile_targets': cn['COMPILE_TARGETS'],
        'fresh_kernels_required': 2, 'named_axioms': cn['AUDIT_THEOREMS'],
        'diagnostic_sources_never_imported': True},
    'prefix_command_timeout_seconds': 300, 'original_proof_command_timeout_seconds': 1800,
    'workflow_timeout_minutes': 300, 'aggregate_proof_command_caps_minutes': 230,
    'margin_outside_proof_command_caps_minutes': 70,
    'watchdog_engineering_tests_reused_by_exact_code_equality': True,
    'OS_tests_rerun': False, 'Lean_or_kernel_run_locally': False,
    'proof_sources_or_refs_modified': False, 'prefixes': new_specs,
    'scope_note': 'Only the parent-authorized immutable proof-source checkpoint is re-pinned. '
        'First six accepted prefixes retain identical source bytes; corrected parent and keys '
        'prefixes are newly bound and require fresh strict compilation and independent kernels. '
        'The complete prototype and eight named audits remain separately required, with all182 '
        'remaining rows retained as hypotheses in the conditional branch theorem.'}
(OUT / 'static-review.json').write_text(json.dumps(report, indent=2, sort_keys=True) + '\n')
print(json.dumps({'directory': str(OUT), 'helper': report['helper'], 'workflow': report['workflow'],
    'static_review': binding((OUT / 'static-review.json').read_bytes()),
    'changed_prefixes': new_specs[6:]}, indent=2))
