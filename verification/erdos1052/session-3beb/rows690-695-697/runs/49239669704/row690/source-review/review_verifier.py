#!/usr/bin/env python3
"""Independent static review; deliberately never invokes Lean or mutates inputs."""
from pathlib import Path
import ast
import copy
import datetime
import hashlib
import importlib.util
import json
import re
import subprocess
import sys

sys.dont_write_bytecode = True
ROOT = Path('/workspace/scratch/67c9953d4cb1/e1052')
REPO = Path('/workspace/scratch/67c9953d4cb1/pr221058-registry-3beb')
OUT = Path(__file__).parent
PREFIX = Path('verification/erdos1052/session-3beb/rows690-695-697')
SOURCE = '3facff8f70077d3a5ac541b9c8a365f66420e609'
CHECKER = ROOT / PREFIX / 'checker/run_checks.py'
AUDIT = ROOT / PREFIX / 'foundation/construction-audit.json'
BASELINE = Path('/workspace/scratch/67c9953d4cb1/lean-setup-analysis/rows690-695-697/accepted-run_checks.py')
EXPECTED_CHECKER = 'c5af7cdaa9dff970ccf0726199d2fc2e5bccd4d4334030ce33fa8c8c53a18330'
EXPECTED_AUDIT = '7b0cd112041d83f7406dc10a59d866a2b66af54cc03c4c9e8e93688e88b2b23e'

def sha(data):
    return hashlib.sha256(data).hexdigest()

def blob(data):
    return hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()

def ast_members(path):
    parsed = ast.parse(path.read_text())
    members = {node.name: ast.dump(node, include_attributes=False)
               for node in parsed.body if isinstance(node, (ast.FunctionDef, ast.ClassDef))}
    cls = next(node for node in parsed.body if isinstance(node, ast.ClassDef) and node.name == 'Verifier')
    members.update({'Verifier.' + node.name: ast.dump(node, include_attributes=False)
                    for node in cls.body if isinstance(node, ast.FunctionDef)})
    return members

def signature(text, name):
    found = re.findall(r'\btheorem\s+' + name + r'\s*:\s*(.*?)\s*:=', text, re.S)
    assert len(found) == 1
    return re.sub(r'\s+', '', found[0])

def main():
    assert sha(CHECKER.read_bytes()) == EXPECTED_CHECKER
    assert sha(AUDIT.read_bytes()) == EXPECTED_AUDIT
    assert sha(BASELINE.read_bytes()) == '121c9281536142c976b8a83e88fb2d5f170d77fbccbf276a4c07e0f5279bed15'
    current, baseline = ast_members(CHECKER), ast_members(BASELINE)
    invariant = ['sha256', 'blob_sha1', 'write_json', 'file_binding', 'project_objects',
                 'sdk_objects', 'imports_of', 'process_rss', 'process_tree_rss']
    invariant += ['Verifier.' + name for name in ['save', 'bind', 'check_sealed', 'seal',
                  'check_sealed_except', 'stage', 'compile', 'replay', 'export_text']]
    assert all(current[name] == baseline[name] for name in invariant)
    spec = importlib.util.spec_from_file_location('reviewed_verifier', CHECKER)
    verifier = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(verifier)
    audit = json.loads(AUDIT.read_text())
    tree = subprocess.check_output(['git', 'ls-tree', '-r', '-z', SOURCE], cwd=REPO)
    entries = {}
    for raw in tree.split(b'\0'):
        if raw:
            header, path = raw.split(b'\t', 1)
            mode, kind, oid = header.decode().split()
            entries[path.decode()] = (mode, kind, oid)
    bound = {}
    def bind(path, expected):
        local = ROOT / path
        original_copy = ROOT / PREFIX / 'originals' / Path(path).name
        raw = local.read_bytes() if local.is_file() else original_copy.read_bytes()
        assert sha(raw) == expected, path
        assert entries[path] == ('100644', 'blob', blob(raw)), path
        bound[path] = {'bytes': len(raw), 'sha256': sha(raw), 'git_blob_sha1': blob(raw),
                       'read_from': 'local frozen source' if local.is_file() else 'original-byte copy; authenticated against frozen Git tree'}
        return raw.decode()
    bind(str(PREFIX / 'foundation/construction-audit.json'), EXPECTED_AUDIT)
    for _, (path, digest) in verifier.FOUNDATION.items():
        bind(path, digest)
    rows = []
    for row in (690, 695, 697):
        reviewed, count = verifier.audited_row(audit, row)
        assert count == {690: 24, 695: 24, 697: 25}[row]
        original = bind(reviewed['original_source']['path'], reviewed['original_source']['sha256'])
        assert blob(original.encode()) == reviewed['original_source']['blob_sha1']
        for item in reviewed['generated_files']:
            bind(item['path'], item['sha256'])
        guard = bind(reviewed['explicit_guard']['path'], reviewed['explicit_guard']['sha256'])
        assembly = (ROOT / f'lemmas/E1052Session3beb/Row{row}/Assembly.lean').read_text()
        assert all(signature(original, name) == signature(assembly, name)
                   for name in ('position', 'accepted', 'closed'))
        base, index, _, _ = verifier.ROWS[row]
        certificate = re.search(r'theorem accepted : test \.ordinary \d+ (0x[0-9a-f]+) = true', original).group(1)
        assert 'set_option autoImplicit false' in guard and 'set_option relaxedAutoImplicit false' in guard
        assert f'_root_.WitegRejectedCover.ordinaryRows[{index}]? = some {base}' in guard
        assert f'_root_.WitegNumericInstructions.ordinaryCells[{index}]? = some {certificate}' in guard
        assert f'{base} {certificate} = true :=' in guard
        assert f'(_root_.WitegForest.searchMode {base} 53\n    _root_.WitegForest.Mode.ordinary).unresolved = 0 :=' in guard
        for name in ('position', 'accepted', 'closed'):
            theorem = f'_root_.E1052H3Ced9.Remaining.Ordinary{base}.{name}'
            assert f'  @{theorem}\n' in guard and f'#check @{theorem}\n' in guard
            assert f'#print axioms {theorem}\n' in guard
        module_paths = {name: ROOT / path for name, (path, _) in verifier.FOUNDATION.items()}
        module_paths.update({item['path'][:-5].replace('/', '.'): ROOT / item['path']
                             for item in reviewed['generated_files']
                             if not item['path'].endswith('/Contracts.lean')})
        graph = {name: verifier.imports_of(path) for name, path in module_paths.items()}
        seen, order = set(), []
        def visit(name):
            if name in seen:
                return
            seen.add(name)
            for dep in graph[name]:
                if dep in graph:
                    visit(dep)
                else:
                    assert name == 'PureNumericDefault' and (dep == 'Init' or dep.startswith('Init.'))
            order.append(name)
        visit(f'lemmas.E1052Session3beb.Row{row}.Assembly')
        assert seen == set(graph) and len(order) == count + 6
        assert order[0] == 'PureNumericDefault'
        assert 'Init' in graph['PureNumericDefault'] and len(graph['PureNumericDefault']) == 32
        rows.append({'row': row, 'base': base, 'original_index': index, 'segments': count,
                     'project_modules': len(order), 'sealed_modules': count + 7,
                     'actual_stages': 2 * count + 15, 'bound_inputs': count + 9,
                     'exact_original_signatures': True, 'literal_guard_correspondence': True,
                     'full_project_import_closure': True})
    def rejection(label, mutate):
        bad = copy.deepcopy(audit)
        mutate(bad)
        try:
            verifier.audited_row(bad, 690)
        except verifier.GateFailure:
            return label
        raise AssertionError('Malformed construction accepted: ' + label)
    rejected = []
    rejected.append(rejection('missing row', lambda a: a['rows'].pop()))
    rejected.append(rejection('duplicate row identity', lambda a: a['rows'][1].update(packet=690)))
    rejected.append(rejection('changed original base', lambda a: a['rows'][0].update(base=7419)))
    rejected.append(rejection('changed original index', lambda a: a['rows'][0].update(original_index=162)))
    rejected.append(rejection('changed original SHA', lambda a: a['rows'][0]['original_source'].update(sha256='0'*64)))
    rejected.append(rejection('missing canonical signature', lambda a: a['rows'][0]['exact_textual_signature_match'].pop('closed')))
    rejected.append(rejection('boolean segment count', lambda a: a['rows'][0].update(segments=True)))
    rejected.append(rejection('mismatched cursor count', lambda a: a['rows'][0].update(cursor_count=24)))
    rejected.append(rejection('missing contiguous segment', lambda a: a['rows'][0]['generated_files'].pop(3)))
    rejected.append(rejection('duplicate generated path', lambda a: a['rows'][0]['generated_files'].append(copy.deepcopy(a['rows'][0]['generated_files'][0]))))
    rejected.append(rejection('foreign guard path', lambda a: a['rows'][0]['explicit_guard'].update(path='foreign.lean')))
    assert sha(CHECKER.read_bytes()) == EXPECTED_CHECKER and sha(AUDIT.read_bytes()) == EXPECTED_AUDIT
    result = {'session_id': 'sess-20261214-0600-3beb', 'reviewer': '/root/audit_prs',
              'reviewed_at': datetime.datetime.now(datetime.timezone.utc).isoformat(),
              'source_commit': SOURCE, 'checker_sha256': EXPECTED_CHECKER,
              'construction_audit_sha256': EXPECTED_AUDIT, 'checker_bytes': CHECKER.stat().st_size,
              'baseline_sha256': sha(BASELINE.read_bytes()), 'unchanged_critical_functions': invariant,
              'rejected_malformed_audits': rejected, 'rows': rows,
              'frozen_source_bindings': bound, 'no_lean_processes_run': True,
              'status': 'STATIC_REVIEW_PASSED_NATIVE_GATES_REQUIRED'}
    with (OUT / 'implementation-review.json').open('x') as stream:
        stream.write(json.dumps(result, indent=2, sort_keys=True) + '\n')
    print(json.dumps({key:value for key,value in result.items() if key != 'frozen_source_bindings'}, indent=2))
    print('Frozen exact source bindings:', len(bound))

if __name__ == '__main__':
    main()
