#!/usr/bin/env python3
"""Independent source/parameter review only; no proof, Git mutation or workflow."""
import ast
import copy
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
OLD = ROOT / 'row759'
NEW = ROOT / 'row764'
BASE = '58afb8ec21e26b1a530adf06ebdc55708d997d3d'
CLAIM = '733a8feb231069906739533002955426888c8450'
CHECKS = []


def need(ok, label):
    CHECKS.append({'check': label, 'passed': bool(ok)})
    if not ok:
        raise ValueError(label)


def fp(raw):
    return {'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()}


def values(text):
    result = {}
    for node in ast.parse(text).body:
        if isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
            try:
                result[node.targets[0].id] = ast.literal_eval(node.value)
            except (ValueError, TypeError):
                pass
    return result


ALIASES = [('ExpectedTypes759', 'ExpectedTypes764'), ('Row759', 'Row764'),
           ('row759', 'row764'), ('ROW759', 'ROW764'), ('row 759', 'row 764'),
           ('Ordinary8521', 'Ordinary14653'), ('ordinary8521', 'ordinary14653'),
           ('packed759', 'packed764'), ('packet759', 'packet764'), ('position197', 'position440')]
NUMBERS = {759: 764, 8521: 14653, 197: 440, 1070: 1119, 392: 369, 600: 672,
           9007199254740992: 2251799813685248, 34: 35}


def string_parameters(value):
    for a, b in ALIASES:
        value = value.replace(a, b)
    for a, b in NUMBERS.items():
        value = re.sub(r'(?<![A-Za-z0-9])' + str(a) + r'(?![A-Za-z0-9])', str(b), value)
    return value


class Parameters(ast.NodeTransformer):
    def __init__(self, strings):
        self.strings = strings

    def visit_Constant(self, node):
        if type(node.value) is int and node.value in NUMBERS:
            node.value = NUMBERS[node.value]
        elif type(node.value) is str:
            node.value = self.strings.get(node.value, string_parameters(node.value))
        return node

    def visit_Dict(self, node):
        node = self.generic_visit(node)
        for key, value in zip(node.keys, node.values):
            if isinstance(key, ast.Constant) and key.value == 'cutoff_exponent':
                need(isinstance(value, ast.Constant) and value.value == 53,
                     'Only original cutoff metadata exponent is rebound')
                value.value = 51
        return node


def hide_bindings(tree, names):
    seen = set()
    for node in tree.body:
        if isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
            name = node.targets[0].id
            if name in names:
                seen.add(name)
                node.value = ast.Constant(value='INDEPENDENTLY_CHECKED_BINDING:' + name)
    need(seen == set(names), 'Exact changed binding assignment inventory: ' + ','.join(sorted(names)))
    return tree


def main():
    report = {'schema': 'e1052-026b-row764-independent-core-packet-review-v1',
              'reviewer': '/root/audit_index', 'session_id': 'sess-20261214-0607-026b',
              'status': 'REJECTED_OR_INCOMPLETE', 'complete': False,
              'baseline': BASE, 'claim_commit': CLAIM, 'row': 764,
              'lean_execution': False, 'proof_generation': False,
              'remote_actions': False, 'claim_or_ref_mutation': False,
              'failure': None}
    try:
        before = json.loads((OLD / 'preparation/inventory.json').read_bytes())
        inventory_raw = (NEW / 'preparation/inventory.json').read_bytes()
        inventory = json.loads(inventory_raw)
        old_files = {r['path']: r for r in before['files']}
        files = {r['path']: r for r in inventory['files']}
        need(len(files) == len(inventory['files']) == 18, 'Exactly18 distinct core files')
        need(inventory['baseline'] == BASE and inventory['claim_commit'] == CLAIM,
             'Exact accepted baseline and original owned claim')
        for path, row in files.items():
            need(fp((NEW / path).read_bytes()) == {k: row[k] for k in ('bytes', 'sha256', 'git_blob')},
                 'Frozen new core binding: ' + path)
        for path, row in old_files.items():
            need(fp((OLD / path).read_bytes()) == {k: row[k] for k in ('bytes', 'sha256', 'git_blob')},
                 'Accepted baseline local binding: ' + path)
        argv = ['git', '--no-replace-objects', '-C', str(ROOT.parent / 'e1052-worktree'),
                'ls-tree', '-r', '-z', BASE, '--', 'verification/erdos1052/session-026b/row759/']
        cp = subprocess.run(argv, capture_output=True, check=False, timeout=20,
                            env=dict(os.environ, GIT_NO_LAZY_FETCH='1'))
        need(cp.returncode == 0 and cp.stderr == b'', 'Read exact accepted baseline tree without fetching')
        tree = {}
        for row in cp.stdout.split(b'\0'):
            if row:
                mode_type_oid, path = row.split(b'\t')
                tree[path.decode().removeprefix('verification/erdos1052/session-026b/row759/')] = mode_type_oid.split()[2].decode()
        for path, row in old_files.items():
            need(tree.get(path) == row['git_blob'], 'Accepted immutable tree binding: ' + path)
        report['accepted_baseline_tree_command'] = {'argv': argv, 'stdout': fp(cp.stdout),
                                                   'stderr': fp(cp.stderr), 'exit_code': cp.returncode}

        preserved = ['inputs/PureNumericDefault.lean', 'inputs/Composition.lean', 'inputs/Adapter.lean',
                     'harness/verify.py', 'harness/setup_runtime.py', 'harness/accepted-runtime-manifest.json',
                     'authentication/lean-module.cpp']
        for path in preserved:
            need((OLD / path).read_bytes() == (NEW / path).read_bytes(), 'Complete bytes preserved: ' + path)
        need(files['harness/verify.py']['sha256'] == 'd682b25a76b18663b2508a4cb075140beb35c8e5d0fb87ce702e6252a02ed044',
             'Exact accepted7a76 generic verifier')
        need(files['harness/accepted-runtime-manifest.json']['sha256'] == '58c5e235efa0908e5a04b8d14a8cbdfc308ad8fb8f4ef733ac08eee0b91be99a',
             'Complete accepted Init runtime manifest preserved')
        need((NEW / 'review/ExpectedTypes764.lean').read_bytes() == (HERE / 'ExpectedTypes764.lean').read_bytes(),
             'Independent literal contracts staged without edits')
        original = (NEW / 'inputs/CellOrdinary14653.lean').read_bytes()
        need(fp(original) == {'bytes': 1378, 'sha256': '21548a09dfd51e813528f7508fea0256240ce71b7087278d3e3738e892b02a35',
                              'git_blob': '7193c9368ea66861e579c984a71e0a813ddfd8ad'}, 'Exact immutable original input')
        packed = re.findall(rb'0x[0-9a-f]+', original)[0].decode()
        old_packed = re.findall(rb'0x[0-9a-f]+', (OLD / 'inputs/CellOrdinary8521.lean').read_bytes())[0].decode()
        original_binding = fp(original)
        contract_binding = fp((HERE / 'ExpectedTypes764.lean').read_bytes())
        strings = {old_files['inputs/CellOrdinary8521.lean']['git_blob']: original_binding['git_blob'],
                   old_files['review/ExpectedTypes759.lean']['git_blob']: contract_binding['git_blob']}
        bindings = {
            'generation/generate_modules.py': {'PACKED'},
            'harness/generate.py': {'CLAIM', 'PACKED', 'PINNED'},
            'harness/build_manifest.py': {'CLAIM', 'FIXED', 'GENERATOR_CONTROL_SHA'},
            'harness/publish_owned.py': {'CLAIM_COMMIT', 'GENERATOR_CONTROL_SHA'},
            'authentication/authenticate.py': {'CLAIM', 'FIXED', 'PACKED_WORD', 'BUILDER', 'ORCHESTRATOR',
                                               'WORKFLOW', 'PUBLISHER', 'GENERATOR_SHA256', 'EMITTER_SHA256'},
        }
        ast_reviews = []
        for path, names in bindings.items():
            a = (OLD / path).read_text()
            b = (NEW / path).read_text()
            if path == 'authentication/authenticate.py':
                old = 'data["cutoff"] == 2 ** 53 and PACKED_WORD % 128 == 53'
                need(a.count(old) == 1, 'One exact original reader cutoff expression')
                a = a.replace(old, 'data["cutoff"] == 2 ** 51 and PACKED_WORD % 128 == 51')
            expected = Parameters(strings).visit(hide_bindings(ast.parse(a), names))
            actual = hide_bindings(ast.parse(b), names)
            need(ast.dump(expected, include_attributes=False) == ast.dump(actual, include_attributes=False),
                 'All executable AST unchanged except enumerated exact row parameters/pins: ' + path)
            ast_reviews.append({'path': path, 'binding_assignments_separately_checked': sorted(names),
                                'all_other_executable_AST_preserved': True})
        old_gen = (OLD / 'generation/GenerateRow759.lean').read_text()
        expected_gen = old_gen.replace(old_packed, packed).replace(
            '5a5a94d0e9a245b8a05fa69ace49060832fb2821', CLAIM)
        expected_gen = string_parameters(expected_gen)
        need(expected_gen == (NEW / 'generation/GenerateRow764.lean').read_text(),
             'Whole Lean generator bytes differ only in exact original parameters and ownership')
        need(string_parameters((OLD / 'harness/prepared-workflow.yml').read_text()) ==
             (NEW / 'harness/prepared-workflow.yml').read_text(),
             'Whole workflow bytes differ only in owned row identity/path')

        gen = values((NEW / 'harness/generate.py').read_text())
        builder = values((NEW / 'harness/build_manifest.py').read_text())
        publisher = values((NEW / 'harness/publish_owned.py').read_text())
        reader = values((NEW / 'authentication/authenticate.py').read_text())
        emit = values((NEW / 'generation/generate_modules.py').read_text())
        need(gen['CLAIM'] == builder['CLAIM'] == reader['CLAIM'] == publisher['CLAIM_COMMIT'] == CLAIM,
             'All source controls retain exact claim733a8feb')
        need(emit['PACKED'] == packed, 'Emitter packed literal equals immutable original')
        for src, dst, size, sha, blob in gen['PINNED']:
            need(fp((NEW / src).read_bytes()) == {'bytes': size, 'sha256': sha, 'git_blob': blob},
                 'Orchestrator pins exact staged bytes: ' + src)
        need([x[:2] for x in gen['PINNED']] == [
            ('inputs/PureNumericDefault.lean', 'source/PureNumericDefault.lean'),
            ('inputs/Composition.lean', 'source/lemmas/H3ResidualF2f3/Composition.lean'),
            ('inputs/Adapter.lean', 'source/lemmas/H3SegmentedF2f3/Adapter.lean'),
            ('inputs/CellOrdinary14653.lean', 'source/original/CellOrdinary14653.lean'),
            ('review/ExpectedTypes764.lean', 'source/ExpectedTypes764.lean'),
            ('generation/GenerateRow764.lean', 'generation/GenerateRow764.lean'),
            ('generation/generate_modules.py', 'generation/generate_modules.py')], 'Exact seven original stage routes')
        fixed = {'PureNumericDefault.lean': fp((NEW / 'inputs/PureNumericDefault.lean').read_bytes()),
                 'lemmas/H3ResidualF2f3/Composition.lean': fp((NEW / 'inputs/Composition.lean').read_bytes()),
                 'lemmas/H3SegmentedF2f3/Adapter.lean': fp((NEW / 'inputs/Adapter.lean').read_bytes()),
                 'ExpectedTypes764.lean': contract_binding, 'original/CellOrdinary14653.lean': original_binding}
        need(builder['FIXED'] == reader['FIXED'] == fixed, 'Manifest builder and reader bind all five exact immutable inputs')
        need(builder['GENERATOR_CONTROL_SHA'] == publisher['GENERATOR_CONTROL_SHA'] ==
             files['harness/generate.py']['sha256'], 'Builder/publisher pin the reviewed generator control')
        for name, path in {'BUILDER': 'harness/build_manifest.py', 'ORCHESTRATOR': 'harness/generate.py',
                           'WORKFLOW': 'harness/prepared-workflow.yml', 'PUBLISHER': 'harness/publish_owned.py',
                           'GENERATOR_SHA256': 'generation/GenerateRow764.lean',
                           'EMITTER_SHA256': 'generation/generate_modules.py'}.items():
            need(reader[name] == files[path]['sha256'], 'Independent reader binds exact executable control: ' + name)
        for path, name in [('harness/generate.py', 'PACKED'), ('authentication/authenticate.py', 'PACKED_WORD')]:
            nodes = [n for n in ast.parse((NEW / path).read_text()).body if isinstance(n, ast.Assign)
                     and isinstance(n.targets[0], ast.Name) and n.targets[0].id == name]
            call = nodes[0].value
            need(len(nodes) == 1 and isinstance(call, ast.Call) and isinstance(call.func, ast.Name)
                 and call.func.id == 'int' and len(call.args) == 2 and ast.literal_eval(call.args[1]) == 16
                 and int(ast.literal_eval(call.args[0]), 16) == int(packed, 16), 'Exact full packed word binding: ' + path)
        input_binding = json.loads((NEW / 'generation/input-binding.json').read_bytes())
        need(input_binding['exact_row'] == inventory['exact_row'], 'Generation metadata matches frozen original row')
        row = input_binding['exact_row']
        need((row['packet_index'], row['base'], row['table_index'], row['exponent'], row['cutoff_exponent'], row['cutoff']) ==
             (764, 14653, 440, 53, 51, str(2 ** 51)), 'Search53 and cutoff51 remain distinct at every metadata boundary')
        need(row['segments'] is None and row['min_segments'] == 35 and row['max_segments'] == 64 and
             row['terminal_cursor'] == [[], 0] and row['continue_after_zero_code'] is True,
             'Actual terminal segment count remains unknown and full pending work is mandatory')
        need(row['encoded_actions'] == 1119 and row['action_counts'] == {'0': 78, '1': 369, '8': 672}
             and row['packed'] == packed and row['segment_fuel'] == 32, 'Original decoded action stream and fuel')
        for key, path in [('generator', 'generation/GenerateRow764.lean'), ('emitter', 'generation/generate_modules.py'),
                          ('independent_contract', 'review/ExpectedTypes764.lean')]:
            need(input_binding[key] == fp((NEW / path).read_bytes()), 'Input binding exact source: ' + key)
        for path in files:
            if path.endswith('.py'):
                compile((NEW / path).read_text(), path, 'exec')
                need(True, 'Syntax compiles without executing: ' + path)
        need((NEW / 'harness/verify.py').read_bytes() == (OLD / 'harness/verify.py').read_bytes(),
             'No change to command policy, native object verification, standard axiom checks or kernel replay')
        report.update(status='PASS_STATIC_CORE_AND_INDEPENDENT_READER_REVIEW_NATIVE_PENDING', complete=True,
                      frozen_inventory=fp(inventory_raw), files=inventory['files'], ast_reviews=ast_reviews,
                      exact_row=row, expected_gate_formulas=input_binding['expected_gate_formulas'],
                      preserved_exact_paths=preserved, core_approved=True, independent_reader_approved=True,
                      policy_boundary='Native generation and canonical proof acceptance are still pending; no actual N, Lean success, whole-H3 proof, upstream filing, or merge is inferred.')
    except Exception as exc:
        report['failure'] = type(exc).__name__ + ': ' + str(exc)
    report.update(checks=CHECKS, check_count=len(CHECKS), failed_checks=sum(not r['passed'] for r in CHECKS),
                  reviewed_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(), source=fp(Path(__file__).read_bytes()))
    destination = HERE / 'core-packet-peer-review.json'
    with destination.open('x') as stream:
        json.dump(report, stream, indent=2, sort_keys=True)
        stream.write('\n')
    print(json.dumps({'complete': report['complete'], 'checks': report['check_count'],
                      'failed_checks': report['failed_checks'], 'failure': report['failure'],
                      'report': fp(destination.read_bytes())}))
    return 0 if report['complete'] else 1


if __name__ == '__main__':
    raise SystemExit(main())
