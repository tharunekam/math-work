#!/usr/bin/env python3
"""Static authentication and malformed-audit rejection checks; never runs Lean."""
import argparse
import ast
import copy
import hashlib
import json
from pathlib import Path
import subprocess
import types

BASELINE_SHA = 'c5af7cdaa9dff970ccf0726199d2fc2e5bccd4d4334030ce33fa8c8c53a18330'
CHECKER_SHA = 'f996f6d3e0caf18bbcc06fc3c700d6814a6ed3e4c12a7df98967b62727ef9179'
PREFIX = Path('verification/erdos1052/session-3beb/rows710-712')


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def identity(path):
    data = Path(path).read_bytes()
    return identity_bytes(data)


def identity_bytes(data):
    return {'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest(),
            'git_blob_sha1': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()}


def normalized_ast(source):
    tree = ast.parse(source)
    for node in tree.body:
        if isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
            if node.targets[0].id in {'PREFIX', 'ROWS'}:
                node.value = ast.Constant(value='AUTHORIZED_BATCH_SUBSTITUTION')
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and node.value in (
                'Audit rows must be exactly the three claimed packet IDs',
                'Audit rows must be exactly the claimed packet IDs'):
            node.value = ast.Constant(value='AUTHORIZED_DIAGNOSTIC_GENERALIZATION').value
    return ast.dump(tree, include_attributes=False)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source-checkout', required=True)
    parser.add_argument('--audit-sha256', required=True)
    parser.add_argument('--output', required=True)
    args = parser.parse_args()
    root = Path(args.source_checkout).resolve()
    checker_path = root / PREFIX / 'checker/run_checks.py'
    baseline_path = root / 'verification/erdos1052/session-3beb/rows690-695-697/checker/run_checks.py'
    checker_id, baseline_id = identity(checker_path), identity(baseline_path)
    require(checker_id['sha256'] == CHECKER_SHA, 'Frozen checker changed')
    require(baseline_id['sha256'] == BASELINE_SHA, 'Accepted baseline changed')
    checker_source = checker_path.read_text()
    compile(checker_source, str(checker_path), 'exec')
    require(normalized_ast(checker_source) == normalized_ast(baseline_path.read_text()),
            'Implementation differs outside the authorized prefix/static pins/diagnostic')
    module = types.ModuleType('e1052_rows710_712_static_review')
    module.__file__ = str(checker_path)
    exec(compile(checker_source, str(checker_path), 'exec'), module.__dict__)
    require(set(module.ROWS) == {710, 712}, 'Claimed row set')
    require(module.PREFIX == PREFIX and module.TIMEOUT_SECONDS == 300 and module.RSS_LIMIT_KIB == 3500 * 1024,
            'Prefix or process limits changed')
    audit_path = root / PREFIX / 'foundation/construction-audit.json'
    audit_id = identity(audit_path)
    require(audit_id['sha256'] == args.audit_sha256, 'Audit SHA mismatch')
    audit = json.loads(audit_path.read_text())
    rows = {}
    for row in (710, 712):
        reviewed, count = module.audited_row(audit, row)
        base, index, original_sha, original_blob = module.ROWS[row]
        original = root / reviewed['original_source']['path']
        if original.is_file():
            original_id = identity(original)
            original_access = 'canonical worktree file'
        else:
            # Sparse checkout omits these paths locally. Read the exact tracked
            # HEAD blob without editing the checkout or weakening the native gate.
            head_blob = subprocess.run(['git', '-C', str(root), 'rev-parse',
                                        'HEAD:' + reviewed['original_source']['path']],
                                       check=True, capture_output=True, text=True).stdout.strip()
            require(head_blob == original_blob, 'Canonical Git HEAD original blob mismatch')
            original_bytes = subprocess.run(['git', '-C', str(root), 'cat-file', 'blob', head_blob],
                                            check=True, capture_output=True).stdout
            original_id = identity_bytes(original_bytes)
            original_access = 'canonical Git HEAD blob; sparse worktree path absent'
        require(original_id['sha256'] == original_sha and original_id['git_blob_sha1'] == original_blob,
                'Original source byte binding')
        copied_original = identity(root / PREFIX / f'originals/CellOrdinary{base}.lean')
        require(copied_original == original_id, 'Original copy differs')
        for item in reviewed['generated_files']:
            actual = identity(root / item['path'])
            require(actual['sha256'] == item['sha256'], 'Generated source SHA mismatch: ' + item['path'])
            if 'bytes' in item:
                require(actual['bytes'] == item['bytes'], 'Generated source size mismatch')
            if 'git_blob_sha1' in item:
                require(actual['git_blob_sha1'] == item['git_blob_sha1'], 'Generated source Git blob mismatch')
        guard = reviewed['explicit_guard']
        guard_id = identity(root / guard['path'])
        require(guard_id['sha256'] == guard['sha256'] and guard_id['bytes'] == guard['bytes'], 'Guard byte binding')
        validation_path = root / PREFIX / f'row{row}/generation-validation.json'
        validation = json.loads(validation_path.read_text())
        require(validation['row'] == row and validation['segment_count'] == count
                and validation['cursor_count'] == count + 1 and validation['terminal'] == '([], 0)',
                'Actual generator manifest count/terminal mismatch')
        rows[str(row)] = {
            'base': base, 'ordinary_index': index, 'segments': count, 'cursors': count + 1,
            'row_proof_modules': count + 3, 'project_modules': count + 6,
            'sealed_modules': count + 7, 'strict_compilations': count + 7,
            'kernel_replays': count + 7, 'actual_commands': 2 * count + 15,
            'bound_inputs': count + 9, 'original_source': dict(original_id, access=original_access),
            'guard': dict(guard_id, path=guard['path']),
            'generation_validation': dict(identity(validation_path), path=str(validation_path.relative_to(root))),
            'generated_file_count': len(reviewed['generated_files']),
            'meaning': 'Expected native gates only; these static checks do not prove the row.'}

    def target(candidate):
        return next(item for item in candidate['rows'] if item['packet'] == 710)

    def mutate_missing_segment(candidate):
        entry = target(candidate)
        entry['generated_files'] = [item for item in entry['generated_files'] if not item['path'].endswith('/Segment000.lean')]

    def mutate_duplicate_source(candidate):
        entry = target(candidate)
        entry['generated_files'].append(copy.deepcopy(entry['generated_files'][0]))

    def mutate_wrong_guard(candidate):
        target(candidate)['explicit_guard']['path'] = str(PREFIX / 'foundation/Row712ExplicitContracts3beb.lean')

    mutations = [
        ('missing_claimed_row', lambda a: a['rows'].pop()),
        ('extra_previous_batch_row', lambda a: a['rows'].append(dict(copy.deepcopy(a['rows'][0]), packet=697))),
        ('duplicate_claimed_row', lambda a: a['rows'].__setitem__(1, copy.deepcopy(a['rows'][0]))),
        ('wrong_original_index', lambda a: target(a).__setitem__('original_index', 359)),
        ('wrong_original_base', lambda a: target(a).__setitem__('base', 12689)),
        ('wrong_original_sha', lambda a: target(a)['original_source'].__setitem__('sha256', '0' * 64)),
        ('wrong_original_git_blob', lambda a: target(a)['original_source'].__setitem__('blob_sha1', '0' * 40)),
        ('unreviewed_original_signature', lambda a: target(a)['exact_textual_signature_match'].__setitem__('accepted', False)),
        ('missing_segment', mutate_missing_segment),
        ('duplicate_generated_source', mutate_duplicate_source),
        ('wrong_guard_row', mutate_wrong_guard),
        ('missing_guard_hash', lambda a: target(a)['explicit_guard'].pop('sha256')),
        ('boolean_segment_count', lambda a: target(a).__setitem__('segments', True)),
        ('negative_segment_count', lambda a: target(a).__setitem__('segments', -1)),
        ('wrong_cursor_count', lambda a: target(a).__setitem__('cursor_count', 0)),
    ]
    rejected = []
    for label, mutation in mutations:
        candidate = copy.deepcopy(audit)
        mutation(candidate)
        try:
            module.audited_row(candidate, 710)
        except module.GateFailure as error:
            rejected.append({'case': label, 'result': 'REJECTED', 'message': str(error)})
        else:
            raise RuntimeError('Malformed audit unexpectedly accepted: ' + label)
    require(identity(checker_path) == checker_id and identity(audit_path) == audit_id,
            'Checker/audit changed during static review')
    result = {'session_id': 'sess-20261214-0600-3beb', 'status': 'STATIC_SCHEMA_PREFLIGHT_PASS',
              'checker': dict(checker_id, path=str(checker_path.relative_to(root))),
              'baseline': dict(baseline_id, path=str(baseline_path.relative_to(root))),
              'source_audit': dict(audit_id, path=str(audit_path.relative_to(root))),
              'normalized_complete_ast_equal': True, 'python_syntax_pass': True,
              'actual_source_and_guard_byte_bindings_pass': True, 'rows': rows,
              'malformed_cases_rejected': rejected, 'lean_commands_executed': 0,
              'proofs_verified': False, 'whole_H3_proved': False,
              'meaning': 'Source/audit schema and immutable identities only; actual native proof gate remains required.',
              'preflight_script': identity(__file__)}
    output = Path(args.output)
    require(output.parent.resolve() == checker_path.parent.resolve(), 'Preflight output must stay inside owned checker directory')
    output.write_text(json.dumps(result, indent=2, sort_keys=True) + '\n')
    print(json.dumps({'status': result['status'], 'checker_sha256': CHECKER_SHA, 'audit_sha256': args.audit_sha256,
                      'rows': {row: {key: value[key] for key in ('segments', 'actual_commands', 'strict_compilations', 'kernel_replays', 'bound_inputs')}
                               for row, value in rows.items()}, 'malformed_cases_rejected': len(rejected), 'lean_commands_executed': 0}, sort_keys=True))


if __name__ == '__main__':
    main()
