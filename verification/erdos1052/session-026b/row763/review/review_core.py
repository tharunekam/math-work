#!/usr/bin/env python3
"""Read-only row763 source/guard review. No Lean, generation or artifact execution."""
from pathlib import Path
import ast, collections, datetime, hashlib, json, os, re, subprocess

ROOT = Path('/workspace/scratch/448e01ac7b0a')
OLD = ROOT / 'e1052-026b/row765'
NEW = ROOT / 'e1052-026b/row763'
OUT = ROOT / 'e1052-026b/review-763'
REPO = ROOT / 'e1052-worktree'
BASE = '3161d24cfa0695c5ff575aaed0df44820e826b48'
CLAIM = '305439ed2ffc167d2a14e700c1ca23152123c00b'
OLD_CLAIM = '51dc663efd59a08283aa81890889fff1f8e10d61'
SCOPE = 'h3_ordinary7229_row763_segmented_026b'
SESSION = 'sess-20261214-0607-026b'
checks = []

def need(ok, label):
    checks.append({'label': label, 'passed': bool(ok)})
    if not ok:
        raise ValueError(label)

def ident(raw):
    return {'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()}

def read(path):
    return path.read_bytes()

def git(*args):
    argv = ['git', '--no-replace-objects', '-C', str(REPO), *args]
    process = subprocess.run(argv, env={**os.environ, 'GIT_NO_LAZY_FETCH': '1'},
                             stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    need(process.returncode == 0, 'read-only immutable Git command ' + args[0])
    return process, argv

inventory = json.loads((NEW / 'preparation/inventory.json').read_text())
need(inventory['baseline'] == BASE and inventory['claim_commit'] == CLAIM,
     'accepted row765 baseline and exact row763 claim')
need(len(inventory['files']) == 18 and len({x['path'] for x in inventory['files']}) == 18,
     'exact eighteen distinct frozen files')
need(inventory['row'] == 763 and inventory['lean_executed'] is False,
     'source-only packet identity and native boundary')
strings = {OLD_CLAIM: CLAIM}
numbers = {765: 763, 5749: 7229, 96: 152, 1120: 1131, 4398046511104: 562949953421312,
           95: 78, 392: 342, 633: 711, 42: 49, 35: 36}
old_files = {}
for row in inventory['files']:
    name = row['path']
    actual = ident(read(NEW / name))
    need(all(actual[k] == row[k] for k in actual), 'frozen byte/hash/blob identity ' + name)
    old_name = name.replace('763', '765').replace('7229', '5749')
    previous = ident(read(OLD / old_name))
    old_files[old_name] = previous
    for key in ('sha256', 'git_blob'):
        if previous[key] != actual[key]:
            strings[previous[key]] = actual[key]
    if previous['bytes'] != actual['bytes']:
        numbers[previous['bytes']] = actual['bytes']

paths = ['verification/erdos1052/session-026b/row765/' + name for name in old_files]
baseline_process, baseline_argv = git('ls-tree', '-r', '-z', BASE, '--', *paths)
entries = {record.split(b'\t', 1)[1].decode(): record.split(b'\t', 1)[0].decode()
           for record in baseline_process.stdout.split(b'\0') if record}
need(set(entries) == set(paths), 'all eighteen accepted baseline paths present')
for name, original in old_files.items():
    need(entries['verification/erdos1052/session-026b/row765/' + name] ==
         '100644 blob ' + original['git_blob'], 'accepted baseline Git membership ' + name)
need(len(inventory['preserved_paths_byte_identical']) == 7, 'seven accepted immutable files')
for name in inventory['preserved_paths_byte_identical']:
    need(read(NEW / name) == read(OLD / name), 'unchanged accepted verifier/runtime/dependency/serializer ' + name)

original_raw = read(NEW / 'inputs/CellOrdinary7229.lean')
contract_raw = read(OUT / 'ExpectedTypes763.lean')
need(ident(original_raw) == {'bytes': 1365,
     'sha256': '5803f7526d4f6308572f556e18870e963e0d4aa3ea556318d196d2d8fc159a6d',
     'git_blob': 'aba1cd920469f20e4c69d5fef792f868c2bf4234'}, 'exact immutable original source binding')
need(hashlib.sha256(contract_raw).hexdigest() ==
     '01e6b07c70607e7fd1e79876ce3e031f75912b56517d1a5c8bba71df985c6b5e' and
     read(NEW / 'review/ExpectedTypes763.lean') == contract_raw, 'independent full literal contracts copied exactly')
literal_review = read(OUT / 'literal-contract-review.json')
need(hashlib.sha256(literal_review).hexdigest() ==
     'b666811899fa7f58de351efdf9e78752d9fad76b5923e6b27efc8b848e2244c3',
     'independent original-tree/table/contract review identity')
old_cert = re.findall(r'0x[0-9a-f]+', (OLD / 'inputs/CellOrdinary5749.lean').read_text())[0]
certs = re.findall(r'0x[0-9a-f]+', original_raw.decode())
need(len(certs) == 2 and certs[0] == certs[1] and
     re.findall(r'0x[0-9a-f]+', contract_raw.decode()) == certs,
     'complete unchanged original certificate repeated in both literal contracts')
new_cert = certs[0]
strings.update({old_cert: new_cert, old_cert[2:]: new_cert[2:]})
word = int(new_cert, 16) >> 7
digits = []
while word:
    if word & 1:
        digits.append(8)
        word >>= 1
    else:
        digits.append(1 if word & 2 else 0)
        word >>= 2
need(len(digits) == 1131 and collections.Counter(digits) == {0: 78, 1: 342, 8: 711},
     'independent exact instruction expansion/counts')
need(int(new_cert, 16) % 128 == 49 and (len(digits) + 31) // 32 == 36,
     'cutoff49 and minimum36 independently derived from original literal')

def changed_string(old):
    if old in strings:
        return strings[old]
    if re.fullmatch(r'[0-9a-f]{40}|[0-9a-f]{64}', old):
        return old
    return old.replace('765', '763').replace('5749', '7229').replace('96', '152').replace('1120', '1131')

def compare_ast(old, new, path, changes):
    """Unchanged constants stay unchanged, including the native-header size96.

    Every differing literal must equal an independently permitted parameter.
    Every AST operator, statement, field and ordering must be identical.
    """
    if type(old) is not type(new):
        raise ValueError('AST type differs at ' + path)
    if isinstance(old, ast.Constant):
        if type(old.value) is type(new.value) and old.value == new.value:
            return
        if isinstance(old.value, str) and isinstance(new.value, str):
            expected = changed_string(old.value)
        elif type(old.value) is int and type(new.value) is int:
            expected = numbers.get(old.value, old.value)
        else:
            raise ValueError('Unexpected differing literal at ' + path)
        if expected != new.value:
            raise ValueError('Unapproved literal change at ' + path + ': ' + repr(old.value)[:120] + ' -> ' + repr(new.value)[:120])
        changes.append({'ast_path': path, 'old': old.value, 'new': new.value})
        return
    if isinstance(old, ast.AST):
        if old._fields != new._fields:
            raise ValueError('AST fields differ at ' + path)
        for field in old._fields:
            compare_ast(getattr(old, field), getattr(new, field), path + '.' + field, changes)
    elif isinstance(old, list):
        if len(old) != len(new):
            raise ValueError('AST list size differs at ' + path)
        for index, (left, right) in enumerate(zip(old, new)):
            compare_ast(left, right, path + '[' + str(index) + ']', changes)
    elif old != new:
        raise ValueError('Nonconstant AST operation differs at ' + path)

programs = []
for name in ('generation/generate_modules.py', 'harness/generate.py', 'harness/build_manifest.py',
             'harness/publish_owned.py', 'authentication/authenticate.py'):
    changes = []
    old_tree = ast.parse((OLD / name).read_text())
    new_tree = ast.parse((NEW / name).read_text())
    compare_ast(old_tree, new_tree, name, changes)
    compile((NEW / name).read_text(), str(NEW / name), 'exec')
    need(True, 'whole Python AST guards/operators preserved with only approved row constants ' + name)
    programs.append({'path': name, 'old': ident(read(OLD / name)), 'new': ident(read(NEW / name)),
                     'changed_constants': changes, 'nonconstant_changes': 0})
need(sum(change['old'] == 35 and change['new'] == 36
         for program in programs for change in program['changed_constants']) == 3,
     'exact three structural segment minima changed35 to36')
for name in ('harness/verify.py', 'harness/setup_runtime.py'):
    compile((NEW / name).read_text(), str(NEW / name), 'exec')
    need(True, 'unchanged Python syntax without module execution ' + name)
old_lean = (OLD / 'generation/GenerateRow765.lean').read_text()
expected_lean = old_lean.replace(old_cert, 'ORIGINAL_CERTIFICATE_PLACEHOLDER').replace(OLD_CLAIM, CLAIM)
for left, right in [('765', '763'), ('5749', '7229'), ('96', '152'),
                    ('4398046511104', '562949953421312'), ('1120', '1131')]:
    expected_lean = expected_lean.replace(left, right)
expected_lean = expected_lean.replace('ORIGINAL_CERTIFICATE_PLACEHOLDER', new_cert)
producer = (NEW / 'generation/GenerateRow763.lean').read_text()
need(producer == expected_lean, 'whole Lean producer retains accepted algorithm and only exact row parameters')
need('while !current.1.isEmpty do' in producer and
     'unless current.1.isEmpty && current.2 == 0 do' in producer and 'if chunks >= 64 then' in producer,
     'full pending frontier, exact terminal pair and64-segment bound retained')
need('[31, 223, 607]' in producer and '(55, some ⟨2048' in producer,
     'all original initial state fields retained')
workflow = read(NEW / 'harness/prepared-workflow.yml')
need((OLD / 'harness/prepared-workflow.yml').read_text().replace('765', '763') == workflow.decode(),
     'entire hosted workflow differs only in row identity')

# Only extracted, pure data predicates execute below. Neither full control
# module, generator, native verifier nor artifact reader is imported/executed.
publisher_tree = ast.parse((NEW / 'harness/publish_owned.py').read_text())
selected = [node for node in publisher_tree.body if isinstance(node, ast.FunctionDef) and
            node.name in ('require', 'assert_current_claim')]
need(len(selected) == 2, 'exact isolated ownership predicate selection')
namespace = {'re': re, 'SESSION': SESSION, 'CLAIM': SCOPE}
exec(compile(ast.Module(body=selected, type_ignores=[]), '<isolated ownership predicate>', 'exec'), namespace)

class Ledger:
    def __init__(self, value):
        self.value = value
    def __truediv__(self, ignored):
        return self
    def read_text(self):
        return self.value

ledger_process, ledger_argv = git('show', CLAIM + ':SWARM_STATE.md')
claim_process, claim_argv = git('show', CLAIM + ':verification/erdos1052/session-026b/row763/claim.json')
claim_record = json.loads(claim_process.stdout)
need(claim_record['scope'] == SCOPE and claim_record['session_id'] == SESSION and
     claim_record['status'] == 'CLAIMED', 'actual immutable row763 claim JSON scope/session')
own = SCOPE + ': CLAIMED(' + SESSION + ', 2026-12-14T11:30:00Z)'
foreign = SCOPE + ': CLAIMED(sess-foreign, 2026-12-14T11:31:00Z)'
cases = [('actual complete immutable ledger', ledger_process.stdout.decode(), True),
         ('own exact task', own, True),
         ('table exact task', '| ' + SCOPE + ' | CLAIMED(' + SESSION + ', stamp) | notes |', True),
         ('status-first exact task', 'CLAIMED(' + SESSION + ', stamp) ' + SCOPE, True),
         ('later foreign owner', own + '\n' + foreign, False),
         ('missing claim', 'Root remains OPEN.', False),
         ('suffix impersonation', own.replace(SCOPE, SCOPE + '_other'), False),
         ('plain row only claim', 'row763: CLAIMED(' + SESSION + ', stamp)', False),
         ('missing timestamp', SCOPE + ': CLAIMED(' + SESSION + ', )', False),
         ('ambiguous owners', own + ' CLAIMED(sess-other, later)', False),
         ('unrelated row765 OPEN', own + '\nrow765: OPEN', True),
         ('incidental OPEN prose', own + '\nRoot remains OPEN; ' + SCOPE + ' proof work continues.', True),
         ('other row cannot reauthorize from incidental note', own + '\n' + foreign +
          '\nh3_ordinary5749_row765_segmented_026b: CLAIMED(' + SESSION + ', later) note ' + SCOPE, False)]
for status in ('OPEN', 'PROVED', 'PROVED_RELEASED', 'RELEASED', 'DEAD_END', 'SUBMITTED', 'MERGED', 'READY_FOR_PUBLISH'):
    cases += [('later plain ' + status, own + '\nrow763: ' + status, False),
              ('later exact task ' + status, own + '\n' + SCOPE + ': ' + status, False)]
ownership = []
for label, value, expected in cases:
    try:
        namespace['assert_current_claim'](Ledger(value))
        actual = True
    except RuntimeError:
        actual = False
    need(actual == expected, 'ownership case ' + label)
    ownership.append({'name': label, 'expected': expected, 'observed': actual})

code = 0
for digit in reversed(digits):
    code = digit + 9 * code

def synthetic(n):
    cursors = [[[[0, None]], code // 9 ** min(32 * index, 1131)] for index in range(n + 1)]
    cursors[0] = [[[55, {'lower': 2048, 'tags': [31, 223, 607], 'ratio': [1, 1]}]], code]
    cursors[-1] = [[], 0]
    return {'schema_version': 1, 'session_id': SESSION, 'row': 763, 'w': 7229, 'e': 53,
            'mode': 'ordinary', 'position': 152, 'packed': int(new_cert, 16), 'cutoff': 2**49,
            'encoded_actions': 1131, 'chunk_fuel': 32, 'max_segments': 64, 'segments': n,
            'fully_terminated': True, 'cursors': cursors}

schema_tests = []
for name in ('harness/generate.py', 'authentication/authenticate.py'):
    tree = ast.parse((NEW / name).read_text())
    selected = [node for node in tree.body if isinstance(node, ast.FunctionDef) and
                node.name in ('need', 'unique_json', 'natural', 'cursor_data')]
    need(len(selected) == 4, 'exact isolated cursor schema selection ' + name)
    context = {'json': json, 'Counter': collections.Counter, 'SESSION': SESSION,
               'PACKED': int(new_cert, 16), 'PACKED_WORD': int(new_cert, 16)}
    exec(compile(ast.Module(body=selected, type_ignores=[]), '<isolated cursor schema>', 'exec'), context)
    variants = [('bounded N' + str(n), synthetic(n), True) for n in (36, 37, 64)]
    variants += [('out-of-bound N' + str(n), synthetic(n), False) for n in (35, 65)]
    value = synthetic(37); value['cursors'][-1] = [[[0, None]], 0]
    variants.append(('nonempty final frontier', value, False))
    value = synthetic(37); value['cursors'][36] = [[], 0]
    variants.append(('early terminal before final cursor', value, False))
    value = synthetic(37); value['cutoff'] = 2**42
    variants.append(('stale original cutoff42', value, False))
    value = synthetic(37); value['cursors'][1][1] += 1
    variants.append(('altered original code suffix', value, False))
    for label, value, expected in variants:
        try:
            context['cursor_data'](json.dumps(value).encode())
            actual = True
        except (RuntimeError, ValueError, AssertionError):
            actual = False
        need(actual == expected, 'synthetic schema ' + name + ' ' + label)
        schema_tests.append({'validator': name, 'name': label, 'expected': expected, 'observed': actual,
                             'semantic_transition_or_proof_claim': False})

need(inventory['expected_gate_formulas'] == {
     'candidate_modules': 'N+2', 'source_modules': 'N+6', 'staged_lean_files': 'N+7',
     'native_objects': 'N+7', 'full_cursors': 'N+1', 'literal_contracts': 3,
     'named_axiom_reports': 'N+23', 'canonical_commands': '2*N+15',
     'N': 'Actual observed full-cursor segments, bound to immutable candidate commit before checking'},
     'dynamic module/object/axiom/command formulas retained')
need(inventory['exact_row']['segments'] is None and inventory['exact_row']['min_segments'] == 36 and
     inventory['exact_row']['max_segments'] == 64, 'actual segment count remains unobserved at preparation')
binding = json.loads((NEW / 'generation/input-binding.json').read_text())
need(binding['exact_row'] == inventory['exact_row'] and binding['claim_scope'] == SCOPE and
     binding['claim_commit'] == CLAIM and binding['accepted_control_baseline_commit'] == BASE,
     'all generation metadata row/claim/count bindings agree')

report = {'schema': 'e1052-row763-independent-core-review-v1', 'session_id': SESSION,
          'status': 'SOURCE_BOUND_ROW763_CORE_AND_READER_REVIEW_PASS_PENDING_GENERATION_NATIVE_GATE',
          'utc': datetime.datetime.now(datetime.timezone.utc).isoformat(), 'claim_commit': CLAIM,
          'accepted_baseline': BASE, 'checks_passed': len(checks), 'blocking_findings': [], 'checks': checks,
          'frozen_inventory': {'path': str(NEW / 'preparation/inventory.json'), **ident(read(NEW / 'preparation/inventory.json'))},
          'frozen_files': inventory['files'], 'parameter_only_ast_reviews': programs,
          'immutable_accepted_paths': inventory['preserved_paths_byte_identical'],
          'baseline_tree': {'argv': baseline_argv, 'exit_code': baseline_process.returncode,
                            'stdout': ident(baseline_process.stdout), 'stderr': ident(baseline_process.stderr)},
          'actual_claim_ledger': {'argv': ledger_argv, **ident(ledger_process.stdout)},
          'actual_claim_json': {'argv': claim_argv, **ident(claim_process.stdout)},
          'ownership_predicate_cases': ownership, 'synthetic_schema_cases': schema_tests,
          'independent_contract': ident(contract_raw), 'independent_literal_review': ident(literal_review),
          'review_program': ident(Path(__file__).read_bytes()), 'native_execution': False,
          'artifact_reader_execution': False, 'proof_accepted': False, 'remote_mutations': False,
          'limitations': [
              'Only source syntax, exact accepted Git memberships, pinned parameter-only program changes and isolated pure ownership/schema predicates were evaluated.',
              'Synthetic cursors validate format/frontier rejection only. They are not semantic transitions, Lean candidates, or evidence of the actual segment count.',
              'The actual observed trace and all candidates must be committed before the unchanged canonical gate.',
              'Native compilation, three literal contracts, standard-only named axiom audits, kernel replay and complete actual artifact authentication remain mandatory.',
              'Scope is the original row763 triple only; no whole-H3, upstream checker, publication or merge claim.']}
destination = OUT / 'core-packet-peer-review.json'
with destination.open('x') as stream:
    json.dump(report, stream, indent=2)
    stream.write('\n')
for filename, raw in [('baseline-core-tree.stdout', baseline_process.stdout),
                      ('baseline-core-tree.stderr', baseline_process.stderr)]:
    with (OUT / filename).open('xb') as stream:
        stream.write(raw)
print(json.dumps({'path': str(destination), **ident(read(destination)), 'checks_passed': len(checks),
                  'ownership_cases': len(ownership), 'schema_cases': len(schema_tests)}, indent=2))
