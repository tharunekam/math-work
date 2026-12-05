"""Pinned, isolated verification of w28 polynomial-distribution proofs and exact lemma goals."""
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import secrets
import subprocess
import sys

TARGET = 'mo-259626'
TARGET_DECL = 'OMA.S_mo_259626.main'
STATEMENT = 'statements/mo-259626.lean'
STATEMENT_BLOB = '9da9e41d64ecc0f0b5376a623cbeacd1f1a6ad8d'
MODULE = 'OMAStatements.S_mo_259626'
WORKER_ROOT = 'research/math-fleet/workers/w28'
WORKER = WORKER_ROOT + '/mo259626'
RUN_PATH = 'runs/20261204T1907Z-mo259626/'
REQUEST = WORKER + '/verifier/request.json'
UPSTREAM = 'cb151dc4c59778f93d1616d2876f36655f85e5d8'
CANDIDATE_HEAD = 'f740e8db9a159c5febde2be65a992f77be6a1707'
FORMAL = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
MATHLIB = '0df444a360eaa60ab8c11dca51a86af692955474'
COMPILER = '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
ARCHIVE = '890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235'
BASE = Path.cwd()
SLOT = os.environ.get('W28_SLOT', 'root')
SLOTS = {'averaging', 'geometry', 'gaps', 'integration', 'root'}
if SLOT not in SLOTS:
    raise ValueError('unknown check slot')
EVIDENCE, CHECKER, FC = [BASE / name for name in ('evidence', 'checker', 'formal')]
RESULTS, INPUTS = BASE / 'results' / SLOT, BASE / ('inputs-' + SLOT)
GOAL_BUILD, PROBE_OUTPUT = BASE / ('goal-build-' + SLOT), BASE / ('probe-output-' + SLOT)
RECEIPT = RESULTS / 'receipt.json'
PROOF = f'proofs/{TARGET}.lean'
CHECK_SH = '86418813a1ec40ac6f59c89920c7201c5788af1a'
LINT_PY = '1de1860775096b64aa201a05483e73a5b8309d61'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def git(repo, *args):
    return subprocess.check_output(['git', '-C', repo, *args]).decode().strip()


def record(**fields):
    RESULTS.mkdir(exist_ok=True)
    data = json.loads(RECEIPT.read_bytes()) if RECEIPT.exists() else {}
    RECEIPT.write_text(json.dumps({**data, **fields}, ensure_ascii=False, indent=2) + '\n')


def valid_request(req):
    require(isinstance(req, dict), 'invalid request')
    common = {'mode', 'target', 'source', 'sha256'}
    if req.get('mode') == 'lemma':
        expected = common | {'goal', 'goal_sha256', 'declaration'}
        if 'universe_count' in req:
            require(type(req['universe_count']) is int and 0 <= req['universe_count'] <= 8, 'invalid universe count')
            expected.add('universe_count')
        require(isinstance(req.get('declaration'), str) and re.fullmatch(r'(?:MathFleet\.W28|OMA\.S_mo_259626)\.(?:[A-Za-z][A-Za-z0-9_]*\.)*[A-Za-z][A-Za-z0-9_]*', req['declaration']), 'invalid lemma declaration')
    else:
        require(req.get('mode') == 'root', 'invalid verification mode')
        expected = common | {'candidate_head'}
        require(req.get('candidate_head') == CANDIDATE_HEAD, 'wrong clean-root commit')
    require(set(req) == expected and req['target'] == TARGET, 'wrong fields or problem')
    for key in expected & {'source', 'goal'}:
        require(isinstance(req[key], str) and re.fullmatch(r'[A-Za-z][A-Za-z0-9_-]{0,96}\.lean', req[key].removeprefix(RUN_PATH)), 'invalid candidate basename')
    for key in expected & {'sha256', 'goal_sha256'}:
        require(isinstance(req[key], str) and re.fullmatch(r'[a-f0-9]{64}', req[key]), 'invalid source digest')
    if req['mode'] == 'lemma':
        require(req['source'] != req['goal'], 'the expected proposition must be a separate file')


def git_blob(repo, base, path, limit):
    entry = git(repo, 'ls-tree', base, '--', path).split('\t')
    require(len(entry) == 2 and entry[1] == path, 'missing Git source: ' + path)
    mode, kind, oid = entry[0].split()
    require((mode, kind) == ('100644', 'blob'), 'expected regular nonexecutable source')
    require(0 < int(git(repo, 'cat-file', '-s', oid)) <= limit, 'source size outside permitted range')
    return subprocess.check_output(['git', '-C', repo, 'cat-file', 'blob', oid]), oid


def candidate(name, expected, sha):
    path = WORKER_ROOT + '/' + name if name.startswith(RUN_PATH) else WORKER + '/candidates/' + name
    raw, oid = git_blob(EVIDENCE, sha, path, 524288)
    require(digest(raw) == expected, 'submitted SHA-256 differs from event blob')
    return raw, {'path': path, 'blob': oid, 'sha256': expected, 'bytes': len(raw)}


def stage_root(raw, oid):
    # The checker is a pinned sparse checkout. Build a local Git commit whose only delta
    # is the exact proof. Never alter an existing upstream proof or update a remote ref.
    require(not git(CHECKER, 'ls-tree', 'HEAD', '--', PROOF), 'upstream root already has a proof')
    path = CHECKER / PROOF
    path.parent.mkdir(exist_ok=True)
    path.write_bytes(raw)
    require(git(CHECKER, 'hash-object', '-w', PROOF) == oid, 'candidate blob differs')
    git(CHECKER, 'update-index', '--add', '--cacheinfo', '100644,' + oid + ',' + PROOF)
    tree = git(CHECKER, 'write-tree')
    # Reconstruct the exact local publication commit, including its reviewed metadata.
    stamp = '2026-12-05T18:56:00+00:00'
    env = dict(os.environ, GIT_AUTHOR_NAME='Tharun', GIT_AUTHOR_EMAIL='87104995+tharunekam@users.noreply.github.com',
               GIT_COMMITTER_NAME='Tharun', GIT_COMMITTER_EMAIL='87104995+tharunekam@users.noreply.github.com',
               GIT_AUTHOR_DATE=stamp, GIT_COMMITTER_DATE=stamp)
    commit = subprocess.check_output(['git', '-C', CHECKER, 'commit-tree', tree, '-p', UPSTREAM,
                                      '-m', 'Simplify the local distribution and value gaps proof for MO 259626'], env=env).decode().strip()
    require(commit == CANDIDATE_HEAD, 'reconstructed submission differs from reviewed clean commit')
    require(git(CHECKER, 'diff', '--name-only', UPSTREAM, commit).splitlines() == [PROOF], 'unexpected Git delta')
    git(CHECKER, 'update-ref', '--no-deref', 'HEAD', commit, UPSTREAM)
    require(git(CHECKER, 'rev-parse', f'HEAD:{PROOF}') == oid, 'candidate readback mismatch')
    return commit


def read_checks(raw):
    data = json.loads(raw)
    require(isinstance(data, dict) and set(data) == {'checks'}, 'invalid check manifest')
    checks = data['checks']
    require(isinstance(checks, dict) and 1 <= len(checks) <= len(SLOTS), 'invalid check count')
    require(set(checks) <= SLOTS, 'unknown check slot')
    require('root' not in checks or len(checks) == 1, 'root verification must be isolated from lemma checks')
    for slot, req in checks.items():
        valid_request(req)
        require((slot == 'root') == (req['mode'] == 'root'), 'wrong verification mode for slot')
    return checks


def slots():
    sha = os.environ['GITHUB_SHA']
    require(os.environ['GITHUB_REF'] == 'refs/heads/research/math-fleet/w28', 'wrong branch')
    require(git(EVIDENCE, 'rev-parse', 'HEAD') == sha, 'wrong evidence checkout')
    raw, _ = git_blob(EVIDENCE, sha, REQUEST, 16384)
    print(' '.join(sorted(read_checks(raw))))


def stage():
    require(git(CHECKER, 'rev-parse', 'HEAD') == UPSTREAM and git(FC, 'rev-parse', 'HEAD') == FORMAL, 'wrong trusted checkout')
    require(git(CHECKER, 'hash-object', STATEMENT) == STATEMENT_BLOB, 'registered statement changed')
    folder = FC / 'OMAStatements'
    folder.mkdir()
    (folder / 'S_mo_259626.lean').write_bytes((CHECKER / STATEMENT).read_bytes())
    lakefile = FC / 'lakefile.toml'
    config = lakefile.read_text()
    require('name = "OMAStatements"' not in config, 'unexpected pre-existing statement library')
    lakefile.write_text(config + '\n[[lean_lib]]\nname = "OMAStatements"\nglobs = ["OMAStatements.+"]\nleanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n')


def prepare():
    sha = os.environ['GITHUB_SHA']
    require(os.environ['GITHUB_REF'] == 'refs/heads/research/math-fleet/w28', 'wrong branch')
    require(git(EVIDENCE, 'rev-parse', 'HEAD') == sha, 'wrong evidence checkout')
    require(git(CHECKER, 'rev-parse', 'HEAD') == UPSTREAM and git(FC, 'rev-parse', 'HEAD') == FORMAL, 'wrong checkout')
    for path, expected in [('tools/check.sh', CHECK_SH), ('tools/lint.py', LINT_PY)]:
        require(git(CHECKER, 'hash-object', path) == expected, 'checker file mismatch')
    cat = json.loads((CHECKER / 'data/catalog.json').read_bytes())
    require(cat['meta']['upstreamCommit'] == FORMAL, 'wrong catalog pin')
    require(git(CHECKER, 'rev-parse', 'HEAD:' + STATEMENT) == STATEMENT_BLOB, 'wrong registered statement')
    require((FC / 'lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.33.1', 'wrong Lean version pin')
    request_bytes, request_oid = git_blob(EVIDENCE, sha, REQUEST, 16384)
    req = read_checks(request_bytes)[SLOT]
    raw, src = candidate(req['source'], req['sha256'], sha)
    statement = CHECKER / STATEMENT
    require(git(CHECKER, 'hash-object', STATEMENT) == STATEMENT_BLOB, 'registered source changed')
    manifest_raw = (FC / 'lake-manifest.json').read_bytes()
    manifest = json.loads(manifest_raw)
    require([p['rev'] for p in manifest['packages'] if p['name'] == 'mathlib'] == [MATHLIB], 'wrong Mathlib pin')
    record(started=now(), status='prepared', mode=req['mode'], request=req, request_blob=request_oid,
           request_sha256=digest(request_bytes), source=src, evidence_head=sha, driver_sha256=digest(Path(__file__).read_bytes()),
           run_id=os.environ['GITHUB_RUN_ID'], run_attempt=os.environ['GITHUB_RUN_ATTEMPT'],
           upstream=UPSTREAM, formal=FORMAL, mathlib=MATHLIB, compiler=COMPILER, compiler_archive_sha256=ARCHIVE,
           checker_blob=CHECK_SH, lint_blob=LINT_PY, manifest_sha256=digest(manifest_raw), target_file=STATEMENT, target_sha256=digest(statement.read_bytes()), slot=SLOT)
    INPUTS.mkdir()
    if req['mode'] == 'root':
        record(candidate_head=stage_root(raw, src['blob']), candidate_parent=UPSTREAM, changed_paths=[PROOF])
        with (RESULTS / 'lint.json').open('wb') as out:
            lint = subprocess.run(['python3', '-I', 'tools/lint.py', PROOF, 'data/catalog.json'], cwd=CHECKER, stdout=out)
        record(lint_exit=lint.returncode, lint_sha256=digest((RESULTS / 'lint.json').read_bytes()))
        if lint.returncode:
            ret = subprocess.run(['bash', 'tools/check.sh', PROOF, str(RESULTS / 'verdict.json')], cwd=CHECKER)
            record(status='official_lint_rejection', check_exit=ret.returncode)
            raise SystemExit(1)
    else:
        goal, info = candidate(req['goal'], req['goal_sha256'], sha)
        record(goal=info)
        (INPUTS / 'W28Candidate.lean').write_bytes(raw)
        (INPUTS / 'W28Goal.lean').write_bytes(goal)


def root_identity(verdict, lint):
    fields = ('file', 'problem', 'type', 'polarity', 'theorem', 'target', 'imports')
    require(all(isinstance(lint.get(key), str) and lint[key] == verdict.get(key) for key in fields), 'wrong official identity')
    require(lint['file'] == PROOF and lint['problem'] == TARGET and lint['type'] == 'proof' and lint['imports'] == MODULE
            and lint['target'] == 'type_of% @' + TARGET_DECL, 'not the complete registered root')
    require((lint['polarity'], lint['theorem']) in {('proof','OMA.solution'), ('disproof','OMA.disproof')}, 'wrong polarity')
    require(lint.get('ok') is True and verdict.get('ok') is True and verdict.get('verdict') == 'accepted'
            and not verdict.get('errors') and verdict.get('reason') == 'kernel accepted; axioms within propext, Classical.choice, Quot.sound', 'official checker rejected root')


def sandbox_path(compiler, path):
    # The host checkout and toolchain remain outside the namespace. Flat destinations
    # avoid re-creating private, root-owned ancestors of /home/runner/work/….
    path = Path(path)
    for source, destination in [(compiler, '/tc'), (FC, '/fc'), (CHECKER, '/checker'), (INPUTS, '/src'),
                                (RESULTS, '/results'), (GOAL_BUILD, '/goal'),
                                (PROBE_OUTPUT, '/probe-output')]:
        if path.is_relative_to(source):
            return str(Path(destination) / path.relative_to(source))
    raise ValueError('unmapped runner path: ' + str(path))


def sandbox(compiler, mounts, cwd, command, env=None):
    result = ['sudo', '-n', 'bwrap', '--unshare-net', '--unshare-pid', '--unshare-ipc', '--unshare-uts',
              '--die-with-parent', '--new-session', '--clearenv', '--cap-add', 'CAP_SETUID', '--cap-add', 'CAP_SETGID', '--cap-add', 'CAP_SETPCAP']
    bindings = [(False, compiler, '/tc')]
    bindings.extend((writable, path, sandbox_path(compiler, path)) for writable, path in mounts)
    # Make only empty namespace ancestors here, before binding anything from the host.
    # File-only mounts such as /goal/W28Goal.olean need an explicitly traversable parent.
    parents = {Path('/etc')}
    for _, _, destination in bindings:
        parents.update(p for p in Path(destination).parents if str(p) != '/')
    for parent in sorted(parents, key=lambda p: (len(p.parts), str(p))):
        result += ['--dir', str(parent), '--chmod', '0755', str(parent)]
    for path in ['/usr', '/bin', '/lib', '/lib64', '/etc/alternatives']:
        result += ['--ro-bind', path, path]
    result += ['--proc', '/proc', '--dev', '/dev', '--tmpfs', '/tmp', '--chmod', '1777', '/tmp']
    for writable, source, destination in bindings:
        result += ['--bind' if writable else '--ro-bind', str(source), destination]
    for key, value in {'PATH': '/tc/bin:/usr/bin:/bin', 'HOME': '/tmp', 'LANG': 'C.UTF-8', **(env or {})}.items():
        if key == 'LEAN_PATH':
            value = ':'.join(sandbox_path(compiler, p) for p in value.split(':') if p)
        elif key == 'OMA_FC':
            value = sandbox_path(compiler, value)
        result += ['--setenv', key, value]
    args = [sandbox_path(compiler, a) if str(a).startswith(str(BASE) + '/') or str(a).startswith(str(compiler) + '/')
            else str(a) for a in command]
    return result + ['--chdir', sandbox_path(compiler, cwd), '--', 'setpriv', '--reuid', str(os.getuid()), '--regid', str(os.getgid()),
                     '--clear-groups', '--no-new-privs', '--bounding-set=-all', '--inh-caps=-all', '--ambient-caps=-all',
                     '--', '/usr/bin/env', 'LD_LIBRARY_PATH=/tc/lib/lean:/tc/lib', 'LEAN_SYSROOT=/tc', *args]


def run_logged(command, name, seconds):
    record(**{name + '_command': [str(arg) for arg in command], name + '_timeout_seconds': seconds})
    with (RESULTS / (name + '.log')).open('wb') as log:
        ret = subprocess.run(command, stdout=log, stderr=subprocess.STDOUT, timeout=seconds)
    raw = (RESULTS / (name + '.log')).read_bytes()
    record(**{name + '_exit': ret.returncode, name + '_log_sha256': digest(raw)})
    if ret.returncode:
        print(name + ' diagnostic tail ' + json.dumps(raw[-10000:].decode('utf-8', errors='replace')), flush=True)
    return ret.returncode


def official(compiler, receipt):
    require(git(CHECKER, 'rev-parse', 'HEAD') == receipt['candidate_head'] and digest((CHECKER / PROOF).read_bytes()) == receipt['source']['sha256'], 'root changed')
    out = RESULTS / 'verdict.json'
    out.touch(exist_ok=False)
    mounts = [(False, CHECKER), (True, FC)]
    protected = [FC / '.git', FC / '.lake/packages', FC / 'lean-toolchain', FC / 'lake-manifest.json', *sorted(FC.glob('FormalConjectures*'))]
    mounts.extend((False, p) for p in protected)
    mounts.append((True, out))
    cmd = sandbox(compiler, mounts, CHECKER, ['bash', 'tools/check.sh', PROOF, str(out)], {'OMA_FC': str(FC)})
    rc = run_logged(cmd, 'check', 3300)
    record(verdict_sha256=digest(out.read_bytes()))
    require(rc == 0, 'official check failed; see verdict and log')
    lint = (RESULTS / 'lint.json').read_bytes()
    require(digest(lint) == receipt['lint_sha256'], 'lint changed')
    root_identity(json.loads(out.read_bytes()), json.loads(lint))
    require(digest((CHECKER / PROOF).read_bytes()) == receipt['source']['sha256'], 'root changed while checking')
    record(status='official_root_accepted', completed=now())


def axiom_audit(log, name, marker, filename, marker_line):
    rows = []
    for line in log.decode().splitlines():
        try:
            m = json.loads(line)
        except ValueError:
            continue
        require(not isinstance(m, dict) or m.get('severity') != 'error', 'Lean reported an error')
        if isinstance(m, dict) and m.get('fileName') == filename and m.get('severity') == 'information' and not m.get('caption') and m.get('pos', {}).get('column') == 0:
            rows.append((m['pos']['line'], m.get('data', '').rstrip()))
    require(sum(r == (marker_line, marker) for r in rows) == 1, 'invalid audit marker')
    i = rows.index((marker_line, marker))
    lines = [value for line, value in rows[i+1:] if line == marker_line + 1]
    require(len(lines) == 1, 'missing or ambiguous lemma axiom report')
    if lines[0] == f"'{name}' does not depend on any axioms":
        return []
    m = re.fullmatch(re.escape("'" + name + "' depends on axioms: [") + r'([^\]]*)\]', lines[0], re.S)
    require(m, 'wrong lemma axiom report')
    axioms = [s.strip() for s in m[1].split(',')]
    require(set(axioms) <= {'propext', 'Classical.choice', 'Quot.sound'}, 'lemma uses disallowed axioms')
    return axioms


def lemma(compiler, receipt):
    require(digest((INPUTS / 'W28Candidate.lean').read_bytes()) == receipt['source']['sha256'] and digest((INPUTS / 'W28Goal.lean').read_bytes()) == receipt['goal']['sha256'], 'lemma inputs changed')
    declaration = receipt['request']['declaration']
    marker = 'W28_AUDIT_' + secrets.token_hex(16)
    candidate_bytes = (INPUTS / 'W28Candidate.lean').read_bytes()
    raw = candidate_bytes.decode('utf-8')
    # These are ordinary Lean submission files with import headers. A `module` preamble
    # is not needed and would no longer be first after inserting the trusted goal import.
    prefix = 'import W28Goal\n'
    levels = [f'w28AuditLevel{i}' for i in range(receipt['request'].get('universe_count', 0))]
    level_cmd = 'universe ' + ' '.join(levels) + '\n' if levels else ''
    level_args = '.{' + ', '.join(levels) + '}' if levels else ''
    guarded = prefix + raw + '\n' + level_cmd + f'example : _root_.W28Expected{level_args} := @_root_.{declaration}\n'
    marker_line = guarded.count('\n') + 1
    guarded += f'#print "{marker}"\n#print axioms _root_.{declaration}\n'
    (INPUTS / 'W28Audit.lean').write_bytes(guarded.encode())
    record(guarded_source_sha256=digest(guarded.encode()), audited_declaration=declaration, marker_line=marker_line)
    # The trusted Lake context may return paths relative to the formal project.
    path = subprocess.check_output([str(compiler / 'bin/lake'), 'env', 'printenv', 'LEAN_PATH'], cwd=FC, text=True).strip()
    dependencies = ':'.join(str((FC / item).resolve()) for item in path.split(':') if item)
    mounts = [(False, FC), (False, INPUTS)]
    original = sandbox(compiler, mounts, INPUTS, ['lean', 'W28Candidate.lean'], {'LEAN_PATH': dependencies})
    require(run_logged(original, 'standalone_source', 1800) == 0, 'unmodified lemma source did not compile')
    output = GOAL_BUILD
    output.mkdir()
    goal = sandbox(compiler, mounts + [(True, output)], INPUTS,
                   ['lean', '--root=.', '-o', str(output / 'W28Goal.olean'), 'W28Goal.lean'], {'LEAN_PATH': dependencies})
    require(run_logged(goal, 'expected_type', 1800) == 0, 'expected proposition did not compile')
    artifacts = []
    for suffix in ('.olean', '.olean.private', '.olean.server', '.ir'):
        artifact = output / ('W28Goal' + suffix)
        if artifact.exists():
            require(artifact.is_file() and not artifact.is_symlink() and artifact.stat().st_nlink == 1, 'invalid goal artifact')
            artifacts.append((False, artifact))
    require(artifacts and artifacts[0][1].suffix == '.olean', 'missing expected proposition module')
    # Mount only the generated goal module files. The candidate is elaborated from bytes
    # with the appended guard and audit, and cannot change the goal or dependencies.
    cmd = sandbox(compiler, mounts + artifacts, INPUTS, ['lean', '--json', 'W28Audit.lean'],
                  {'LEAN_PATH': str(output) + ':' + dependencies})
    require(run_logged(cmd, 'lemma_audit', 1800) == 0, 'lemma failed to compile with its independent type guard')
    axioms = axiom_audit((RESULTS / 'lemma_audit.log').read_bytes(), declaration, marker, 'W28Audit.lean', marker_line)
    require(digest((INPUTS / 'W28Candidate.lean').read_bytes()) == receipt['source']['sha256'] and digest((INPUTS / 'W28Goal.lean').read_bytes()) == receipt['goal']['sha256'], 'source changed while checking')
    record(status='standalone_lemma_checked', completed=now(), axioms=axioms, official_root_verdict=None)


def preflight():
    receipt = json.loads(RECEIPT.read_bytes())
    compiler = Path(os.environ['RUNNER_TEMP']) / 'lean-4.33.1-linux'
    output = PROBE_OUTPUT
    output.mkdir()
    probe_src = INPUTS / 'W28LoaderProbe.lean'
    probe_src.write_text('import Std\ntheorem w28LoaderCheck (n : Nat) : n + 0 = n := Nat.add_zero n\n')
    source = CHECKER / PROOF if receipt['mode'] == 'root' else INPUTS / 'W28Candidate.lean'
    mounts = [(False, INPUTS), (False, CHECKER), (True, output)]
    # This trusted probe runs only after validation of a real request. It does not execute
    # the candidate and cannot produce a mathematical result for that candidate.
    script = """set -eu
id
namei -l /tc/bin/lean "$1" /probe-output
findmnt -n -o TARGET,OPTIONS -T /tc/bin/lean
stat -c '%a %u:%g %n' /tc /tc/bin /tc/bin/lean /tc/lib/lean/libInit_shared.so
printf '%s  %s\\n' "$2" "$1" | sha256sum -c -
test ! -w "$1"
test ! -w /src
test ! -w /tc/bin/lean
[ ! -e /results/receipt.json ]
/tc/bin/lean --version
/tc/bin/lean --root=. -o /probe-output/W28LoaderProbe.olean W28LoaderProbe.lean
test -s /probe-output/W28LoaderProbe.olean
"""
    cmd = sandbox(compiler, mounts, INPUTS, ['/bin/sh', '-c', script, 'w28-preflight', str(source), receipt['source']['sha256']])
    require(run_logged(cmd, 'sandbox_preflight', 120) == 0, 'isolated compiler, mounts or Std probe failed before cache restore')
    require(COMPILER in (RESULTS / 'sandbox_preflight.log').read_text(), 'isolated compiler version mismatch')
    record(sandbox_preflight_probe_sha256=digest(probe_src.read_bytes()),
           sandbox_probe_olean_sha256=digest((output / 'W28LoaderProbe.olean').read_bytes()))


def check():
    receipt = json.loads(RECEIPT.read_bytes())
    compiler = Path(os.environ['RUNNER_TEMP']) / 'lean-4.33.1-linux'
    require(COMPILER in subprocess.check_output([compiler / 'bin/lean','--version'], text=True), 'wrong compiler')
    manifest = (FC / 'lake-manifest.json').read_bytes()
    require(digest(manifest) == receipt['manifest_sha256'] and digest((CHECKER / receipt['target_file']).read_bytes()) == receipt['target_sha256'], 'pinned sources changed during setup')
    for p in json.loads(manifest)['packages']:
        require(git(FC / '.lake/packages' / p['name'], 'rev-parse', 'HEAD') == p['rev'], 'package revision mismatch: ' + p['name'])
    require(receipt.get('sandbox_preflight_exit') == 0, 'missing early sandbox acceptance')
    (official if receipt['mode'] == 'root' else lemma)(compiler, receipt)


if __name__ == '__main__':
    operation = sys.argv[1]
    try:
        {'slots': slots, 'stage': stage, 'prepare': prepare, 'preflight': preflight, 'check': check}[operation]()
    except Exception as exc:
        record(status='verification_failed', failed_operation=operation, error=str(exc), finished=now())
        raise
