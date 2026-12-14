#!/usr/bin/env python3
"""Rebuild and independently replay one frozen E1052 numeric row.

Session: sess-20261214-0600-3beb.
Run in an isolated Linux worker. This verifier never changes the source checkout.
Each Lean process is limited to 300 seconds and 3500 MiB of process-tree RSS.
No failed stage is retried. PASS requires every gate, including the fresh root,
the full imported project-module closure, and the exact original contracts.
"""
from pathlib import Path
import argparse
import base64
import datetime
import fcntl
import hashlib
import json
import os
import re
import signal
import subprocess
import sys
import time
import traceback

SESSION = 'sess-20261214-0600-3beb'
PREFIX = Path('verification/erdos1052/session-3beb/rows690-695-697')
ARCHIVE_SHA = '890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235'
ARCHIVE_BYTES = 570405234
LEAN_COMMIT = '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
TOOL_SHAS = {
    'lean': 'e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550',
    'leanchecker': '84bc3e7cd6efa5bfecd1e7c37571fed9428fb2b3e16da0ddf62f2163573486d0',
}
FOUNDATION = {
    'PureNumericDefault': (
        'lemmas/E1052H3Ced9/remaining/PureNumericDefault.lean',
        'a79cd8ce002cbd6c952e536a0fa31ebb0be92ad586ae40a4ac2811f1bc4e3e1c'),
    'lemmas.H3ResidualF2f3.Composition': (
        'lemmas/H3ResidualF2f3/Composition.lean',
        'ce3b02f31ab334518261f09366ea86b3ce5b3bce84240d26e186d4603868739b'),
    'lemmas.H3SegmentedF2f3.Adapter': (
        'lemmas/H3SegmentedF2f3/Adapter.lean',
        '3b7b42499731c54f0c8129218c6cae99e75accc320ec052b31f1465f3d4cad4f'),
}
ROWS = {
    690: (7417, 161,
          '67e7b5a76a08766b0eba0f7145e0756b907b6b2ea843f1b5d74d989b532034bf',
          '51d33f3e3cb52253517150d7bc9935f37eeabf56'),
    695: (10453, 269,
          '9ec53f62a67a3e8464bbe0287666cf0b0017bda5525df019bf2be19f753304b8',
          'd46712fa6aa6345e84f4e9d4f41115d63469bfe7'),
    697: (12689, 359,
          '503c809faaceefac90993fd6ff8ad710cbb56268f410b095f2388bba777018af',
          'c54f739662b7eb131a622e5a7ef395c879bff5cc'),
}
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
TIMEOUT_SECONDS = 300
RSS_LIMIT_KIB = 3500 * 1024

class GateFailure(RuntimeError):
    pass

def require(condition, message):
    if not condition:
        raise GateFailure(message)

def audited_row(audit, row):
    """Validate the pinned batch shape before using its variable segment count."""
    require(isinstance(audit, dict) and isinstance(audit.get('rows'), list),
            'Audit must contain a rows list')
    entries = audit['rows']
    require(len(entries) == len(ROWS) and all(isinstance(item, dict) for item in entries)
            and {item.get('packet') for item in entries} == set(ROWS),
            'Audit rows must be exactly the three claimed packet IDs')
    reviewed = next(item for item in entries if item.get('packet') == row)
    base, index, original_sha, original_blob = ROWS[row]
    require(reviewed.get('base') == base and reviewed.get('mode') == 'ordinary'
            and reviewed.get('original_index') == index, 'Original row identity mismatch')
    original = reviewed.get('original_source')
    require(isinstance(original, dict)
            and original.get('path') == f'lemmas/E1052H3Ced9/remaining/CellOrdinary{base}.lean'
            and original.get('sha256') == original_sha
            and original.get('blob_sha1') == original_blob
            and isinstance(original.get('commit'), str)
            and re.fullmatch(r'[0-9a-f]{40}', original['commit']) is not None,
            'Original source metadata does not match static immutable pins')
    signatures = reviewed.get('exact_textual_signature_match')
    require(isinstance(signatures, dict)
            and set(signatures) == {'position', 'accepted', 'closed'}
            and all(value is True for value in signatures.values()),
            'All three exact original signatures must be explicitly reviewed')
    count = reviewed.get('segments')
    require(type(count) is int and count >= 0, 'Segment count must be a nonnegative integer')
    require(type(reviewed.get('cursor_count')) is int
            and reviewed['cursor_count'] == count + 1, 'Cursor count must be segment count plus one')
    sources = reviewed.get('generated_files')
    require(isinstance(sources, list) and all(isinstance(item, dict) for item in sources),
            'Generated files must be a complete source manifest')
    prefix = f'lemmas/E1052Session3beb/Row{row}/'
    expected = {prefix + name + '.lean' for name in ['Data', 'Initial', 'Assembly']}
    expected |= {prefix + f'Segment{i:03}.lean' for i in range(count)}
    all_paths = [item.get('path') for item in sources]
    require(all(isinstance(path, str) for path in all_paths)
            and len(all_paths) == len(set(all_paths)), 'Generated file paths must be unique strings')
    optional_contract = str(PREFIX / f'row{row}/Contracts.lean')
    paths = [path for path in all_paths if path != optional_contract]
    require(set(paths) == expected and len(paths) == count + 3,
            'Generated sources must contain every contiguous segment and the three assembly modules')
    guard = reviewed.get('explicit_guard')
    require(isinstance(guard, dict)
            and guard.get('path') == str(PREFIX / f'foundation/Row{row}ExplicitContracts3beb.lean')
            and type(guard.get('bytes')) is int and guard['bytes'] > 0
            and isinstance(guard.get('sha256'), str)
            and re.fullmatch(r'[0-9a-f]{64}', guard['sha256']) is not None,
            'Explicit contract guard is not fully bound inside the owned batch')
    return reviewed, count

def now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()

def sha256(path):
    h = hashlib.sha256()
    with Path(path).open('rb') as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b''):
            h.update(chunk)
    return h.hexdigest()

def blob_sha1(path):
    data = Path(path).read_bytes()
    return hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()

def write_json(path, data, *, exclusive=False):
    text = json.dumps(data, indent=2, sort_keys=True) + '\n'
    if exclusive:
        with Path(path).open('x') as stream:
            stream.write(text)
    else:
        temp = Path(str(path) + '.tmp')
        temp.write_text(text)
        temp.replace(path)

def file_binding(path):
    path = Path(path)
    return {'bytes': path.stat().st_size, 'sha256': sha256(path)}

def project_objects(build):
    return {str(p.relative_to(build)): file_binding(p)
            for p in sorted(build.rglob('*'))
            if p.is_file() and '.olean' in p.name}

def sdk_objects(sdk):
    result = {}
    for path in sorted(sdk.rglob('*')):
        if not path.is_file():
            continue
        name = path.name
        rel = path.relative_to(sdk)
        if (name.endswith(('.olean', '.olean.server', '.olean.private'))
                or '.so' in name or rel.parts[0] == 'bin'):
            result[str(rel)] = file_binding(path)
    require(any(name.endswith('.olean') for name in result), 'SDK has no object library')
    return result

def imports_of(source):
    """Read static import commands after removing nested Lean comments and strings."""
    text = Path(source).read_text()
    result = []
    stripped = []
    i, depth, quoted = 0, 0, False
    while i < len(text):
        char = text[i]
        pair = text[i:i+2]
        if depth:
            if pair == '/-':
                depth += 1
                stripped.extend('  ')
                i += 2
            elif pair == '-/':
                depth -= 1
                stripped.extend('  ')
                i += 2
            else:
                stripped.append('\n' if char == '\n' else ' ')
                i += 1
        elif quoted:
            if char == '\\' and i + 1 < len(text):
                stripped.extend('  ')
                i += 2
            else:
                if char == '"':
                    quoted = False
                stripped.append('\n' if char == '\n' else ' ')
                i += 1
        elif pair == '/-':
            depth = 1
            stripped.extend('  ')
            i += 2
        elif pair == '--':
            while i < len(text) and text[i] != '\n':
                stripped.append(' ')
                i += 1
        elif char == '"':
            quoted = True
            stripped.append(' ')
            i += 1
        else:
            stripped.append(char)
            i += 1
    require(depth == 0 and not quoted, 'Unclosed comment/string in ' + str(source))
    for line in ''.join(stripped).splitlines():
        if re.match(r'^\s*(?:public\s+)?import\b', line):
            match = re.fullmatch(r'\s*(?:public\s+)?import\s+([\w.]+(?:\s+[\w.]+)*)\s*', line)
            require(match is not None, 'Unsupported import syntax: ' + line)
            result.extend(match.group(1).split())
    return result

def process_rss(pid):
    try:
        lines = Path('/proc', str(pid), 'status').read_text().splitlines()
        return next(int(line.split()[1]) for line in lines if line.startswith('VmRSS:'))
    except (FileNotFoundError, ProcessLookupError, StopIteration):
        return 0

def process_tree_rss(pid):
    visited = set()
    todo = [pid]
    total = 0
    while todo:
        current = todo.pop()
        if current in visited:
            continue
        visited.add(current)
        total += process_rss(current)
        try:
            for task in Path('/proc', str(current), 'task').iterdir():
                children = (task / 'children').read_text().split()
                todo.extend(int(child) for child in children)
        except (FileNotFoundError, ProcessLookupError):
            pass
    return total

class Verifier:
    def __init__(self, args):
        self.args = args
        self.source = Path(args.source_checkout).resolve()
        self.sdk = Path(args.sdk).resolve()
        self.output = Path(args.output).resolve()
        self.output.mkdir(parents=True, exist_ok=False)
        self.build = self.output / 'build'
        self.build.mkdir()
        (self.output / 'stages').mkdir()
        self.inputs = {}
        self.sealed = {}
        self.report = {
            'session_id': SESSION, 'row': args.row, 'source_commit': args.source_commit,
            'started_at': now(), 'status': 'INCOMPLETE', 'stages': [],
            'limits': {'seconds_per_process': TIMEOUT_SECONDS, 'rss_limit_mib': 3500,
                       'threads': 1, 'rss_scope': 'actual process and descendants'},
            'artifact_interpretation': 'Execution reports do not claim independent retrieval or verification of a GitHub artifact ZIP.',
        }
        self.save()

    def save(self):
        write_json(self.output / 'final-result.json', self.report)

    def bind(self, relative, expected_sha):
        path = self.source / relative
        require(path.is_file(), 'Missing input ' + str(relative))
        require(sha256(path) == expected_sha, 'Input SHA mismatch: ' + str(relative))
        snapshot = self.output / 'source-snapshot' / relative
        snapshot.parent.mkdir(parents=True, exist_ok=True)
        with snapshot.open('xb') as stream:
            stream.write(path.read_bytes())
        require(sha256(snapshot) == expected_sha and sha256(path) == expected_sha,
                'Input snapshot changed: ' + str(relative))
        self.inputs[str(relative)] = dict(
            file_binding(path), git_blob_sha1=blob_sha1(path),
            snapshot_path=str(snapshot.relative_to(self.output)),
            snapshot_sha256=sha256(snapshot))
        return path

    def check_sealed(self):
        require(project_objects(self.build) == self.sealed,
                'Generated module tree has changed or contains an unbound object/sidecar')

    def seal(self, module):
        self.check_sealed_except(module)
        path = self.build.joinpath(*module.split('.')).with_suffix('.olean')
        require(path.is_file(), 'Compiler did not produce object for ' + module)
        for ending in ['.server', '.private']:
            require(not Path(str(path) + ending).exists(), 'Unbound project sidecar: ' + str(path) + ending)
        self.sealed[str(path.relative_to(self.build))] = file_binding(path)
        self.check_sealed()
        write_json(self.output / 'generated-objects.json', self.sealed)

    def check_sealed_except(self, new_module):
        path = self.build.joinpath(*new_module.split('.')).with_suffix('.olean')
        current = project_objects(self.build)
        current.pop(str(path.relative_to(self.build)), None)
        require(current == self.sealed, 'Previously sealed object changed during compilation')

    def stage(self, label, argv, cwd, *, clean_stdout=False):
        self.check_sealed()
        prefix = self.output / 'stages' / label
        reservation = {'command': argv, 'cwd': str(cwd), 'reserved_at': now()}
        write_json(Path(str(prefix) + '.reservation.json'), reservation, exclusive=True)
        stdout_path = Path(str(prefix) + '.stdout.log')
        stderr_path = Path(str(prefix) + '.stderr.log')
        env = os.environ.copy()
        for key in ['LEAN_PATH', 'LEAN_SRC_PATH', 'LEAN_SYSROOT', 'LEAN_OPTS', 'LEAN_THREADS']:
            env.pop(key, None)
        env['PATH'] = str(self.sdk / 'bin') + os.pathsep + env.get('PATH', '')
        env['LEAN_PATH'] = str(self.build)
        env['LEAN_NUM_THREADS'] = '1'
        env['TMPDIR'] = str(self.output)
        peak, tree_peak, stopped_by = 0, 0, None
        with (self.output / 'process.lock').open('a') as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            started_at, start = now(), time.monotonic()
            with stdout_path.open('xb') as out, stderr_path.open('xb') as err:
                process, monitor_error = None, None
                try:
                    process = subprocess.Popen(argv, cwd=cwd, env=env, stdout=out,
                                               stderr=err, start_new_session=True)
                    while process.poll() is None:
                        peak = max(peak, process_rss(process.pid))
                        tree_peak = max(tree_peak, process_tree_rss(process.pid))
                        if tree_peak > RSS_LIMIT_KIB:
                            stopped_by = 'rss_ceiling'
                        elif time.monotonic() - start > TIMEOUT_SECONDS:
                            stopped_by = 'timeout'
                        if stopped_by:
                            break
                        time.sleep(0.1)
                except BaseException as error:
                    monitor_error = type(error).__name__ + ': ' + str(error)
                    stopped_by = 'launch_error' if process is None else 'watchdog_exception'
                finally:
                    if process is not None and process.poll() is None:
                        try:
                            os.killpg(process.pid, signal.SIGTERM)
                        except ProcessLookupError:
                            pass
                        try:
                            process.wait(timeout=5)
                        except subprocess.TimeoutExpired:
                            try:
                                os.killpg(process.pid, signal.SIGKILL)
                            except ProcessLookupError:
                                pass
                            process.wait()
            record = {
                'stage': label, 'command': argv, 'cwd': str(cwd), 'started_at': started_at,
                'elapsed_seconds': round(time.monotonic() - start, 3),
                'exit_code': process.returncode if process is not None else None,
                'stopped_by': stopped_by, 'monitor_error': monitor_error,
                'max_sampled_process_rss_kib': peak,
                'max_sampled_process_tree_rss_kib': tree_peak,
                'timeout_seconds': TIMEOUT_SECONDS, 'rss_limit_mib': 3500,
                'lean_path': str(self.build),
                'stdout': dict(file_binding(stdout_path), path=str(stdout_path.relative_to(self.output))),
                'stderr': dict(file_binding(stderr_path), path=str(stderr_path.relative_to(self.output))),
            }
            write_json(Path(str(prefix) + '.receipt.json'), record, exclusive=True)
        self.report['stages'].append(record)
        self.save()
        print('E1052_STAGE ' + json.dumps(record, sort_keys=True), flush=True)
        require(record['exit_code'] == 0 and record['stopped_by'] is None,
                'Stage did not succeed: ' + label)
        require(record['stderr']['bytes'] == 0, 'Nonempty stderr: ' + label)
        if clean_stdout:
            require(record['stdout']['bytes'] == 0, 'Unexpected compile diagnostics: ' + label)
        return record

    def compile(self, module, source, cwd, label, *, diagnostics=False):
        target = self.build.joinpath(*module.split('.')).with_suffix('.olean')
        target.parent.mkdir(parents=True, exist_ok=True)
        command = [str(self.sdk / 'bin/lean'), '-j1', '-M3500',
                   '-DwarningAsError=true', '-o', str(target), str(source)]
        result = self.stage(label, command, cwd, clean_stdout=not diagnostics)
        self.seal(module)
        return result

    def replay(self, module, label, *, fresh=False):
        command = [str(self.sdk / 'bin/leanchecker')]
        if fresh:
            command.append('--fresh')
        command.extend(['-v', module])
        result = self.stage(label, command, self.build)
        self.check_sealed()
        return result

    def execute(self):
        args = self.args
        require(sys.platform.startswith('linux'), 'Linux /proc resource accounting is required')
        require(re.fullmatch(r'[0-9a-f]{40}', args.source_commit) is not None,
                '--source-commit must be an immutable 40-character commit SHA')
        head = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=self.source,
                                       text=True, timeout=30).strip()
        require(head == args.source_commit, 'Source checkout HEAD does not match requested commit')
        verifier_snapshot = self.output / 'verifier-source.py'
        with verifier_snapshot.open('xb') as stream:
            stream.write(Path(__file__).read_bytes())
        require(file_binding(verifier_snapshot) == file_binding(__file__), 'Verifier snapshot changed')
        self.report['verifier_source'] = dict(
            file_binding(__file__), path=str(Path(__file__).resolve()),
            snapshot_path='verifier-source.py', git_blob_sha1=blob_sha1(__file__))
        archive = Path(args.sdk_archive).resolve()
        require(archive.stat().st_size == ARCHIVE_BYTES, 'Unexpected Lean archive size')
        require(sha256(archive) == ARCHIVE_SHA, 'Official Lean archive SHA mismatch')
        for tool, expected in TOOL_SHAS.items():
            require(sha256(self.sdk / 'bin' / tool) == expected, 'Pinned binary mismatch: ' + tool)
        version = self.stage('00-toolchain-version', [str(self.sdk / 'bin/lean'), '--version'], self.build)
        version_text = (self.output / version['stdout']['path']).read_text().strip()
        require('version 4.33.1,' in version_text and LEAN_COMMIT in version_text,
                'Lean version/commit mismatch')
        self.report['toolchain'] = {'version': version_text, 'archive_sha256': ARCHIVE_SHA,
                                    'archive_bytes': ARCHIVE_BYTES, 'binary_sha256': TOOL_SHAS}
        sdk_before = sdk_objects(self.sdk)
        write_json(self.output / 'sdk-objects.json', sdk_before, exclusive=True)
        self.report['sdk_inventory'] = dict(file_binding(self.output / 'sdk-objects.json'),
                                            object_count=len(sdk_before), path='sdk-objects.json')
        require(re.fullmatch(r'[0-9a-f]{64}', args.audit_sha256) is not None,
                '--audit-sha256 must be the immutable lowercase SHA256 from the pinned request')
        audit_path = self.bind(PREFIX / 'foundation/construction-audit.json', args.audit_sha256)
        audit = json.loads(audit_path.read_text())
        reviewed, segment_count = audited_row(audit, args.row)
        base, original_index, original_sha, original_blob = ROWS[args.row]
        guard_sha = reviewed['explicit_guard']['sha256']
        self.report['audit_sha256'] = args.audit_sha256
        self.report['expected_counts'] = {
            'segments': segment_count, 'cursors': segment_count + 1,
            'row_proof_modules': segment_count + 3,
            'project_modules': segment_count + 6,
            'sealed_modules': segment_count + 7,
            'strict_compilations': segment_count + 7,
            'kernel_replays': segment_count + 7,
            'actual_commands': 2 * segment_count + 15,
            'bound_inputs': segment_count + 9,
        }
        original_path = Path('lemmas/E1052H3Ced9/remaining') / f'CellOrdinary{base}.lean'
        original = self.bind(original_path, original_sha)
        require(blob_sha1(original) == original_blob, 'Original contract Git blob mismatch')
        require(reviewed['original_source']['sha256'] == original_sha,
                'Construction review references a different original contract')
        require(all(reviewed['exact_textual_signature_match'].values()),
                'Construction review does not assert every exact source signature')
        modules = {}
        for module, (path, expected) in FOUNDATION.items():
            modules[module] = self.bind(Path(path), expected)
        row_prefix = f'lemmas/E1052Session3beb/Row{args.row}/'
        expected_names = {'Data', 'Initial', 'Assembly'} | {f'Segment{i:03}' for i in range(segment_count)}
        row_files = [item for item in reviewed['generated_files']
                     if not item['path'].endswith('/Contracts.lean')]
        require({Path(item['path']).stem for item in row_files} == expected_names
                and len(row_files) == segment_count + 3, 'Unexpected row-module set')
        for item in row_files:
            require(item['path'].startswith(row_prefix), 'Unexpected row source location')
            module = item['path'][:-5].replace('/', '.')
            modules[module] = self.bind(Path(item['path']), item['sha256'])
        guard_path = PREFIX / f'foundation/Row{args.row}ExplicitContracts3beb.lean'
        guard = self.bind(guard_path, guard_sha)
        require(guard.stat().st_size == reviewed['explicit_guard']['bytes'],
                'Explicit guard byte count does not match the pinned audit')
        graph = {name: imports_of(path) for name, path in modules.items()}
        for name, deps in graph.items():
            for dep in deps:
                if dep not in modules:
                    require(name == 'PureNumericDefault' and (dep == 'Init' or dep.startswith('Init.')),
                            'Unbound imported module: ' + name + ' -> ' + dep)
        root = f'lemmas.E1052Session3beb.Row{args.row}.Assembly'
        order, active, visited = [], set(), set()
        def visit(module):
            if module in visited:
                return
            require(module not in active, 'Cyclic project imports')
            active.add(module)
            for dep in graph[module]:
                if dep in modules:
                    visit(dep)
            active.remove(module)
            visited.add(module)
            order.append(module)
        visit(root)
        require(visited == set(modules) and len(order) == segment_count + 6,
                'Assembly import closure does not cover every required project module')
        require(order[0] == 'PureNumericDefault', 'Unexpected fresh-root order')
        require('Init' in graph['PureNumericDefault'], 'Fresh foundation does not import the whole Init root')
        require(imports_of(guard) == [root], 'Contract guard imports another module')
        write_json(self.output / 'imports.json',
                   {'graph': graph, 'project_order': order, 'implicit_core_import': 'Init',
                    'fresh_root': 'PureNumericDefault', 'contract_guard_imports': [root]},
                   exclusive=True)
        write_json(self.output / 'input-manifest.json', self.inputs, exclusive=True)
        self.report['original_contract'] = {
            'path': str(original_path), 'sha256': original_sha, 'git_blob_sha1': original_blob,
            'historical_claim_commit': reviewed['original_source']['commit'],
            'original_index': original_index, 'mode': reviewed['mode']}
        self.report['required_project_modules'] = order
        self.save()
        pure = self.build / 'PureNumericDefault.lean'
        pure.write_bytes(modules['PureNumericDefault'].read_bytes())
        require(sha256(pure) == FOUNDATION['PureNumericDefault'][1], 'Foundation copy changed')
        self.compile('PureNumericDefault', pure.name, self.build, '01-compile-fresh-root')
        self.replay('PureNumericDefault', '02-kernel-fresh-root', fresh=True)
        for index, module in enumerate(order[1:], 3):
            source_path = modules[module]
            expected_input = self.inputs[str(source_path.relative_to(self.source))]
            require(sha256(source_path) == expected_input['sha256'], 'Source changed before compile')
            self.compile(module, source_path.relative_to(self.source), self.source,
                         f'{index:02}-compile-{module.rsplit(".", 1)[-1]}')
            self.replay(module, f'{index:02}-kernel-{module.rsplit(".", 1)[-1]}')
        guard_module = f'E1052RecoveryContractsRow{args.row}'
        guard_copy = self.build / (guard_module + '.lean')
        guard_copy.write_bytes(guard.read_bytes())
        require(sha256(guard_copy) == guard_sha, 'Contract source copy changed')
        contract = self.compile(guard_module, guard_copy.name, self.build,
                                '90-explicit-contracts', diagnostics=True)
        output = (self.output / contract['stdout']['path']).read_text()
        parsed = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", output, re.MULTILINE)
        expected_theorems = [f'E1052H3Ced9.Remaining.Ordinary{base}.' + name
                             for name in ['position', 'accepted', 'closed']]
        require([name for name, _ in parsed] == expected_theorems,
                'Missing, extra, or differently named axiom report')
        axioms = {}
        for name, raw in parsed:
            constants = [re.sub(r'\.\{[^{}\n]*\}$', '', item.strip())
                         for item in raw.split(',') if item.strip()]
            require(set(constants) <= ALLOWED_AXIOMS, 'Unapproved axiom: ' + name + ': ' + raw)
            axioms[name] = {'raw_pp_all': raw, 'constants': constants}
        write_json(self.output / 'axioms.json', axioms, exclusive=True)
        self.replay(guard_module, '91-kernel-explicit-contracts')
        for relative, expected in self.inputs.items():
            require(file_binding(self.source / relative) == {
                'bytes': expected['bytes'], 'sha256': expected['sha256']},
                'Source changed after checking: ' + relative)
            require(file_binding(self.output / expected['snapshot_path']) == {
                'bytes': expected['bytes'], 'sha256': expected['sha256']},
                'Source snapshot changed after checking: ' + relative)
        require(file_binding(verifier_snapshot) == file_binding(__file__)
                and sha256(__file__) == self.report['verifier_source']['sha256'],
                'Verifier source changed during checking')
        require(subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=self.source,
                                        text=True, timeout=30).strip() == args.source_commit,
                'Source checkout HEAD changed during verification')
        self.check_sealed()
        require(sdk_objects(self.sdk) == sdk_before, 'SDK objects or runtime binaries changed')
        require(sha256(pure) == FOUNDATION['PureNumericDefault'][1]
                and sha256(guard_copy) == guard_sha, 'Copied source changed')
        require(len(self.sealed) == segment_count + 7, 'Incomplete replay object set')
        require(len(self.inputs) == segment_count + 9, 'Incomplete bound input set')
        require(len(self.report['stages']) == 2 * segment_count + 15,
                'Actual command count does not match the complete variable-size gate')
        require(all(stage['exit_code'] == 0 and stage['stopped_by'] is None
                    for stage in self.report['stages']), 'Non-success stage in final gate')
        self.report['post_check_identity_matches'] = True
        self.report['replay_coverage'] = {
            'fresh_core_and_foundation': True, 'import_closed_project_modules': segment_count + 6,
            'explicit_contract_module': True, 'total_replayed_project_modules': segment_count + 7,
            'note': 'Each dependency was checked before every importing project module. Core imports were replayed from an empty environment once.'}
        self.report['axioms'] = axioms
        self.report['evidence_files'] = {
            name: file_binding(self.output / name)
            for name in ['input-manifest.json', 'imports.json', 'sdk-objects.json',
                         'generated-objects.json', 'axioms.json']}
        self.report['status'] = 'PASS'
        self.report['finished_at'] = now()
        self.save()

    def export_text(self):
        # SDK inventory remains complete in the artifact; export its digest in final-result.
        paths = [path for path in sorted(self.output.rglob('*'))
                 if path.is_file() and self.build not in path.parents
                 and path.name != 'sdk-objects.json'
                 and (path.suffix == '.json' or path.name == 'failure-traceback.log'
                      or path.name.endswith(('.stdout.log', '.stderr.log')))]
        for path in paths:
            data = path.read_bytes()
            pieces = [data[i:i+6144] for i in range(0, len(data), 6144)] or [b'']
            for index, piece in enumerate(pieces):
                item = {'path': str(path.relative_to(self.output)), 'sha256': hashlib.sha256(data).hexdigest(),
                        'bytes': len(data), 'chunk_index': index, 'chunk_count': len(pieces),
                        'base64': base64.b64encode(piece).decode('ascii')}
                print('E1052_TEXT ' + json.dumps(item, sort_keys=True), flush=True)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source-checkout', required=True)
    parser.add_argument('--source-commit', required=True)
    parser.add_argument('--audit-sha256', required=True)
    parser.add_argument('--row', required=True, type=int, choices=sorted(ROWS))
    parser.add_argument('--sdk', required=True)
    parser.add_argument('--sdk-archive', required=True)
    parser.add_argument('--output', required=True)
    parser.add_argument('--emit-text-evidence', action='store_true')
    args = parser.parse_args()
    verifier = Verifier(args)
    def cancelled(signum, frame):
        raise InterruptedError('Runner received signal ' + str(signum))
    signal.signal(signal.SIGTERM, cancelled)
    signal.signal(signal.SIGINT, cancelled)
    try:
        verifier.execute()
    except BaseException as error:
        verifier.report['status'] = 'FAIL'
        verifier.report['finished_at'] = now()
        verifier.report['failure'] = {'type': type(error).__name__, 'message': str(error)}
        (verifier.output / 'failure-traceback.log').write_text(traceback.format_exc())
        verifier.save()
    if args.emit_text_evidence:
        verifier.export_text()
    print('E1052_RESULT ' + json.dumps(verifier.report, sort_keys=True), flush=True)
    return 0 if verifier.report['status'] == 'PASS' else 1

if __name__ == '__main__':
    raise SystemExit(main())

