#!/usr/bin/env python3
"""Authenticate archived E107 support-146 evidence; never execute Lean or the runner."""
import argparse
import ast
import base64
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import subprocess
import zipfile
import zlib

RUN = '4eca5346740dd42a7ad3c41deeeea9a2f24c42f5'
TREE = 'd6420e5deebde0a325d55e28dc6fd4abba2c8bd3'
PACKET = 'verification/e107-reduced-9538/session-a639/support/'
ZIP_SHA = '6586033917d3ce32b85c2806336a1e160bff65ed7b51433691692fbaf76905d7'
LOG_SHA = '80a73505cc2c568262818844b9b322e1e4cda1a54d8f2e830c1c8b99fdd15bfe'
CONTRACT = 'E107SupportShortA639Contract'
SUPPORT = 'E107SupportShortA639'


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def blob(raw):
    return hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()


def need(condition, description):
    if not condition:
        raise ValueError(description)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--repo', type=Path, required=True)
    p.add_argument('--archive', type=Path, default=Path(__file__).resolve().parent)
    args = p.parse_args()
    root = args.archive
    zip_raw = (root / 'artifact-original.zip').read_bytes()
    need(len(zip_raw) == 2477079 and sha(zip_raw) == ZIP_SHA, 'original artifact digest')
    log_raw = (root / 'job-original.log').read_bytes()
    need(len(log_raw) == 195714 and sha(log_raw) == LOG_SHA, 'exact decoded GitHub job log')
    provenance = json.loads((root / 'github-provenance.json').read_bytes())
    run = provenance['run']
    need(run['id'] == 48468653106 and run['head_sha'] == RUN and run['status'] == 'completed'
         and run['conclusion'] == 'success' and run['run_attempt'] == 1, 'GitHub run binding')
    need(provenance['jobs'][0]['id'] == 148887013322 and
         provenance['jobs'][0]['conclusion'] == 'success', 'GitHub job binding')
    artifact = provenance['artifacts'][0]
    need(artifact['id'] == 16364587494 and artifact['digest'] == 'sha256:' + ZIP_SHA
         and artifact['size_in_bytes'] == len(zip_raw) and
         artifact['workflow_run']['head_sha'] == RUN, 'GitHub artifact binding')
    def git(*argv):
        return subprocess.check_output(['git', '-C', str(args.repo), *argv])
    need(git('rev-parse', RUN + '^{tree}').decode().strip() == TREE, 'immutable source tree')
    tracked = {}
    for row in git('ls-tree', '-r', '--full-tree', '-z', RUN).split(b'\0'):
        if row:
            header, path = row.split(b'\t', 1)
            mode, kind, digest = header.decode().split()
            if kind == 'blob':
                tracked[path.decode()] = digest
    with zipfile.ZipFile(root / 'artifact-original.zip') as z:
        names = z.namelist()
        need(len(names) == len(set(names)) == 361, 'unique archive members')
        need(all(not PurePosixPath(n).is_absolute() and '..' not in PurePosixPath(n).parts
                 and not n.endswith('/') for n in names), 'safe archive paths')
        need(sum(i.file_size for i in z.infolist()) == 8563301, 'expanded byte count')
        sums = {}
        for line in z.read('SHA256SUMS').decode().splitlines():
            digest, name = line.split('  ', 1)
            need(name not in sums and sha(z.read(name)) == digest, 'member checksum ' + name)
            sums[name] = digest
        need(set(sums) == set(names) - {'SHA256SUMS'}, 'complete member checksum coverage')
        r = json.loads(z.read('receipt.json'))
        q = json.loads(z.read('request.json'))
        need(r['state'] == 'accepted' and r['kind'] == 'e107_support', 'accepted helper receipt')
        need(all(r[k] is False for k in ('registered_problem_solved', 'official_checker_run',
                                       'external_verifier')), 'honest research-only scope')
        need(r['source_commit'] == RUN and r['source_tree'] == TREE, 'receipt source binding')
        need(r['source_checkpoint'] == q['source_checkpoint'] ==
             '49de4585bfffd03b6520443652d4edea02e9cf0f', 'source checkpoint')
        need(r['foundation_checkpoint'] == q['foundation_checkpoint'] ==
             'ddec13d33805301c9c8eb07ee3b8b56e9f60dc1f', 'foundation checkpoint')
        need(sha(z.read('request.json')) == r['request_sha256'] and
             sha(z.read('runner.py')) == r['harness_sha256'], 'request and harness digests')
        pin_bindings = {}
        for name in ('request.json', 'runner.py'):
            value = blob(z.read(name))
            need(value == tracked[PACKET + name], 'immutable pin blob ' + name)
            pin_bindings[PACKET + name] = value
        need(blob(z.read('runner.py')) == r['harness_git_blob'], 'harness recorded Git blob')
        modules = ['ChunkCore'] + ['Block' + str(i) for i in range(49)] + [
            'Symbolic', 'Bridge', 'BoundCore', 'CopyCore', 'E107SupportCoreA639', SUPPORT]
        need([s['module'] for s in q['sources']] == modules and len(r['sources']) == 56,
             'exact 56-module source list')
        bindings = []
        for expected, source in zip(q['sources'], r['sources']):
            need(all(source[k] == v for k, v in expected.items()), 'request/receipt source equality')
            raw = z.read('project/' + source['staged_path'])
            need(len(raw) == source['bytes'] and sha(raw) == source['sha256'] and
                 blob(raw) == source['git_blob'] == tracked[source['path']],
                 'immutable source bytes ' + source['module'])
            need(source['state'] == 'accepted_in_fresh_contract_closure', 'source acceptance')
            need(sha(z.read('project/' + source['module'] + '.olean')) == source['olean_sha256'],
                 'source compiled object')
            imports = re.findall(r'(?m)^import ([A-Za-z0-9_.]+)\s*$', raw.decode())
            need(imports == source['imports'], 'import list ' + source['module'])
            bindings.append({k: source[k] for k in ('module', 'path', 'bytes', 'git_blob', 'sha256', 'imports')})
        graph = {s['module']: s['imports'] for s in r['sources']}
        seen, todo = set(), [SUPPORT]
        while todo:
            name = todo.pop()
            if name in seen or name == 'Init':
                continue
            seen.add(name)
            need(name in graph, 'closed import graph')
            todo.extend(graph[name])
        need(sorted(seen) == sorted(modules) == r['reachable_source_modules'], 'complete source closure')
        need(len(r['commands']) == 119, 'command count')
        messages = 0
        for command in r['commands']:
            need(command['exit_code'] == 0, 'successful command ' + command['label'])
            for side in ('stdout', 'stderr'):
                need(sha(z.read(command[side])) == command[side + '_sha256'], 'stream checksum')
            need(z.read(command['stderr']) == b'', 'empty command stderr')
            if command['label'].startswith('compile-'):
                rows = [json.loads(l) for l in z.read(command['stdout']).splitlines() if l]
                need(all(v.get('severity') == 'information' for v in rows), 'compiler diagnostics')
                messages += len(rows)
            elif command['label'].startswith('replay-'):
                name = command['label'][7:]
                need(z.read(command['stdout']).decode().strip() == 'replaying ' + name,
                     'ordinary replay marker')
        need(messages == 60, 'exact expected compiler information count')
        need(len(r['compiled_objects']) == 58, 'compiled object count')
        for name, digest in r['compiled_objects'].items():
            need(sha(z.read('project/' + name)) == digest, 'compiled object digest ' + name)
        final = r['commands'][-1]
        need(final['command'][1:] == ['--fresh', '--verbose', CONTRACT] and
             z.read(final['stdout']) == ('replaying ' + CONTRACT + ' with --fresh\n').encode(),
             'fresh kernel command and exact marker')
        need(r['new_flags'] == ['-DautoImplicit=false', '-DrelaxedAutoImplicit=false'], 'strict flags')
        need('-DwarningAsError=true' in r['compiler_flags'], 'fatal warnings')
        indices = r['indices']
        need(indices == q['indices'] and len(indices) == len(set(indices)) == 146 and
             min(indices) >= 0 and max(indices) < 990, '146 exact original indices')
        contract = z.read('project/' + CONTRACT + '.lean')
        need(sha(contract) == r['contract']['source_sha256'] == q['contract_sha256'] and
             r['contract']['state'] == 'accepted', 'fixed independent contract source')
        runner_ast = ast.parse(z.read('runner.py').decode())
        fixed = next(ast.literal_eval(n.value) for n in runner_ast.body
                     if isinstance(n, ast.Assign) and any(isinstance(t, ast.Name) and t.id == 'FIXED'
                                                         for t in n.targets))
        need(contract == fixed.encode(), 'literal runner contract')
        expected = '∀ i ∈ (' + str(indices) + ' : List Nat), E107Copy91.Refuted i'
        need(r['contract']['statement'] == expected and expected in contract.decode(), 'exact contract type')
        need('  E107SupportShortA639.refuted\n' in contract.decode(), 'exact support invocation')
        expected_refuted = 'def Refuted (i : Nat) : Prop := ∀ (v : Nat → Bool),\n    ¬ Fleet107.Valid v (OMA.E107TraceSolver.caseDB selectedBase (unitsAt i))'
        need(expected_refuted in z.read('project/CopyCore.lean').decode(), 'original Refuted definition')
        audits = r['named_axioms']
        need(len(audits) == 4 and len(r['inline_reports']) == 52, 'exact audit counts')
        for name, entry in audits.items():
            expected_axioms = ['Quot.sound', 'propext'] if name.startswith('E107SupportA639.') else [
                'Classical.choice', 'Quot.sound', 'propext']
            need(entry['axioms'] == expected_axioms, 'named axiom set ' + name)
        target_types = [' '.join(audits[name]['type'].split())[len(name + ' : '):]
                        for name in (SUPPORT + '.refuted', CONTRACT + '.refuted')]
        need(target_types[0] == target_types[1], 'aggregate and contract type identity')
        embedded = {}
        log = log_raw.decode()
        for match in re.finditer(r'(?m)^\S+ E107_SUPPORT_BEGIN (\S+) (\d+) ([0-9a-f]{64}) (\d+)\r?$', log):
            name, count, digest, encoded_size = match.groups()
            entries = re.findall(r'(?m)^\S+ E107_SUPPORT_DATA ' + re.escape(name) + r' (\d+) (\S+)\r?$', log)
            parts, position = [], 0
            for offset, part in entries:
                need(int(offset) == position, 'contiguous embedded log chunks')
                parts.append(part)
                position += len(part)
            need(position == int(encoded_size), 'embedded encoded size')
            raw = zlib.decompress(base64.b64decode(''.join(parts), validate=True))
            need(len(raw) == int(count) and sha(raw) == digest and raw == z.read(name),
                 'byte-identical embedded log record ' + name)
            embedded[name] = digest
        need(set(embedded) == {'receipt.json', 'request.json', 'lean-version.txt',
                               'toolchain-archive-check.log'}, 'embedded record set')
        workflow = '.github/workflows/e107-support-a639.yml'
        report = {
            'status': 'authenticated', 'session': 'sess-20261211-2011-da78',
            'proof_author_session': 'sess-20261210-0037-a639',
            'scope': 'archive and reconcile completed support146 research evidence; no new Lean run',
            'run_id': 48468653106, 'job_id': 148887013322, 'artifact_id': 16364587494,
            'run_commit': RUN, 'run_tree': TREE, 'workflow_git_blob': tracked[workflow],
            'zip_bytes': len(zip_raw), 'zip_sha256': ZIP_SHA, 'zip_git_blob': blob(zip_raw),
            'job_log_bytes': len(log_raw), 'job_log_sha256': LOG_SHA,
            'job_log_encoding': 'exact UTF-8 bytes of GitHub connector decoded log content',
            'member_count': len(names), 'expanded_bytes': 8563301,
            'member_checksums_verified': len(sums), 'source_git_bindings': bindings,
            'pin_git_bindings': pin_bindings, 'compiled_objects_verified': 58,
            'successful_commands': 119, 'stream_hashes_verified': 238,
            'compiler_information_messages': messages, 'inline_axiom_reports': 52,
            'named_axiom_reports': audits, 'embedded_log_records_verified': embedded,
            'receipt_sha256': sha(z.read('receipt.json')), 'contract': r['contract'],
            'indices': indices, 'refuted_definition': expected_refuted,
            'fresh_kernel_command': final['command'], 'fresh_kernel_seconds': final['seconds'],
            'fresh_kernel_stdout': z.read(final['stdout']).decode(),
            'fresh_kernel_stdout_note': '52-byte replay marker; not a declaration-by-declaration transcript',
            'registered_problem_solved': False, 'official_checker_run': False,
            'proof_source_changed': False, 'new_lean_processes': 0,
        }
        print(json.dumps(report, indent=2, ensure_ascii=False))


if __name__ == '__main__':
    main()
