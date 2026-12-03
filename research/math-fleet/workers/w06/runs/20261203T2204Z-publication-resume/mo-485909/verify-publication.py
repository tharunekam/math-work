#!/usr/bin/env python3
"""Offline consistency check for the exact MO485909 publication packet.

Exit 0: packet and archived fresh acceptance agree. Exit 2: fresh evidence is
pending. Exit 1: inconsistent packet/evidence or unavailable local base objects.
This checks archived evidence, not the authenticity of GitHub's live run status.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

TARGET = 'mo-485909'
BASE = '37eb90517bc40d91aab4112d53f71fa90b2eed4e'
HEADS = {
    'statement': 'a55c1f538e11fb2bc6715b4f2e68fd67f8710dea',
    'proof': '9f81f3dcff6dc3a1d520c0809c51ea97ff6689d5',
}
HASHES = {
    'statement': '1892f3db049a26fce19a8ad73629a66e8f765e40f0faa23653a98b4b96e6d9cd',
    'proof': 'bd1919e844db344c72c4aa83a86deedcd66d4cee4c2c206b7392c433757a16eb',
}
BUNDLE_SHA256 = '0b2b898a6d2fe6bcb6652cf5b55b148e131cad2c615c4e829f18e1dda449eca8'
RUN = 47214418575
AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
PATHS = ['proofs/mo-485909.lean', 'statements/mo-485909.lean']

class Invalid(Exception):
    pass

def require(ok, message):
    if not ok:
        raise Invalid(message)

def read_json(path):
    return json.loads(path.read_text(encoding='utf-8'))

def sha256(data):
    return hashlib.sha256(data).hexdigest()

def git_oid(kind, data):
    return hashlib.sha1(kind.encode() + b' ' + str(len(data)).encode() + b'\0' + data).hexdigest()

def git(repository, *args, data=None):
    env = os.environ.copy()
    for key in ('GIT_DIR', 'GIT_WORK_TREE', 'GIT_INDEX_FILE', 'GIT_COMMON_DIR',
                'GIT_OBJECT_DIRECTORY', 'GIT_ALTERNATE_OBJECT_DIRECTORIES'):
        env.pop(key, None)
    env.update(GIT_TERMINAL_PROMPT='0', GIT_NO_LAZY_FETCH='1')
    result = subprocess.run(['git', '-C', str(repository), *args], input=data,
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE, env=env)
    if result.returncode:
        raise Invalid('git ' + args[0] + ' failed: ' + result.stderr.decode(errors='replace').strip())
    return result.stdout

def commit_headers(raw):
    header = raw.split(b'\n\n', 1)[0].decode('utf-8')
    values = {}
    for line in header.splitlines():
        if line.startswith(' '):
            continue
        key, _, value = line.partition(' ')
        values.setdefault(key, []).append(value)
    return values

def check_packet(packet, repository):
    manifest = read_json(packet / 'submission/manifest.json')
    preparation = read_json(packet / 'PREPARATION.json')
    require(manifest['target'] == TARGET and manifest['base'] == BASE, 'Wrong target or base')
    require(manifest['changed_paths'] == PATHS, 'Manifest file allowlist differs')
    require((packet / 'changed-paths.txt').read_text() ==
            'A\tproofs/mo-485909.lean\nA\tstatements/mo-485909.lean\n', 'Changed-path record differs')
    bundle = packet / 'mo-485909-publication.bundle'
    require(sha256(bundle.read_bytes()) == BUNDLE_SHA256 == preparation['bundle_sha256'],
            'Bundle SHA-256 differs')
    expected_ref = HEADS['proof'] + ' refs/heads/mo-485909-publication\n'
    require(git(repository, 'bundle', 'list-heads', str(bundle)).decode() == expected_ref,
            'Bundle advertises unexpected refs')
    sources, commits = {}, {}
    parent = BASE
    for kind in ('statement', 'proof'):
        rel = kind + 's/' + TARGET + '.lean'
        data = (packet / 'submission' / rel).read_bytes()
        raw = (packet / 'submission/git' / (kind + '.commit')).read_bytes()
        require(len(data) <= 524288, kind + ' exceeds the submission size limit')
        require(sha256(data) == HASHES[kind] == manifest[kind + '_sha256'], kind + ' source hash differs')
        require(git_oid('blob', data) == manifest[kind + '_blob'], kind + ' blob differs')
        require(git_oid('commit', raw) == HEADS[kind] == manifest[kind + '_head'], kind + ' commit differs')
        headers = commit_headers(raw)
        require(headers.get('tree') == [manifest[kind + '_tree']], kind + ' commit tree differs')
        require(headers.get('parent') == [parent], kind + ' parent list differs')
        require(manifest[kind + '_parent'] == parent, kind + ' manifest parent differs')
        sources[kind], commits[kind] = data, raw
        parent = HEADS[kind]

    # A private repository has no remote configuration, so missing objects fail
    # locally. Alternates provide only objects already present in --repository.
    common = git(repository, 'rev-parse', '--path-format=absolute', '--git-common-dir').decode().strip()
    with tempfile.TemporaryDirectory(prefix='mo485909-verify-') as temp:
        private = Path(temp) / 'objects.git'
        subprocess.run(['git', 'init', '--bare', '-q', str(private)], check=True,
                       stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        (private / 'objects/info/alternates').write_text(str(Path(common) / 'objects') + '\n')
        shallow = Path(common) / 'shallow'
        if shallow.is_file():
            shutil.copyfile(shallow, private / 'shallow')
        require(git(private, 'cat-file', '-t', BASE).strip() == b'commit', 'Base commit unavailable locally')
        require(not git(private, 'ls-tree', '--name-only', BASE, '--', *PATHS), 'Base already contains a target file')
        git(private, 'bundle', 'verify', str(bundle))
        require(git(private, 'bundle', 'unbundle', str(bundle)).decode() == expected_ref,
                'Bundle import advertises unexpected refs')
        git(private, 'read-tree', BASE)
        parent = BASE
        for kind in ('statement', 'proof'):
            rel = kind + 's/' + TARGET + '.lean'
            blob = git(private, 'hash-object', '-w', '--stdin', data=sources[kind]).decode().strip()
            git(private, 'update-index', '--add', '--cacheinfo', '100644,' + blob + ',' + rel)
            require(git(private, 'write-tree', '--missing-ok').decode().strip() == manifest[kind + '_tree'],
                    kind + ' tree is not exactly parent plus its source file')
            require(git(private, 'cat-file', 'commit', HEADS[kind]) == commits[kind],
                    kind + ' bundled commit differs from archived raw commit')
            require(git(private, 'show', HEADS[kind] + ':' + rel) == sources[kind],
                    kind + ' bundled source differs')
            require(git(private, 'diff-tree', '--no-renames', '--no-commit-id', '--name-status',
                        '-r', parent, HEADS[kind]).decode() == 'A\t' + rel + '\n',
                    kind + ' commit changes an unexpected file')
            parent = HEADS[kind]
        require(not git(private, 'diff', '--name-only', BASE, HEADS['proof'], '--', 'tools/', 'data/'),
                'Candidate changes tools or catalog')
    return manifest

def check_receipt(packet, manifest):
    directory = packet / 'receipts'
    required = ['mo-485909-official-accepted.json', 'statement-verdict.json', 'proof-verdict.json',
                'statement-lint.json', 'proof-lint.json', 'pins.txt', 'exit-codes.txt']
    missing = [name for name in required if not (directory / name).is_file()]
    if missing:
        print('PENDING: packet structure verified; fresh official evidence missing: ' + ', '.join(missing))
        return 2
    receipt = read_json(directory / required[0])
    require(receipt.get('target') == TARGET, 'Receipt target differs')
    require(receipt.get('status') == 'official_checker_accepted_pending_upstream', 'Fresh receipt is not accepted')
    require(receipt.get('run_id') == RUN and receipt.get('run_url') ==
            'https://github.com/tharunekam/math-work/actions/runs/' + str(RUN), 'Receipt is for another workflow run')
    require(isinstance(receipt.get('job_id'), int) and receipt['job_id'] > 0, 'Receipt lacks job ID')
    for key in ('base', 'statement_head', 'proof_head', 'statement_sha256', 'proof_sha256',
                'checker_sha256', 'lint_sha256', 'formal_conjectures', 'mathlib', 'lean'):
        require(receipt.get(key) == manifest.get(key), 'Receipt mismatch: ' + key)
    require(set(receipt.get('axioms', [])) == AXIOMS, 'Receipt axiom closure differs')
    require(receipt.get('statement_guard') is True and receipt.get('sorry_ax') is False,
            'Receipt lacks a clean proof guard/axiom audit')
    require(receipt.get('lint_exit_code') == 0 and receipt.get('check_exit_code') == 0,
            'Receipt records a failed lint/check')
    require(re.fullmatch(r'[0-9a-f]{40}', receipt.get('workflow_commit', '')) is not None,
            'Receipt lacks the exact workflow commit')
    pins = dict(line.split('=', 1) for line in (directory / 'pins.txt').read_text().splitlines() if '=' in line)
    for key, value in {'run_id': str(RUN), 'workflow_sha': receipt['workflow_commit'],
                       'base': BASE, 'statement': HEADS['statement'], 'proof': HEADS['proof'],
                       'tools_tree': manifest['tools_tree'], 'formal_conjectures': manifest['formal_conjectures'],
                       'mathlib': manifest['mathlib']}.items():
        require(pins.get(key) == value, 'Raw workflow pins mismatch: ' + key)
    exits = (directory / 'exit-codes.txt').read_text().splitlines()
    verdicts = receipt.get('verdicts', [])
    for kind in ('statement', 'proof'):
        rel = kind + 's/' + TARGET + '.lean'
        verdict = read_json(directory / (kind + '-verdict.json'))
        lint = read_json(directory / (kind + '-lint.json'))
        require(verdict.get('file') == rel and verdict.get('problem') == TARGET and
                verdict.get('verdict') == 'accepted' and verdict.get('ok') is True,
                kind + ' raw verdict is not accepted for this target')
        require(verdict in verdicts, kind + ' raw verdict is not preserved in the receipt')
        require(lint.get('ok') is True and not lint.get('errors'), kind + ' raw lint did not pass')
        require(kind + ' lint_exit=0 check_exit=0' in exits, kind + ' raw exit codes differ')
        if kind == 'proof':
            require(verdict.get('prerequisite') == 'statements/mo-485909.lean', 'Proof prerequisite differs')
            require(verdict.get('theorem') == 'OMA.solution', 'Proof theorem differs')
            audits = re.findall(r"'OMA\.solution' depends on axioms: \[([^\]]*)\]", verdict.get('log', ''))
            require(len(audits) == 1 and {x.strip() for x in audits[0].split(',') if x.strip()} == AXIOMS,
                    'Raw proof log lacks the exact allowed final axiom closure')
    print('PASS: exact packet, bundle, two-file diff and archived fresh official acceptance agree.')
    print('Proof head: ' + HEADS['proof'])
    print('Upstream publication, human translation review and merge are not established by this offline check.')
    return 0

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repository', required=True,
                        help='Local Git repository already containing the pinned upstream base and trees')
    args = parser.parse_args()
    packet = Path(__file__).resolve().parent
    try:
        manifest = check_packet(packet, Path(args.repository).resolve())
        return check_receipt(packet, manifest)
    except (Invalid, OSError, KeyError, ValueError, subprocess.CalledProcessError) as error:
        print('FAIL: ' + str(error), file=sys.stderr)
        return 1

if __name__ == '__main__':
    sys.exit(main())
