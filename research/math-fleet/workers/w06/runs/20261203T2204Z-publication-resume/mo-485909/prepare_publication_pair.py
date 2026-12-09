#!/usr/bin/env python3
"""Prepare an unchanged MO485909 pair using only a private index and local objects."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--repository', required=True,
                    help='Local upstream checkout at the pinned base commit')
REPO = Path(parser.parse_args().repository).resolve()
OLD = ROOT.parent.parent / '20261203T1401Z-forward' / 'mo-485909'
BASE = '37eb90517bc40d91aab4112d53f71fa90b2eed4e'
TOOLS = '7e418afaec07b4eb3fbd133b402268d22bed642c'
OUT = ROOT / 'submission'
EXPECTED = {
    'statement': '1892f3db049a26fce19a8ad73629a66e8f765e40f0faa23653a98b4b96e6d9cd',
    'proof': 'bd1919e844db344c72c4aa83a86deedcd66d4cee4c2c206b7392c433757a16eb',
}
ENV = os.environ.copy()
ENV.update(GIT_AUTHOR_NAME='Codex', GIT_AUTHOR_EMAIL='codex@openai.com',
           GIT_COMMITTER_NAME='Codex', GIT_COMMITTER_EMAIL='codex@openai.com',
           GIT_AUTHOR_DATE='2026-12-03T22:04:15+00:00',
           GIT_COMMITTER_DATE='2026-12-03T22:04:15+00:00')

def git(*args, data=None, cwd=REPO, env=None):
    return subprocess.check_output(['git', '-C', str(cwd), *args], input=data,
                                   env=env or ENV, stderr=subprocess.PIPE)

def text(*args):
    return git(*args).decode().strip()

with tempfile.TemporaryDirectory(prefix='mo485909-prepare-', dir=REPO.parent) as tmp:
    temporary = Path(tmp)
    ENV['GIT_INDEX_FILE'] = str(temporary / 'candidate.index')
    assert text('rev-parse', 'HEAD') == BASE
    assert text('rev-parse', BASE + ':tools') == TOOLS
    assert not git('ls-tree', '--name-only', BASE, '--',
                   'statements/mo-485909.lean', 'proofs/mo-485909.lean')
    manifest = json.loads((OLD / 'submission/manifest.json').read_text())
    manifest.update(base=BASE, tools_tree=TOOLS,
                    verification_status='Prepared exact publication objects; fresh official checks pending',
                    parent_run='w06-20261203T2204Z-publication-resume',
                    worker_generation=14, target_generation=2,
                    control_acquisition='3dbae949b4e47f0c263fafb3af7ba7401de57d6f')
    manifest['checker_sha256'] = hashlib.sha256(git('show', BASE + ':tools/check.sh')).hexdigest()
    manifest['lint_sha256'] = hashlib.sha256(git('show', BASE + ':tools/lint.py')).hexdigest()
    git('read-tree', BASE)
    parent = BASE
    for kind in ('statement', 'proof'):
        rel = kind + 's/mo-485909.lean'
        content = (OLD / 'submission' / rel).read_bytes()
        digest = hashlib.sha256(content).hexdigest()
        assert digest == EXPECTED[kind]
        blob = git('hash-object', '-w', '--stdin', data=content).decode().strip()
        git('update-index', '--add', '--cacheinfo', '100644,' + blob + ',' + rel)
        tree = text('write-tree', '--missing-ok')
        message = ('MO485909: complete p=2 counterexample ' + kind + '\n').encode()
        head = git('commit-tree', tree, '-p', parent, data=message).decode().strip()
        assert text('rev-list', '-1', '--parents', head) == head + ' ' + parent
        assert git('diff-tree', '--no-renames', '--no-commit-id', '--name-status', '-r', parent, head).decode().strip() == 'A\t' + rel
        (OUT / rel).parent.mkdir(parents=True, exist_ok=True)
        (OUT / rel).write_bytes(content)
        (OUT / 'git').mkdir(exist_ok=True)
        (OUT / 'git' / (kind + '.commit')).write_bytes(git('cat-file', 'commit', head))
        manifest.update({kind + '_head': head, kind + '_tree': tree,
                         kind + '_parent': parent, kind + '_sha256': digest,
                         kind + '_blob': blob, kind + '_bytes': len(content)})
        parent = head
    changes = git('diff-tree', '--no-renames', '--no-commit-id', '--name-status', '-r', BASE, parent).decode()
    assert changes == 'A\tproofs/mo-485909.lean\nA\tstatements/mo-485909.lean\n'
    assert not git('diff', '--name-only', BASE, parent, '--', 'tools/', 'data/')
    manifest['changed_paths'] = ['proofs/mo-485909.lean', 'statements/mo-485909.lean']
    (OUT / 'manifest.json').write_text(json.dumps(manifest, indent=2) + '\n')
    (ROOT / 'changed-paths.txt').write_text(changes)
    bare = temporary / 'bundle.git'
    subprocess.run(['git', 'init', '--bare', '-q', str(bare)], check=True)
    common = Path(text('rev-parse', '--absolute-git-dir'))
    (bare / 'objects/info/alternates').write_text(str(common / 'objects') + '\n')
    if (common / 'shallow').exists():
        shutil.copyfile(common / 'shallow', bare / 'shallow')
    bundle_env = ENV.copy()
    bundle_env.pop('GIT_INDEX_FILE', None)
    git('update-ref', 'refs/heads/mo-485909-publication', parent, cwd=bare, env=bundle_env)
    git('bundle', 'create', str(ROOT / 'mo-485909-publication.bundle'),
        'refs/heads/mo-485909-publication', '^' + BASE, cwd=bare, env=bundle_env)
    git('bundle', 'verify', str(ROOT / 'mo-485909-publication.bundle'))
    assert text('rev-parse', 'HEAD') == BASE

runner = (OLD / 'mo485909-official-run.sh').read_text()
runner = runner.replace('base=43f90123af851fab6e27c0ac3475d2caaae1dcb5', 'base=' + BASE)
runner = runner.replace('tools_tree=98cff74031cbf5a9160a1ba56e895b172bada735', 'tools_tree=' + TOOLS)
premature = 'test "$(git -C "$OMA_FC/.lake/packages/mathlib" rev-parse HEAD)" = "$mathlib"\n'
assert premature in runner
runner = runner.replace(premature, '', 1)
assert 'test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = "$mathlib"' in runner
(ROOT / 'mo485909-official-run.sh').write_text(runner)
workflow_path = ROOT.parents[6] / '.github/workflows/w06-mo-485909-official-check.yml'
workflow = workflow_path.read_text()
workflow = workflow.replace('runs/20261203T1401Z-forward/mo-485909',
                            'runs/20261203T2204Z-publication-resume/mo-485909')
(ROOT / 'official-workflow.yml').write_text(workflow)
bundle_hash = hashlib.sha256((ROOT / 'mo-485909-publication.bundle').read_bytes()).hexdigest()
(ROOT / 'PREPARATION.json').write_text(json.dumps({
    'status': 'prepared_unchecked', 'target': 'mo-485909',
    'helper': '/root/publication_audit', 'parent_run': manifest['parent_run'],
    'worker_generation': 14, 'target_generation': 2,
    'control_acquisition': manifest['control_acquisition'],
    'base': BASE, 'statement_head': manifest['statement_head'],
    'proof_head': manifest['proof_head'], 'bundle_sha256': bundle_hash,
    'bundle_prerequisite': BASE, 'source_bytes_unchanged': True,
    'remote_mutations': 0, 'official_checks_run': 0,
    'runner_changes': ['pin fresh base', 'pin fresh tools tree',
                       'check Mathlib revision after cache hydration'],
    'publication_owner': 'root; helper may not claim, dispatch, or publish',
}, indent=2) + '\n')
print(json.dumps(manifest, indent=2))
