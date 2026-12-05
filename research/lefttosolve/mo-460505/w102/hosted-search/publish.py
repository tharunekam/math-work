"""Append one immutable hosted search receipt to the current W102 tip."""
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

BRANCH = 'refs/heads/research/math-fleet/w102'
SCOPE = 'research/lefttosolve/mo-460505/w102/hosted-search'
WORKFLOW = '.github/workflows/w102-bose-alt.yml'


def git(*args, env=None, data=None, check=True):
    return subprocess.run(['git', *args], input=data, stdout=subprocess.PIPE, check=check, env=env)


def rev(spec):
    return git('rev-parse', '--verify', spec).stdout.strip().decode()


def publish(source):
    if not re.fullmatch(r'(placements-\d{6}-\d{6}|summary)\.json', source.name):
        raise ValueError('Unexpected receipt name')
    if os.environ.get('GITHUB_REPOSITORY') != 'tharunekam/math-work' or os.environ.get('GITHUB_REF') != BRANCH:
        raise ValueError('Publishing is restricted to the W102 worker ref')
    run = os.environ['GITHUB_SHA']
    path = f'{SCOPE}/results/{source.name}'
    blob = git('hash-object', '-w', '--', str(source)).stdout.strip().decode()
    for attempt in range(8):
        # Explicit fetch updates FETCH_HEAD without touching the checkout or index.
        git('fetch', '--no-tags', '--depth=1', 'origin', BRANCH)
        tip = rev('FETCH_HEAD')
        for guard in (f'{SCOPE}/sweep.py', f'{SCOPE}/publish.py', WORKFLOW):
            if rev(f'{tip}:{guard}') != rev(f'{run}:{guard}'):
                raise RuntimeError(f'Hosted search code changed on W102: {guard}')
        existing = git('ls-tree', tip, '--', path).stdout
        if existing:
            if rev(f'{tip}:{path}') != blob:
                raise RuntimeError(f'Refusing to overwrite different receipt at {path}')
            print(f'Already durable at {tip}: {source.name}',flush=True)
            return
        with tempfile.TemporaryDirectory(prefix='w102-index-') as tmp:
            env = {**os.environ, 'GIT_INDEX_FILE': str(Path(tmp)/'index')}
            git('read-tree', tip, env=env)
            git('update-index','--add','--cacheinfo',f'100644,{blob},{path}',env=env)
            tree = git('write-tree',env=env).stdout.strip().decode()
            message = f'mo-460505: checkpoint alternate-host {source.stem} (0 new Lean placeholders)\n'
            commit = git('commit-tree',tree,'-p',tip,data=message.encode(),env=env).stdout.strip().decode()
        # A normal fast-forward push is a compare-and-swap because tip is
        # the only parent. On rejection, rebuild from the newly fetched tip.
        push = git('push','origin',f'{commit}:{BRANCH}',check=False)
        if push.returncode == 0:
            print(f'Published {source.name} at {commit} (parent {tip}, SHA-256 {hashlib.sha256(source.read_bytes()).hexdigest()})',flush=True)
            return
        time.sleep(min(2**attempt,15))
    raise RuntimeError(f'Concurrent ref changes or unavailable push; rerun to resume: {path}')


if __name__ == '__main__':
    publish(Path(sys.argv[1]))
