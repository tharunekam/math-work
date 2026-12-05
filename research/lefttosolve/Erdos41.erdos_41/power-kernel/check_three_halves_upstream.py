"""Kernel-check the sharp 3/2-power tail in the original 3-multiset signature."""
from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

SOURCE = Path(__file__).resolve().parent
PROBLEM = SOURCE.parent
sys.path.insert(0, str(PROBLEM))
from depth15_hosted import RECEIPTS, push_file

PIN = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
LEAN = '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
TARGETS = ('ThreeHalvesGrowth', 'ThreeHalvesTailUpstream')
REQUIRED = ('ThreeHalvesGrowth.escapes', 'ThreeHalvesTail.b3_iff',
            'ThreeHalvesTail.unbounded', 'ThreeHalvesTail.condition_iff',
            'ThreeHalvesTail.infinite')
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def local_dependency_order():
    directories = (SOURCE, PROBLEM, PROBLEM / 'extremal-kernel')
    sources = {}
    for directory in directories:
        for path in directory.glob('*.lean'):
            if path.stem in sources:
                raise ValueError(f'duplicate module name: {path.stem}')
            sources[path.stem] = path
    seen = set()
    ordered = []

    def visit(name):
        if name in seen:
            return
        seen.add(name)
        path = sources[name]
        for line in path.read_text().splitlines():
            match = re.match(r'^(?:(?:public|meta|private|all) )*import (\S+)\s*$', line)
            if match and match[1] in sources:
                visit(match[1])
        ordered.append(path)

    for name in TARGETS:
        visit(name)
    return ordered


def main():
    formal = Path(os.environ['GITHUB_WORKSPACE']) / 'formal'
    head = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=formal, text=True).strip()
    if head != PIN:
        raise ValueError(f'unexpected Formal Conjectures snapshot: {head}')
    lean = subprocess.check_output(['elan', 'which', 'lean'], cwd=formal, text=True).strip()
    libs = subprocess.check_output(['lake', 'env', 'printenv', 'LEAN_PATH'], cwd=formal,
                                   text=True).strip()
    version = subprocess.check_output([lean, '--version'], text=True).strip()
    if '4.33.1' not in version or LEAN not in version:
        raise ValueError(version)
    logs = [version]
    print(version, flush=True)
    with TemporaryDirectory() as tmp:
        env = dict(os.environ, LEAN_PATH=tmp+':'+libs)
        for path in local_dependency_order():
            stage_file = Path(tmp) / path.name
            shutil.copyfile(path, stage_file)
            args = ['-j1', '-DElab.async=false', '-o', path.stem+'.olean', path.name]
            header = sha256(stage_file.read_bytes()).hexdigest()+'  '+path.name+'\nlean '+' '.join(args)
            print(header, flush=True)
            compiled = subprocess.run([lean, *args], cwd=tmp, env=env, text=True,
                                      stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            print(compiled.stdout, end='', flush=True)
            compiled.check_returncode()
            logs.extend((header, compiled.stdout.rstrip()))
    log = '\n'.join(logs)+'\n'
    if any(marker in log for marker in ('warning:', 'error:', 'sorryAx')):
        raise ValueError('the kernel replay produced a warning or unapproved dependency')
    for group in re.findall(r'depends on axioms:\s*\[([^\]]*)\]', log):
        if set(map(str.strip, group.split(','))) - ALLOWED:
            raise ValueError('unapproved axiom in kernel audit')
    for theorem in REQUIRED:
        if "'Erdos41."+theorem+"'" not in log:
            raise ValueError('missing theorem audit for '+theorem)
    result = {'scope': 'sharp infinite B3 floor(3/2)^n tail and supercubic escape',
              'source_commit': os.environ['GITHUB_SHA'], 'formal_conjectures_commit': PIN,
              'workflow': 'https://github.com/'+os.environ['GITHUB_REPOSITORY']+
                          '/actions/runs/'+os.environ['GITHUB_RUN_ID'],
              'exit_status': 0, 'stdout_and_stderr': log}
    push_file(RECEIPTS / 'three-halves-tail-upstream-kernel.json', result,
              'Erdos41: record pinned exact rational-power tail and growth replay (root 1 sorry)')


if __name__ == '__main__':
    main()
