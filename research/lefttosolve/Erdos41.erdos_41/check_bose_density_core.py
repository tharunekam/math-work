"""Check pure Lean arithmetic certificates independently and store their kernel receipts."""
from hashlib import sha256
from pathlib import Path
import os
import re
import shutil
import subprocess
import sys
import time

from depth15_hosted import PROBLEM, RECEIPTS, push_file

MODULES = {
    'TripleDensityGrid': '49 exact cube-root interval comparisons for the triple-density bound',
    'BoseFourPointIdentity': 'integer polynomial reductions and the signed Bezout identity for the four-point obstruction',
    'BoseFourPointFrobenius': 'all six residual finite cubic quotient-ring powering checks',
}
PIN = '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'


def main(module):
    scope = MODULES[module]
    root = Path(os.environ['RUNNER_TEMP']) / ('w48-arithmetic-' + module)
    root.mkdir(exist_ok=True)
    source = PROBLEM / 'finite-packing' / (module + '.lean')
    target = root / source.name
    shutil.copyfile(source, target)
    executable = subprocess.check_output(['elan','which','lean'], text=True).strip()
    version = subprocess.check_output([executable,'--version'], text=True).strip()
    assert '4.33.1' in version and PIN in version
    cmd = [executable,'-j1','-DElab.async=false','-o',module+'.olean',target.name]
    started = time.monotonic()
    result = subprocess.run(cmd,cwd=root,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    print(result.stdout,flush=True)
    result.check_returncode()
    if any(tok in result.stdout for tok in ['warning:','error:','sorryAx']):
        raise RuntimeError('unexpected Lean diagnostic')
    audits = re.findall(r'^#print axioms (\S+)\s*$',target.read_text(),flags=re.MULTILINE)
    if not audits or any("'"+name+"'" not in result.stdout for name in audits):
        raise RuntimeError('missing axiom audit')
    for group in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',result.stdout):
        if set(map(str.strip,group.split(',')))-{'propext','Classical.choice','Quot.sound'}:
            raise RuntimeError('unapproved axioms')
    olean = root/(module+'.olean')
    assert olean.is_file() and olean.stat().st_size>0
    obj = dict(scope=scope,module=module,source_path=str(source),
               source_commit=os.environ['GITHUB_SHA'],source_sha256=sha256(target.read_bytes()).hexdigest(),
               lean=version,command=cmd,exit_status=result.returncode,stdout=result.stdout,
               seconds=round(time.monotonic()-started,3),olean_bytes=olean.stat().st_size,
               workflow='https://github.com/'+os.environ['GITHUB_REPOSITORY']+'/actions/runs/'+os.environ['GITHUB_RUN_ID'])
    push_file(RECEIPTS/(module+'-hosted-kernel.json'),obj,
              'Erdos41 w48: kernel-check '+module+' in pinned Lean')


if __name__=='__main__':
    main(sys.argv[1])
