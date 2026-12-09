"""Rebuild and kernel-replay the named files in a checkout of the pinned Lean project."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

parser = argparse.ArgumentParser()
parser.add_argument('module')
parser.add_argument('declaration', nargs='+')
parser.add_argument('--base', required=True)
parser.add_argument('--runner', type=Path, required=True)
parser.add_argument('--src', type=Path, required=True)
parser.add_argument('--objects', type=Path, required=True)
parser.add_argument('--receipts', type=Path, required=True)
args = parser.parse_args()
src, obj, out = [v.resolve() for v in (args.src, args.objects, args.receipts)]
name = args.module
source = src / (name + '.lean')
audit = src / ('Audit' + name + '.lean')
audit.write_text('import ' + name + '\n' + ''.join('#print axioms ' + decl + '\n' for decl in args.declaration))
sha = lambda file: hashlib.sha256(file.read_bytes()).hexdigest()
receipt = {'session': 'sess-20261209-0454-2c4d81', 'module': name, 'base_git_commit': args.base,
           'lean_source_git_blob': subprocess.check_output(['git','hash-object',str(source)],text=True).strip(),
           'source_sha256':sha(source),'formal_conjectures_commit':'9097e2f90e66d2f6244209cb1c07f7120d17ec53',
           'mathlib_commit':'0df444a360eaa60ab8c11dca51a86af692955474','commands':[]}
def execute(command):
    start = time.monotonic()
    proc = subprocess.run([str(args.runner.resolve()), *command],capture_output=True,text=True, cwd=src)
    receipt['commands'].append(dict(command=[str(args.runner.resolve()), *command],stdout=proc.stdout,
                                    stderr=proc.stderr,exit=proc.returncode,seconds=round(time.monotonic()-start,3)))
    (out/(name+'.json')).write_text(json.dumps(receipt,indent=2)+'\n')
    if proc.returncode:
        print(proc.stdout,proc.stderr);sys.exit(proc.returncode)
    return proc.stdout
common = ['lean','-j1','-DwarningAsError=true','-DElab.async=false','-R',str(src)]
execute(['lean','--version'])
execute([*common,'-o',str(obj/(name+'.olean')),str(source)])
receipt['object_sha256'] = sha(obj/(name+'.olean'))
execute(['leanchecker','--verbose',name])
report=execute([*common,str(audit)])
allowed={'propext','Classical.choice','Quot.sound'}
for decl in args.declaration:
    match=re.search(r"'"+re.escape(decl)+r"' depends on axioms: \[([^\]]*)\]",report,re.S)
    if match:
        assert set(filter(None,(s.strip() for s in match[1].split(',')))) <= allowed
    else:
        assert "'"+decl+"' does not depend on any axioms" in report, decl
assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',source.read_text())
receipt.update(status='passed',audited=args.declaration)
(out/(name+'.json')).write_text(json.dumps(receipt,indent=2)+'\n')
print(name,'passed',receipt['source_sha256'])
