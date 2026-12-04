#!/usr/bin/env python3
"""Rebuild a worker theorem and its axiom audit from source in a fresh private directory.

Call under the runtime's shared lock. Input directories contain source, not cached
W19 objects. Output may be a tmpfs directory. This is not the registered target checker.
"""
import argparse, datetime, hashlib, json, os, re, shutil, subprocess, tempfile
from pathlib import Path
p = argparse.ArgumentParser(description=__doc__)
p.add_argument('module', help='W19 module with a matching Audit.lean')
p.add_argument('--sources', type=Path, action='append', required=True)
p.add_argument('--runtime', type=Path, required=True)
p.add_argument('--fc-objects', type=Path, help='optional extra pinned FC dependency object directory')
p.add_argument('--receipt', type=Path, required=True)
p.add_argument('--source-commit', required=True, help='Git revision of the shipped proof files')
p.add_argument('--tree', type=Path, help='worker Git checkout: validate each module against --source-commit')
p.add_argument('--tmp', type=Path)
a=p.parse_args()
if not re.fullmatch('[0-9a-f]{40}',a.source_commit): p.error('full source Git SHA required')
if not re.fullmatch('W19[A-Za-z0-9]+',a.module): p.error('worker module name required')
fc=a.runtime.resolve()/'formal-conjectures'
bin=a.runtime.resolve()/'lean-4.33.1-linux/bin/lean'
expected={'fc':'9097e2f90e66d2f6244209cb1c07f7120d17ec53','mathlib':'0df444a360eaa60ab8c11dca51a86af692955474','lean':'819816b2e0a3bf405af45ae5c7af2491d8f5bee6'}
def git(repo,*args): return subprocess.check_output(['git','-C',str(repo),*args])
version=subprocess.check_output([bin,'--version'],text=True).strip()
if expected['lean'] not in version: raise SystemExit('wrong Lean')
for k,d in [('fc',fc),('mathlib',fc/'.lake/packages/mathlib')]:
 if git(d,'rev-parse','HEAD').decode().strip()!=expected[k]: raise SystemExit('wrong '+k)
deps=[fc/'.lake/build/lib/lean',*sorted((fc/'.lake/packages').glob('*/.lake/build/lib/lean'))]
if a.fc_objects: deps.insert(0,a.fc_objects.resolve())
for d in deps:
 if next(d.glob('W19*.olean'),None): raise SystemExit('worker cache in dependency path')
order=[]; resolved={}; active=set()
def visit(m):
 if m in order: return
 if m in active: raise ValueError('cyclic dependency: '+m)
 active.add(m)
 files=[d/(m+'.lean') for d in a.sources if (d/(m+'.lean')).is_file()]
 if not files: raise ValueError('missing source: '+m)
 raw=files[0].read_bytes()
 if any(x.read_bytes()!=raw for x in files): raise ValueError('conflicting source: '+m)
 if a.tree:
  rel=str(files[0].resolve().relative_to(a.tree.resolve()))
  if git(a.tree,'show',a.source_commit+':'+rel)!=raw: raise ValueError('source/commit mismatch: '+m)
 resolved[m]=raw
 for ln in raw.decode().splitlines():
  imports=re.match(r'^\s*(?:(?:public|meta|private)\s+)*import\s+([^/-]+)',ln)
  if imports:
   for dep in imports.group(1).split():
    if re.fullmatch(r'W19[A-Za-z0-9]+',dep): visit(dep)
 active.remove(m);order.append(m)
visit(a.module+'Audit')
utc=lambda:datetime.datetime.now(datetime.timezone.utc).isoformat()
report=dict(scope='clean source replay of a partial worker theorem, NOT an official target check',
    source_commit=a.source_commit,compared_to_git=bool(a.tree),pins=expected,lean_version=version,
    root_module=a.module,started=utc(),entries=[],exit_status=None)
a.receipt.parent.mkdir(parents=True,exist_ok=True)
def save(): a.receipt.write_text(json.dumps(report,indent=2)+'\n')
with tempfile.TemporaryDirectory(dir=a.tmp,prefix='w19-source-replay-') as td:
 work=Path(td)
 env={**os.environ,'LEAN_PATH':':'.join(map(str,[work,*deps]))}
 for i,m in enumerate(order):
  src=work/(m+'.lean');src.write_bytes(resolved[m])
  cmd=[str(bin),'-j1','-R','.','-o',m+'.olean',m+'.lean']
  r=subprocess.run(cmd,cwd=work,env=env,capture_output=True,text=True)
  row=dict(module=m,source_sha256=hashlib.sha256(resolved[m]).hexdigest(),command=cmd,stdout=r.stdout,stderr=r.stderr,exit_status=r.returncode)
  report['entries'].append(row);save()
  print(f'{i+1}/{len(order)} {m}: {r.returncode}',flush=True)
  if r.returncode or r.stderr or (m!=a.module+'Audit' and r.stdout):
   raise SystemExit('failed or noisy check: '+m)
  if m==a.module+'Audit':
   lines=r.stdout.strip().splitlines()
   if not lines: raise SystemExit('missing axiom audit')
   for line in lines:
    match=re.fullmatch(r"'[^']+' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",line)
    if not match: raise SystemExit('unexpected audit line: '+line)
    if match[1] and set(match[1].split(', '))-{'propext','Classical.choice','Quot.sound'}: raise SystemExit('unapproved axiom')
report.update(exit_status=0,finished=utc(),rebuilt_modules=len(order));save()
