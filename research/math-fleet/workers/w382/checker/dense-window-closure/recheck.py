"""Recheck the dense-window theorem against the exact checked imports or rebuild their sources."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import subprocess
import tarfile

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('lean',type=Path)
parser.add_argument('out',type=Path)
parser.add_argument('--rebuild-imports',action='store_true')
a=parser.parse_args()
root=Path(__file__).resolve().parent
lean=a.lean.resolve();out=a.out.resolve();out.mkdir(exist_ok=True,parents=True)
m=json.loads((root/'manifest.json').read_bytes())
def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()
archive=root/'exact-imports.tar.gz'
if sha(archive)!=m['archive_sha256']:raise ValueError('archive')
version=subprocess.check_output([str(lean),'--version'],text=True).strip()
if '4.33.1' not in version or '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' not in version or 'x86_64' not in version:raise ValueError(version)
expected={e['module']+suffix for e in m['modules'] for suffix in ['.lean','.olean']}
with tarfile.open(archive) as files:
    entries=files.getmembers()
    if len(entries)!=len(expected) or {f.name for f in entries}!=expected or any(not f.isfile() or '/' in f.name for f in entries):
        raise ValueError('unexpected archive members')
    for item in entries:
        data=files.extractfile(item).read()
        (out/item.name).write_bytes(data)
for e in m['modules']:
    for suffix,field in [('.lean','source_sha256'),('.olean','object_sha256')]:
        if sha(out/(e['module']+suffix))!=e[field]:raise ValueError(e['module'])
env=dict(os.environ,LEAN_PATH=str(out))
if a.rebuild_imports:
    for e in m['modules']:
        n=e['module'];command=[str(lean),'-j1','-o',n+'.olean',n+'.lean']
        with (out/(n+'.rebuild.log')).open('w') as log:result=subprocess.run(command,cwd=out,env=env,stdout=log,stderr=subprocess.STDOUT)
        if result.returncode:raise RuntimeError(n)
        print(n,'rebuilt',flush=True)
name='DenseWindowCeiling45'
source=root/(name+'.lean')
(out/source.name).write_bytes(source.read_bytes())
cmd=[str(lean),'-j1','-DwarningAsError=true','--json','-o',name+'.olean',name+'.lean']
p=subprocess.run(cmd,cwd=out,env=env,capture_output=True,text=True)
(out/'stdout.jsonl').write_text(p.stdout)
r=dict(command=cmd,source_sha256=sha(source),compiler=version,exit_status=p.returncode,stderr=p.stderr,rebuild_imports=a.rebuild_imports,imports_archive_sha256=m['archive_sha256'])
(out/'recheck.json').write_text(json.dumps(r,indent=2)+'\n')
if p.returncode or p.stderr:raise RuntimeError(p.stdout+p.stderr)
audits={}
for line in p.stdout.splitlines():
    d=json.loads(line)
    if d['severity']!='information':raise ValueError(d)
    match=re.fullmatch(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",d['data'].strip())
    if not match:raise ValueError(d)
    names=sorted(x.strip() for x in match[2].split(','))
    if set(names)-{'propext','Classical.choice','Quot.sound'}:raise ValueError(names)
    audits[match[1]]=names
exports={'Erdos142Interval90.DenseWindowCeiling45.'+s for s in ['ceiling','avoids_dense_window','sparse_three']}
if set(audits)!=exports:raise ValueError(audits)
r.update(axioms=audits,object_sha256=sha(out/(name+'.olean')))
(out/'recheck.json').write_text(json.dumps(r,indent=2)+'\n')
print('Accepted all three original signatures',flush=True)
