"""Rebuild the complete classification theorems for exactly the generated model rows."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shlex
import subprocess

p=argparse.ArgumentParser(description=__doc__)
p.add_argument('lean',type=Path)
p.add_argument('pages',type=Path)
p.add_argument('dependencies',type=Path)
p.add_argument('--stdlib',type=Path,help='an optional local mirror of the same release standard library')
args=p.parse_args()
kernel=args.lean.resolve()
out=args.pages.resolve()
version=subprocess.check_output([str(kernel),'--version'],text=True)
assert '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version
leanpath=os.pathsep.join(['.',str(args.dependencies.resolve())]+([str(args.stdlib.resolve())] if args.stdlib else []))
rows=json.loads((out/'palette-pages.json').read_bytes())
checked=[]
for record in rows:
    name=record['module']
    assert sha256((out/(name+'.lean')).read_bytes()).hexdigest()==record['source_sha256']
    cmd=[str(kernel),'-j1','-DElab.async=false','-DwarningAsError=true',
         '--json','-o',name+'.olean',name+'.lean']
    (out/(name+'.command')).write_text('LEAN_PATH='+shlex.quote(leanpath)+' '+shlex.join(cmd)+'\n')
    result=subprocess.run(cmd,cwd=out,env={**os.environ,'LEAN_PATH':leanpath},capture_output=True)
    (out/(name+'.stdout')).write_bytes(result.stdout)
    (out/(name+'.stderr')).write_bytes(result.stderr)
    (out/(name+'.exit')).write_text(str(result.returncode)+'\n')
    assert result.returncode==0 and not result.stderr,(name,result.returncode,result.stdout[:800],result.stderr[:400])
    messages=[json.loads(l) for l in result.stdout.splitlines()]
    assert len(messages)==1 and messages[0]['severity']=='information'
    audit=messages[0]['data']
    match=re.fullmatch("'"+re.escape(name)+r"\.covers' depends on axioms: \[([^\]]+)\]",audit)
    assert match and set(match.group(1).split(', '))<={'propext','Classical.choice','Quot.sound'}
    checked.append(dict(**record,axiom_report=audit,exit=0))
    print(name,record['records'],flush=True)
(out/'palette-receipt.json').write_text(json.dumps({'compiler':version,'pages':checked},indent=2)+'\n')
