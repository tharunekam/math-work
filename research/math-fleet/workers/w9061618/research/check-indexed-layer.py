"""Strictly check a bank and every compositional transition in dependency order."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shlex
import subprocess

arg=argparse.ArgumentParser(description=__doc__)
arg.add_argument('kernel',type=Path);arg.add_argument('stage',type=Path)
arg.add_argument('structural',type=Path);arg.add_argument('rank',type=int)
args=arg.parse_args()
stage=args.stage.resolve(); structural=args.structural.resolve(); kernel=args.kernel.resolve()
info=json.loads((stage/f'indexed-rank-{args.rank}.json').read_bytes())
version=subprocess.check_output([str(kernel),'--version'],text=True)
assert '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version
results=[]
for name in info['modules']:
    argv=[str(kernel),'-j1','-DElab.async=false','-DwarningAsError=true','--json',
          '-o',name+'.olean',name+'.lean']
    leanpath='.'+os.pathsep+str(structural)
    (stage/(name+'.command')).write_text('LEAN_PATH='+shlex.quote(leanpath)+' '+shlex.join(argv)+'\n')
    with (stage/(name+'.stdout')).open('wb') as stdout,(stage/(name+'.stderr')).open('wb') as stderr:
        rc=subprocess.run(argv,cwd=stage,env={**os.environ,'LEAN_PATH':leanpath},stdout=stdout,stderr=stderr).returncode
    (stage/(name+'.exit')).write_text(str(rc)+'\n')
    msgs=[json.loads(s) for s in (stage/(name+'.stdout')).read_text().splitlines()]
    if rc or (stage/(name+'.stderr')).stat().st_size:
        raise RuntimeError((name,rc,[(m['severity'],m['data'][:460]) for m in msgs[:3]]))
    expected=info['audits'].get(name)
    assert len(msgs)==int(bool(expected)), (name,msgs)
    for msg in msgs:
        assert msg['severity']=='information' and "'"+expected+"'" in msg['data']
        match=re.search(r'depends on axioms: \[([^\]]*)\]',msg['data'])
        assert match and set(match[1].split(', '))<={'propext','Classical.choice','Quot.sound'}
    results.append(dict(module=name,source_sha256=sha256((stage/(name+'.lean')).read_bytes()).hexdigest(),
                        audits=[row['data'] for row in msgs]))
    if expected: print(expected,flush=True)
(stage/f'indexed-rank-{args.rank}-receipt.json').write_text(json.dumps(dict(
    version=version,parents=info['parents'],models=info['models'],edges=info['edges'],modules=results
),indent=2)+'\n')
