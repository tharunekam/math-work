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
arg.add_argument('--join',action='store_true',
    help='also check that the previous explicitly verified census proves coverage of every original family')
arg.add_argument('--resume',action='store_true',
    help='reuse only recorded successful builds with matching source, imported objects and output hashes')
arg.add_argument('--memory-retries',type=int,default=0,
    help='retry only externally killed compiler processes without diagnostics')
args=arg.parse_args()
stage=args.stage.resolve(); structural=args.structural.resolve(); kernel=args.kernel.resolve()
info=json.loads((stage/f'indexed-rank-{args.rank}.json').read_bytes())
version=subprocess.check_output([str(kernel),'--version'],text=True)
assert '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version
results=[]
modules=list(info['modules'])
expected_names={key:[value] for key,value in info['audits'].items()}
if args.join:
    n=f'E19IndexedRank{args.rank}'
    modules.append(n+'Coverage')
    expected_names[n+'Coverage']=[n+'.previous_order',n+'.covers']
for name in modules:
    argv=[str(kernel),'-j1','-DElab.async=false','-DwarningAsError=true','--json',
          '-o',name+'.olean',name+'.lean']
    leanpath='.'+os.pathsep+str(structural)
    (stage/(name+'.command')).write_text('LEAN_PATH='+shlex.quote(leanpath)+' '+shlex.join(argv)+'\n')
    source=(stage/(name+'.lean')).read_bytes()
    imports={}
    for imp in re.findall(rb'^import (\w+)\s*$',source,re.M):
        module=imp.decode()
        candidate=stage/(module+'.olean')
        if not candidate.exists():candidate=structural/(module+'.olean')
        if candidate.exists():imports[module]=sha256(candidate.read_bytes()).hexdigest()
    stamp=stage/(name+'.build.json')
    binding={'version':version,'source':sha256(source).hexdigest(),'imports':imports}
    def outputs():
        return {ext:sha256((stage/(name+'.'+ext)).read_bytes()).hexdigest()
                for ext in ['olean','exit','stdout','stderr']}
    reuse=False
    if args.resume and stamp.exists():
        try:reuse=json.loads(stamp.read_text())=={'input':binding,'output':outputs()}
        except FileNotFoundError:pass
    if reuse:
        rc=int((stage/(name+'.exit')).read_text())
    else:
        for attempt in range(args.memory_retries+1):
            with (stage/(name+'.stdout')).open('wb') as stdout,(stage/(name+'.stderr')).open('wb') as stderr:
                rc=subprocess.run(argv,cwd=stage,env={**os.environ,'LEAN_PATH':leanpath},stdout=stdout,stderr=stderr).returncode
            (stage/(name+'.exit')).write_text(str(rc)+'\n')
            if rc not in (-9,137) or any((stage/(name+'.'+ext)).stat().st_size for ext in ['stdout','stderr']):
                break
    msgs=[json.loads(s) for s in (stage/(name+'.stdout')).read_text().splitlines()]
    if rc or (stage/(name+'.stderr')).stat().st_size:
        raise RuntimeError((name,rc,[(m['severity'],m['data'][:460]) for m in msgs[:3]]))
    expected=expected_names.get(name,[])
    assert len(msgs)==len(expected),(name,msgs)
    for declaration,msg in zip(expected,msgs):
        assert msg['severity']=='information' and "'"+declaration+"'" in msg['data']
        match=re.search(r'depends on axioms: \[([^\]]*)\]',msg['data'])
        assert ('does not depend on any axioms' in msg['data'] or
                match and set(match[1].split(', '))<={'propext','Classical.choice','Quot.sound'})
    if not reuse:
        stamp.write_text(json.dumps({'input':binding,'output':outputs()},sort_keys=True)+'\n')
    results.append(dict(module=name,source_sha256=sha256((stage/(name+'.lean')).read_bytes()).hexdigest(),
                        audits=[row['data'] for row in msgs]))
    if expected: print(', '.join(expected),flush=True)
(stage/f'indexed-rank-{args.rank}-receipt.json').write_text(json.dumps(dict(
    version=version,parents=info['parents'],models=info['models'],edges=info['edges'],modules=results
),indent=2)+'\n')
