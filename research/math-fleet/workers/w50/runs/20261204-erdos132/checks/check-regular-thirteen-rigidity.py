"""Replay the focused Init checks and the complex-plane regular-path proof with the stock kernel."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

project = Path.cwd()
workspace = Path(os.environ['GITHUB_WORKSPACE'])
source = workspace / 'evidence' / 'research/math-fleet/workers/w50/runs/20261204-erdos132/certificates/nine-anchor-unrestricted'
modules = [
    ('graded-local', 'NineQuartetCensus'),
    ('graded-local', 'FiveQuartets'),
    ('', 'NineQuartetCensusSound'),
    ('', 'NineQuartetTenCover'),
    ('graded-local', 'FiveQuartetCovers'),
    ('congruence', 'RegularThirteenWords'),
    ('congruence', 'RegularPathRigidity'),
    ('congruence', 'RegularCircleCentroid'),
    ('congruence', 'RegularCycleClosure'),
    ('congruence', 'RegularThirteenPhysical'),
]
files = {n: source / folder / (n + '.lean') for folder, n in modules}
imports = {n: re.findall(r'^import ([\w.]+)', f.read_text(), re.M) for n,f in files.items()}
if sys.argv[1] == 'cache':
    required = sorted({m for v in imports.values() for m in v if m.startswith('Mathlib.')})
    subprocess.run(['lake','exe','cache','get',*required], check=True)
    pin = subprocess.check_output(['git','-C','.lake/packages/mathlib','rev-parse','HEAD'], text=True).strip()
    if pin != '0df444a360eaa60ab8c11dca51a86af692955474':
        raise ValueError('unexpected Mathlib commit ' + pin)
    sys.exit(0)
results=workspace/'regular-results'
results.mkdir(exist_ok=True)
report={'lean':subprocess.check_output(['lean','--version'],text=True).strip(),'source':subprocess.check_output(['git','-C',str(workspace/'evidence'),'rev-parse','HEAD'],text=True).strip(),'modules':{}}
failed=set()
env=os.environ.copy()
env['LEAN_PATH']=str(project)+os.pathsep+env.get('LEAN_PATH','')
for name,sourcefile in files.items():
    missing=failed.intersection(imports[name])
    if missing:
        failed.add(name)
        report['modules'][name]={'status':'BLOCKED','imports':sorted(missing)}
        continue
    local=Path(name+'.lean')
    shutil.copyfile(sourcefile,local)
    command=['lean','-j1','-o',name+'.olean',name+'.lean']
    print('+ '+' '.join(command),flush=True)
    run=subprocess.run(command,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    raw=run.stdout.decode('utf-8',errors='replace')
    print(raw,flush=True)
    (results/(name+'.log')).write_text(raw)
    ax={label:[a.strip() for a in v.split(',') if a.strip()] for label,v in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",raw)}
    ax.update({label:[] for label in re.findall(r"'([^']+)' does not depend on any axioms",raw)})
    ok=(run.returncode==0 and 'sorryAx' not in raw and 'uses `sorry`' not in raw and all(set(v)<={'propext','Quot.sound','Classical.choice'} for v in ax.values()))
    if '#print axioms' in local.read_text() and not ax: ok=False
    if not ok: failed.add(name)
    report['modules'][name]={'status':'PASS' if ok else 'FAIL','command':command,'exit_code':run.returncode,'sha256':hashlib.sha256(local.read_bytes()).hexdigest(),'axioms':ax}
    (results/'receipt.json').write_text(json.dumps(report,indent=2)+'\n')
sys.exit(bool(failed))
