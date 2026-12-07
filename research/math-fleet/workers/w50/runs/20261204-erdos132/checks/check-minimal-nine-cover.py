"""Check all algebra-free source-word restrictions and the integer dual packets."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

root=Path(os.environ['GITHUB_WORKSPACE'])
src=root/'evidence'/'research/math-fleet/workers/w50/runs/20261204-erdos132/certificates/nine-anchor-unrestricted/congruence'
out=root/'finite-cover-results'
out.mkdir(exist_ok=True)
work=root/'finite-cover-kernel'
work.mkdir(exist_ok=True)
modules=['NineQuartetCensus','ExtremalCore289','ExtremalCore489','NineCoreCover']+[f'NineCoreCoverPage{i:02}' for i in range(14)]+['MinimalNineCover']+[f'MinimalNineCover{i:02}' for i in range(19)]+['MinimalNineCoverBank','TwoChartExtrema','TwoChartExtremaBank','RegularThirteenWords']
report={'source':subprocess.check_output(['git','-C',str(root/'evidence'),'rev-parse','HEAD'],text=True).strip(),'version':subprocess.check_output(['lean','--version'],text=True).strip(),'modules':{}}
env=os.environ.copy()
env['LEAN_PATH']=str(work)+os.pathsep+env.get('LEAN_PATH','')
failed=set()
for module in modules:
    path=(src.parent/'graded-local' if module=='NineQuartetCensus' else src)/(module+'.lean')
    text=path.read_text()
    dependencies=set(re.findall(r'^import (\w+)',text,re.M))
    if failed & dependencies:
        failed.add(module)
        report['modules'][module]={'status':'BLOCKED','failed':sorted(failed & dependencies)}
        continue
    shutil.copyfile(path,work/path.name)
    command=['lean','-j1','-o',module+'.olean',path.name]
    check=subprocess.run(command,cwd=work,env=env,stderr=subprocess.STDOUT,stdout=subprocess.PIPE)
    log=check.stdout.decode('utf-8',errors='replace')
    print(module,check.returncode,log,flush=True)
    (out/(module+'.log')).write_text(log)
    printed={k:[a.strip() for a in v.split(',') if a.strip()] for k,v in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",log)}
    printed.update({k:[] for k in re.findall(r"'([^']+)' does not depend on any axioms",log)})
    passed=(check.returncode==0 and 'sorryAx' not in log and 'uses `sorry`' not in log and len(printed)==text.count('#print axioms') and all(set(a)<={'propext','Quot.sound','Classical.choice'} for a in printed.values()))
    if not passed: failed.add(module)
    report['modules'][module]={'status':'PASS' if passed else 'FAIL','command':command,'sha256':hashlib.sha256(path.read_bytes()).hexdigest(),'exit':check.returncode,'axioms':printed}
    (out/'receipt.json').write_text(json.dumps(report,indent=2)+'\n')
sys.exit(bool(failed))
