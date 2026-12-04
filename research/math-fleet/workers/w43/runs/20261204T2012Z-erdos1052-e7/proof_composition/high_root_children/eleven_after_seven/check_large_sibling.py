"""Check generated 17-sibling chunks sequentially; resume from source-bound receipts."""
import argparse
from datetime import datetime, timezone
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess

parser = argparse.ArgumentParser()
parser.add_argument('--max-new', type=int)
args = parser.parse_args()
root = Path(__file__).resolve().parent
work = next(p for p in root.parents if (p/'lean-env/environment.sh').exists())
out = work/'audit/large-seventeen'
out.mkdir(exist_ok=True)
evidence = root/'prime17/receipts'
evidence.mkdir(exist_ok=True)
plan_file = root/'prime17/plan.json'
plan = json.loads(plan_file.read_text())
spec = importlib.util.spec_from_file_location('runner',root.parents[1]/'sharp/check_pilot.py')
runner = importlib.util.module_from_spec(spec)
spec.loader.exec_module(runner)
sha = runner.sha
search = [out]+[work/'audit'/p for p in ['seven-strong-data-build','seven-data-split-build','seven-sharp-build','fermat-composite-build']]
env=dict(os.environ)
env['LEAN_PATH']=':'.join(map(str,search))+':'+env['LEAN_PATH']
version=subprocess.check_output(['lean','--version'],text=True,env=env).strip()
source_binding = {'driver_sha256':sha(Path(__file__)),'generator_sha256':sha(root/'build_large_sibling.py'),'plan_sha256':sha(plan_file),'strong_data_object_sha256':sha(search[1]/'SevenHighStrongData.olean')}
new = 0
for chunk in plan['chunks']:
    name=chunk['module']
    src=root/'prime17/data'/(name+'.lean')
    assert sha(src)==chunk['sha256']
    obj=out/(name+'.olean')
    rc=evidence/(name+'.json')
    if rc.exists():
        prev=json.loads(rc.read_text())
        if prev['status']=='PASS' and prev['source_binding']==source_binding and prev['command']['source_sha256']==sha(src) and obj.exists() and prev['command']['olean_sha256']==sha(obj):
            continue
        stamp=prev['completed_utc'].replace(':','-')
        rc.rename(rc.with_suffix('.prior.'+stamp+'.json'))
    if args.max_new is not None and new >= args.max_new:
        break
    row=runner.compile_one(src,out,env,2400,240)
    expected='SevenHigh.ElevenLargeSibling.'+name+'.checked'
    reports=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",row['stdout'])
    unknown={a.strip() for _,deps in reports for a in deps.split(',') if a.strip() not in {'propext','Quot.sound','Classical.choice'}}
    passed=row['exit_status']==0 and not row['timed_out'] and not row['forbidden_tokens_outside_comments'] and row['source_unchanged_during_compile'] and not unknown and {n for n,_ in reports}=={expected}
    data={'status':'PASS' if passed else 'FAIL','completed_utc':datetime.now(timezone.utc).isoformat(),'lean_version':version,'command':row,'source_binding':source_binding,'real_nodes':chunk['nodes'],'holes':chunk['cuts'],'axiom_reports':reports,'unapproved_axioms':sorted(unknown)}
    temp=rc.with_suffix('.tmp')
    temp.write_text(json.dumps(data,indent=2)+'\n')
    temp.replace(rc)
    print(name,data['status'],chunk['nodes'],row['elapsed_seconds'],row['peak_rss_kib'],flush=True)
    new += 1
    if not passed:
        print(row['stdout'][-2200:],row['stderr'][-500:],flush=True)
        raise SystemExit(1)
