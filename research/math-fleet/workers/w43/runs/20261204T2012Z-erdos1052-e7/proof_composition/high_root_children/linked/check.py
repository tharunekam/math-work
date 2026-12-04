"""Check linked modules against source-bound computation and record declared imports."""
import argparse
from datetime import datetime, timezone
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess

parser = argparse.ArgumentParser()
parser.add_argument('module', choices=['SevenAfterFiveData','SevenHighStrongLinked','InitialLinked','SiblingsLinked'])
args = parser.parse_args()
root = Path(__file__).resolve().parent
workspace = next(p for p in root.parents if (p/'lean-env/environment.sh').exists())
output = workspace/'audit/linked-strong-build'
output.mkdir(exist_ok=True)
spec = importlib.util.spec_from_file_location('runner',root.parents[1]/'sharp/check_pilot.py')
runner = importlib.util.module_from_spec(spec)
spec.loader.exec_module(runner)
sha = runner.sha
paths = [output] + [workspace/'audit'/name for name in ['high-root-children-data','eleven-siblings-data','high-root-siblings','seven-strong-data-build','seven-data-split-build','seven-sharp-build','fermat-composite-build']] + [workspace/'lean-env/w43-bridge/build']
env = dict(os.environ)
env['LEAN_PATH'] = ':'.join(map(str,paths))+':'+env['LEAN_PATH']
source = root/(args.module+'.lean')
narrow = args.module=='SevenAfterFiveData'
imported = {}
for name in re.findall(r'^import (\S+)$',source.read_text(),re.M):
    obj = next((d/(name+'.olean') for d in paths if (d/(name+'.olean')).is_file()),None)
    if obj is None:
        raise FileNotFoundError('Unbuilt direct dependency '+name)
    imported[name]=sha(obj)
row = runner.compile_one(source,output,env,2048 if narrow else 6144,160 if narrow else 1200)
reports = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",row['stdout'])
unknown = {a.strip() for _,deps in reports for a in deps.split(',') if a.strip() not in {'propext','Quot.sound','Classical.choice'}}
expected = set(re.findall(r'^#print axioms (\S+)$',source.read_text(),re.M))
passed = row['exit_status']==0 and not row['timed_out'] and not row['forbidden_tokens_outside_comments'] and row['source_unchanged_during_compile'] and not unknown and {n for n,_ in reports}==expected
receipt = {'status':'PASS' if passed else 'FAIL','completed_utc':datetime.now(timezone.utc).isoformat(),'lean_version':subprocess.check_output(['lean','--version'],text=True,env=env).strip(),'command':row,'axiom_reports':reports,'unapproved_axioms':sorted(unknown),'direct_import_objects_sha256':imported,'source_binding_sha256':sha(root/'binding.json'),'driver_sha256':sha(Path(__file__)),'exact_catalog_target_proved':False}
out = root/(args.module+'.receipt.json')
if out.exists() and json.loads(out.read_text())['status']!='PASS':
    previous=json.loads(out.read_text())['completed_utc'].replace(':','-')
    out.rename(out.with_name(args.module+'.failed.'+previous+'.json'))
tmp = out.with_suffix('.tmp')
tmp.write_text(json.dumps(receipt,indent=2)+'\n')
tmp.replace(out)
print(args.module,receipt['status'],row['elapsed_seconds'],row['peak_rss_kib'],len(reports),'axiom reports',flush=True)
if not passed:print(row['stdout'][-5000:],row['stderr'][-1000:],flush=True)
raise SystemExit(0 if passed else 1)
