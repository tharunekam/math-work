#!/usr/bin/env python3
"""Verify each closed sibling chunk separately and persist every completed receipt."""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,importlib.util,json,os,re,subprocess,sys
sys.dont_write_bytecode=True
r=Path(__file__).resolve().parent;w=Path('/workspace/scratch/0cb2449a39b6');b=w/'audit/high-root-siblings';b.mkdir(exist_ok=True);out=r/'receipts';out.mkdir(exist_ok=True)
spec=importlib.util.spec_from_file_location('runner',r.parents[1]/'sharp/check_pilot.py');m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();env=dict(os.environ);env['LEAN_PATH']=':'.join(map(str,[b,w/'audit/seven-strong-data-build',w/'audit/seven-data-split-build',w/'audit/seven-sharp-build',w/'audit/fermat-composite-build']))+':'+env['LEAN_PATH'];version=subprocess.check_output(['lean','--version'],text=True,env=env).strip();plans=json.loads((r/'plan.json').read_text())
for plan in plans:
 name=plan['name'];source=r/'generated'/(name+'.lean');rp=out/(name+'.json');obj=b/(name+'.olean')
 if rp.exists():
  prior=json.loads(rp.read_text());row=prior['command']
  if prior['status']=='PASS' and row['source_sha256']==sha(source) and obj.exists() and row['olean_sha256']==sha(obj):continue
 row=m.compile_one(source,b,env,2048,120);reports=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",row['stdout']);unknown={x.strip() for _,ds in reports for x in ds.split(',') if x.strip() not in {'propext','Quot.sound','Classical.choice'}}
 expected='SevenHigh.RealSiblings.'+name+'.checked';passed=row['exit_status']==0 and not row['timed_out'] and not row['forbidden_tokens_outside_comments'] and row['source_unchanged_during_compile'] and not unknown and len(reports)==1 and reports[0][0]==expected
 rc={'status':'PASS' if passed else 'FAIL','lean_version':version,'command':row,'checked_name':expected,'axiom_reports':reports,'unapproved_axioms':sorted(unknown),'created_utc':datetime.now(timezone.utc).isoformat(),'driver_sha256':sha(Path(__file__)),'plan_sha256':sha(r/'plan.json'),'strong_data_object_sha256':sha(w/'audit/seven-strong-data-build/SevenHighStrongData.olean'),'real_nodes':plan['real_nodes'],'cut_ids':plan['cuts']};rp.write_text(json.dumps(rc,indent=2)+'\n');print(name,rc['status'],plan['real_nodes'],row['elapsed_seconds'],row['peak_rss_kib'],flush=True)
 if not passed:print(row['stdout'],row['stderr'],flush=True);raise SystemExit(1)
