#!/usr/bin/env python3
"""Validate the two bounded rank-decoder fixtures with pinned Lean, one process at a time."""
import hashlib,importlib.util,json,os,re,subprocess,sys
from datetime import datetime,timezone
from pathlib import Path
sys.dont_write_bytecode=True
r=Path(__file__).resolve().parent; base=r.parent/'sharp';w=Path('/workspace/scratch/0cb2449a39b6');g=r.parents[1]/'generator';build=w/'audit/rank-packing-build';build.mkdir(exist_ok=True)
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
f=json.loads((r/'fixtures.json').read_text())
assert sha(r/'RankPacking.lean')==f['decoder_sha256']
for name,val in (f['upstream_fixtures']|f['python_generator_sources']).items():assert sha(g/name)==val
for row in f['fixtures']:assert sha(r/(row['label']+'.lean'))==row['source_sha256']
spec=importlib.util.spec_from_file_location('runner',base/'check_pilot.py');runner=importlib.util.module_from_spec(spec);spec.loader.exec_module(runner)
env=dict(os.environ); env['LEAN_PATH']=':'.join(map(str,[build,w/'audit/seven-strong-data-build',w/'audit/seven-data-split-build',w/'audit/seven-sharp-build',w/'audit/fermat-composite-build']))+':'+env.get('LEAN_PATH','')
rows=[]
for module in ['RankPacking','V9Eight','Legacy15']:
 row=runner.compile_one(r/(module+'.lean'),build,env,2048,120);rows.append(row)
 print(json.dumps({k:row[k] for k in ['module','exit_status','elapsed_seconds','peak_rss_kib','stdout','stderr']}),flush=True)
 if row['exit_status'] or row['forbidden_tokens_outside_comments'] or not row['source_unchanged_during_compile']:break
text='\n'.join(row['stdout'] for row in rows)
reports=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",text);free=re.findall(r"'([^']+)' does not depend on any axioms",text)
unknown=sorted({a.strip() for _,deps in reports for a in deps.split(',') if a.strip() not in {'propext','Classical.choice','Quot.sound'}})
expected={'SevenHigh.RankPilot.'+label+'.'+key for label in ['V9Eight','Legacy15'] for key in ['consumed','exactTrace','checked']}
passed=len(rows)==3 and all(x['exit_status']==0 and not x['timed_out'] and not x['forbidden_tokens_outside_comments'] and x['source_unchanged_during_compile'] for x in rows) and not unknown and {n for n,_ in reports}|set(free)==expected
receipt={'status':'PASS' if passed else 'FAIL','completed_utc':datetime.now(timezone.utc).isoformat(),'lean_version':subprocess.check_output(['lean','--version'],text=True,env=env).strip(),'commands':rows,'axiom_reports':reports,'unapproved_axioms':unknown,'driver_sha256':sha(Path(__file__)),'fixtures_manifest_sha256':sha(r/'fixtures.json'),'strong_data_receipt_sha256':sha(base/'strong_staging/data.receipt.json'),'dependency_object_sha256':{str(p):sha(p) for p in [w/'audit/seven-strong-data-build/SevenHighStrongData.olean',w/'audit/seven-data-split-build/SharpPacking.olean',w/'audit/seven-data-split-build/SevenHighData.olean']},'formal_conjectures_commit':'9097e2f90e66d2f6244209cb1c07f7120d17ec53','mathlib_commit':'0df444a360eaa60ab8c11dca51a86af692955474','scope':'Exact ordinary Strong checker on two bounded rank-reconstructed High trees. Not a proof of the full v9 checker, root, or catalog target.'}
(r/'rank.receipt.json').write_text(json.dumps(receipt,indent=2)+'\n');raise SystemExit(0 if passed else 1)
