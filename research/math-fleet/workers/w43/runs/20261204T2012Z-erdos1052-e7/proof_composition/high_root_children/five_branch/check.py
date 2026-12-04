#!/usr/bin/env python3
"""Check either the narrow computational copy or the full verified Strong application."""
from datetime import datetime,timezone
from pathlib import Path
import argparse,hashlib,importlib.util,json,os,re,subprocess,sys
sys.dont_write_bytecode=True
parser=argparse.ArgumentParser();parser.add_argument('phase',choices=['data','sound']);args=parser.parse_args()
r=Path(__file__).resolve().parent;run=r.parents[2];w=Path('/workspace/scratch/0cb2449a39b6');b=w/'audit'/('high-root-children-'+args.phase);b.mkdir(exist_ok=True)
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
spec=importlib.util.spec_from_file_location('runner',r.parents[1]/'sharp/check_pilot.py');m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
env=dict(os.environ);split=w/'audit/seven-data-split-build';original=w/'audit/seven-sharp-build';strong=w/'audit/seven-strong-data-build';fermat=w/'audit/fermat-composite-build';bridge=w/'lean-env/w43-bridge/build'
paths=[b,strong,split,original,fermat] if args.phase=='data' else [b,original,fermat,bridge]
env['LEAN_PATH']=':'.join(map(str,paths))+':'+env['LEAN_PATH']
module='FiveChildrenData' if args.phase=='data' else 'FiveChildrenSound';source=r/(module+'.lean');mem,timeout=(2048,60) if args.phase=='data' else (6144,750)
row=m.compile_one(source,b,env,mem,timeout);allowed={'propext','Quot.sound','Classical.choice'};reports=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",row['stdout']);free=re.findall(r"'([^']+)' does not depend on any axioms",row['stdout']);unknown={a.strip() for _,ds in reports for a in ds.split(',') if a.strip() not in allowed}
names=['five_children','eleven_after_five_checked','five_checked']+(['eleven_after_five_excluded','five_extends_seven','initial_extends_five_seven','initial_forces_seven'] if args.phase=='sound' else [])
expected={'SevenHigh.InitialChildren.'+n for n in names};passed=row['exit_status']==0 and not row['timed_out'] and not row['forbidden_tokens_outside_comments'] and row['source_unchanged_during_compile'] and not unknown and ({n for n,_ in reports}|set(free))==expected
receipt={'status':'PASS' if passed else 'FAIL','completed_utc':datetime.now(timezone.utc).isoformat(),'lean_version':subprocess.check_output(['lean','--version'],text=True,env=env).strip(),'command':row,'axiom_reports':reports,'axiom_free_reports':free,'unapproved_axioms':sorted(unknown),'driver_sha256':sha(Path(__file__)),'model_observation_sha256':sha(r/'root_model.json'),'search_checkpoint_sha256':sha(r/'child_11/checkpoint.json'),'strong_source_sha256':sha(run/'optimized/SevenHighStrong.lean'),'strong_original_receipt_sha256':sha(run/'optimized/SevenHighStrong.compile.receipt.json'),'imported_strong_object_sha256':sha((strong/'SevenHighStrongData.olean') if args.phase=='data' else (original/'SevenHighStrong.olean')),'full_initial_certificate_proved':False}
(r/(args.phase+'.receipt.json')).write_text(json.dumps(receipt,indent=2)+'\n');print(json.dumps({k:row[k] for k in ['exit_status','elapsed_seconds','peak_rss_kib','stdout','stderr']}),flush=True);raise SystemExit(0 if passed else 1)
