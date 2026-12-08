"""Replay the original modular finite-bound theorem on its pinned native toolchain."""
import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time

parser=argparse.ArgumentParser()
parser.add_argument('--stage',type=Path,required=True)
parser.add_argument('--output',type=Path,required=True)
parser.add_argument('--mathlib',type=Path,required=True)
parser.add_argument('--lean-bin',type=Path,required=True)
parser.add_argument('--cache-project',type=Path)
parser.add_argument('--resume',action='store_true')
args=parser.parse_args()
stage=args.stage.resolve(); out=args.output.resolve(); out.mkdir(parents=True,exist_ok=True)
logs=out/'logs';logs.mkdir(exist_ok=True)
env=dict(os.environ,PATH=str(args.lean_bin.resolve())+os.pathsep+os.environ['PATH'],LEAN_NUM_THREADS='1')
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()
version=subprocess.check_output(['lean','--version'],env=env,text=True).strip()
if '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' not in version:raise ValueError(version)
mathlib=args.mathlib.resolve()
rev=subprocess.check_output(['git','-C',str(mathlib),'rev-parse','HEAD'],text=True).strip()
if rev!='0df444a360eaa60ab8c11dca51a86af692955474':raise ValueError(rev)
if args.cache_project:
    project=args.cache_project.resolve()
    packages=project/'.lake/packages'
    assert (packages/'mathlib').resolve()==mathlib
    entries=json.loads((project/'lake-manifest.json').read_text())['packages']
    library_paths=[str((packages/p['name']/'.lake/build/lib/lean').resolve()) for p in entries]
else:
    path=subprocess.check_output(['lake','env','printenv','LEAN_PATH'],cwd=mathlib,env=env,text=True).strip()
    library_paths=[str((mathlib/x).resolve()) for x in path.split(os.pathsep) if x]
env['LEAN_PATH']=os.pathsep.join([str(stage),*library_paths])
order=(stage/'order.txt').read_text().splitlines()
receipt_path=out/'native-receipt.json'
if args.resume and receipt_path.exists(): receipt=json.loads(receipt_path.read_text())
else: receipt={'lean':version,'mathlib':rev,'began_utc':now(),'status':'in progress','coverage':'The finite proof, its complete two supplier path files, and the 133-case certificate table are original modules. Canonical parent and Repeated53Levels declarations are the verbatim subsets staged by the author’s pinned native CI source-preparation script.','source_sha256':{},'compiled':{},'audits':{},'kernel':{}}
def save():
    tmp=receipt_path.with_suffix('.tmp')
    tmp.write_text(json.dumps(receipt,indent=2,ensure_ascii=False)+'\n')
    tmp.replace(receipt_path)
def run(group,name,cmd,artifact=None):
    section=receipt[group];logname=f"{group}-{name.replace('/','.')}.log"
    record=section.get(name,{})
    if args.resume and record.get('exit_code')==0 and (not artifact or artifact.exists() and record.get('object_sha256')==sha(artifact)):
        return
    log=logs/logname
    if log.exists() and record.get('exit_code') is not None and record.get('exit_code')!=0:
        suffix=record['started_utc'].replace(':','-')
        log.replace(log.with_name(log.name+'.previous-'+suffix))
    rec={'command':cmd,'started_utc':now(),'log':'logs/'+logname}
    section[name]=rec;save()
    t0=time.monotonic()
    with log.open('wb') as stream:
        p=subprocess.Popen(cmd,cwd=stage,env=env,stdout=stream,stderr=subprocess.STDOUT); peak=0
        while p.poll() is None:
            try: peak=max(peak,int(next(line.split()[1] for line in Path(f'/proc/{p.pid}/status').read_text().splitlines() if line.startswith('VmRSS:'))))
            except (FileNotFoundError,StopIteration,ProcessLookupError): pass
            time.sleep(0.6)
    rec.update(exit_code=p.returncode,elapsed_seconds=round(time.monotonic()-t0,2),max_sampled_rss_kib=peak,log_sha256=sha(log))
    if artifact and p.returncode==0:rec['object_sha256']=sha(artifact)
    print(group,name,p.returncode,rec['elapsed_seconds'],flush=True); save()
    if p.returncode: 
        receipt['status']='failed at '+group+' '+name;save()
        raise SystemExit(p.returncode)
    return log
for name in order:
    src=stage/(name+'.lean'); receipt['source_sha256'][name]=sha(src)
    run('compiled',name,['lean','-j1','-DwarningAsError=true','-o',name+'.olean',name+'.lean'],stage/(name+'.olean'))
audit='Finite133Audit'
theorems=['BinaryResidualFiniteBound.prime_gt_4096','BinaryResidualFiniteBound.prime_gt_4096_of_three','BinaryResidualFiniteBound.sixty_five_dvd_of_three','BinaryResidualTripleExclusions.exclusions']
(stage/(audit+'.lean')).write_text('import BinaryResidualFiniteBound\n'+'\n'.join('#print axioms '+t for t in theorems)+'\n')
run('audits',audit,['lean','-j1','-DwarningAsError=true',audit+'.lean'])
audit_lines=(logs/f'audits-{audit}.log').read_text().splitlines()
for t in theorems:
    assert any(t in l and '[propext, Classical.choice, Quot.sound]' in l for l in audit_lines),(t,audit_lines)
for name in order:
    module=name.replace('/','.').replace('.1052','.\u00ab1052\u00bb')
    run('kernel',name,['leanchecker','-v',module])
receipt['status']='passed';receipt['completed_utc']=now();save()
