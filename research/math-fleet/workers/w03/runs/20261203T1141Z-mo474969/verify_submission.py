import datetime
import hashlib
import json
import os
import pathlib
import re
import subprocess

root=pathlib.Path(__file__).resolve().parent
runtime=pathlib.Path('/workspace/scratch/9b970b7031c0/lean-runtime')
formal=runtime/'formal'
lock=pathlib.Path('/workspace/scratch/5e79e4361529/fleet-math-work/research/math-fleet/tools/runtime_lock.sh')
stage=root/'integration/stage'
(stage/'OMAStatements').mkdir(parents=True,exist_ok=True)
statement=root/'submission/statements/mo-474969.lean'
proof=root/'submission/proofs/mo-474969.lean'
assert re.findall(r'\bsorry\b', statement.read_text())==['sorry']
assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|partial)\b', proof.read_text())
staged_statement=stage/'OMAStatements/S_mo_474969.lean'
staged_statement.write_bytes(statement.read_bytes())
staged_proof=stage/'SubmittedProof.lean'
staged_proof.write_bytes(proof.read_bytes())
guard='\n\nexample : type_of% @_root_.OMA.S_mo_474969.main := _root_.OMA.solution\n#print axioms _root_.OMA.solution\n#check _root_.OMA.solution\n'
guarded=stage/'GuardedProof.lean'
guarded.write_bytes(proof.read_bytes()+guard.encode())
paths=[stage]+[p/'.lake/build/lib/lean' for p in sorted((formal/'.lake/packages').iterdir()) if p.is_dir()]+[formal/'.lake/build/lib/lean']
env=os.environ.copy()
env['LEAN_PATH']=':'.join(map(str,paths))
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def run(mode,args,log,writable=False):
    cmd=['bash',str(lock),mode,str(runtime),'--','bwrap','--die-with-parent','--ro-bind','/','/','--dev-bind','/dev','/dev','--proc','/proc','--tmpfs','/tmp']
    if writable:cmd+=['--bind',str(stage),str(stage)]
    cmd += [str(runtime/'toolchain/bin/lean')]+args
    p=subprocess.run(cmd,cwd=stage,env=env,capture_output=True,text=True,timeout=180)
    log.write_text(p.stdout+p.stderr)
    r={'command':cmd,'cwd':str(stage),'lock_mode':mode,'exit_code':p.returncode,
       'stdout':p.stdout,'stderr':p.stderr,'log':str(log.relative_to(root)),'log_sha256':sha(log)}
    if p.returncode:raise RuntimeError(json.dumps(r))
    return r
version=run('shared',['--version'],root/'integration/version.log')
statement_run=run('exclusive',['-o','OMAStatements/S_mo_474969.olean','OMAStatements/S_mo_474969.lean'],root/'integration/statement-check.log',True)
proof_run=run('shared',['SubmittedProof.lean'],root/'integration/submission-proof-check.log')
guard_run=run('shared',['GuardedProof.lean'],root/'integration/submission-guard-check.log')
match=re.search(r"'OMA.solution' depends on axioms: \[([^\]]*)\]",guard_run['stdout'])
assert match,guard_run['stdout']
axioms=[x.strip() for x in match.group(1).split(',') if x.strip()]
assert set(axioms)<=set(['propext','Classical.choice','Quot.sound'])
assert sha(staged_statement)==sha(statement) and sha(staged_proof)==sha(proof)
receipt={'checked_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'status':'standalone_kernel_verified_exact_proposed_statement_and_proof',
    'official_oma_verdict':None,'catalog_admitted':False,'upstream_pr':None,'merged':False,
    'target':'mo-474969','statement_declaration':'OMA.S_mo_474969.main',
    'solution_declaration':'OMA.solution','axioms':axioms,
    'statement':{'path':str(statement.relative_to(root)),'sha256':sha(statement),'bytes':statement.stat().st_size},
    'proof':{'path':str(proof.relative_to(root)),'sha256':sha(proof),'bytes':proof.stat().st_size},
    'guard':{'path':str(guarded.relative_to(root)),'sha256':sha(guarded),'original_prefix_bytes':proof.stat().st_size,'suffix':guard},
    'runtime':{'root':str(runtime),'version':version['stdout'].strip(),
      'lake_manifest_sha256':sha(formal/'lake-manifest.json'),'mathlib_git_head':subprocess.check_output(['git','-C',str(formal/'.lake/packages/mathlib'),'rev-parse','HEAD'],text=True).strip()},
    'checks':{'version':version,'statement':statement_run,'proof':proof_run,'guard':guard_run},
    'limits':'This is a kernel check of an unregistered proposed target, not the original project checker accepting a registered target. Proposal admission and statement merge must precede proof submission.'}
(root/'integration/KERNEL_RECEIPT.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps({k:receipt[k] for k in ['checked_at','status','axioms','statement','proof']}))
