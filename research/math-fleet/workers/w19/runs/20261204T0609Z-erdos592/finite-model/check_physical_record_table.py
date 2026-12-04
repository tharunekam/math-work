"""Compile two owned modules under the fleet runtime lock; emit a scope-bound receipt."""
from pathlib import Path
import subprocess,hashlib,datetime,os,json,re
base=Path(__file__).resolve().parent
verifier=base.parents[1]/'lean-verifier'
runtime=Path('/workspace/scratch/993f2fea07fd/lean-env')
lean=runtime/'lean-4.33.1-linux/bin/lean'
lock=Path('/workspace/scratch/993f2fea07fd/resume-20261203T2156Z/tools/runtime_lock.sh')
cache=Path('/tmp/w19-plain-finish-32a809a87589')
cache.mkdir(exist_ok=True)
fc=runtime/'formal-conjectures'
paths=[cache,Path('/tmp/w19-predicted-header-32a809a87589'),verifier/'scratch-modules/out',verifier/'fc/.lake/build/lib/lean',fc/'.lake/build/lib/lean']
paths+=sorted((fc/'.lake/packages').glob('*/.lake/build/lib/lean'))
env=os.environ.copy()
env['LEAN_PATH']=':'.join(map(str,(p for p in paths if p.exists())))
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
records=[]
for mod in ('W19PhysicalRecordTable','W19PhysicalRecordTableAudit'):
    source=base/(mod+'.lean')
    assert not re.search(r'\b(sorry|admit|axiom)\b',source.read_text())
    source_hash=sha(source)
    args=[str(lean),'-j1','-R','.', '-o',str(cache/(mod+'.olean')),source.name]
    cmd=['bash',str(lock),'shared',str(runtime),'--',*args]
    start=datetime.datetime.now(datetime.timezone.utc).isoformat()
    p=subprocess.run(cmd,cwd=base,env=env,capture_output=True,text=True)
    assert sha(source)==source_hash, 'File changed during Lean compilation: '+str(source)
    rec={'source':source.name,'sha256':source_hash,'command':cmd,'started_utc':start,'exit_status':p.returncode,'stdout':p.stdout,'stderr':p.stderr}
    print(json.dumps(rec),flush=True)
    if p.returncode:
        raise SystemExit(p.returncode)
    records.append(rec)
out={'scope':'Every increasing original height-three root read is encoded by a positive table of block leaf counts, including an empty root. Its original Architect digits are exactly the raw top quota and decremented interior quotas, and its true cut count is the sum of the table entries.',
     'lean':subprocess.check_output([str(lean),'--version'],text=True).strip(),
     'mathlib':'0df444a360eaa60ab8c11dca51a86af692955474','formal_conjectures':'9097e2f90e66d2f6244209cb1c07f7120d17ec53',
     'accepted_591_source_commit':'618a8ba165fb9d0097808c5bf546444d1790f289',
     'dependency_W19ObservedQuota_source_sha256':sha(base/'W19ObservedQuota.lean'),'dependency_W19ShapeCodec_source_sha256':sha(base/'W19ShapeCodec.lean'),'dependency_W19GamePrediction_source_sha256':sha(verifier/'scratch-modules/W19GamePrediction.lean'),'dependency_W19PlainFinish_source_sha256':sha(base/'W19PlainFinish.lean'),'dependency_W19FinishTransfer_source_sha256':sha(base/'W19FinishTransfer.lean'),'dependency_W19CursorTransfer_source_sha256':sha(base/'W19CursorTransfer.lean'),'dependency_W19MarkedCuts_source_sha256':sha(base/'W19MarkedCuts.lean'),'dependency_W19ControlShape_source_sha256':sha(base/'W19ControlShape.lean'),
     'dependency_W19PhysicalTrace_source_sha256':sha(base/'W19PhysicalTrace.lean'),'dependency_W19ScriptHeader_source_sha256':sha(base/'W19ScriptHeader.lean'),'dependency_W19DormantTransfer_source_sha256':sha(base/'W19DormantTransfer.lean'),'dependency_W19CausalCursor_source_sha256':sha(base/'W19CausalCursor.lean'),'dependency_W19NestedFirstCut_source_sha256':sha(base/'W19NestedFirstCut.lean'),'dependency_W19PositiveRightQuota_source_sha256':sha(base/'W19PositiveRightQuota.lean'),'dependency_W19FirstFullRound_source_sha256':sha(base/'W19FirstFullRound.lean'),'dependency_W19TurnReversal_source_sha256':sha(base/'W19TurnReversal.lean'),'dependency_W19LateCursorStack_source_sha256':sha(verifier/'scratch-modules/W19LateCursorStack.lean'),'dependency_W19StackSeam_source_sha256':sha(verifier/'scratch-modules/W19StackSeam.lean'),'dependency_W19DiagonalOpening_source_sha256':sha(base/'W19DiagonalOpening.lean'),'dependency_W19BalancedFrontier_source_sha256':sha(base/'W19BalancedFrontier.lean'),'cwd':str(base),'LEAN_PATH':env['LEAN_PATH'],'compile_and_audit':records}
(base/'physical-record-table-receipt.json').write_text(json.dumps(out,indent=2)+'\n')
