"""Validate the preserved successful replay without recompiling the source."""
import datetime, hashlib, json, pathlib, subprocess

root=pathlib.Path(__file__).resolve().parents[1]
g=root/'global_forcing'
source=g/'BinarySpokeProfiles.lean'
original=json.loads((g/'binary-checker-receipt.json').read_text())
replay=json.loads((g/'diagnosed_replay.json').read_text())
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(source)==original['source_sha256']==replay['source_sha256']=='146fbe35c89568edd0832b5dd6d23c55a7aeaeee77b64f99c94b26e63adaed4d'
assert sha(g/'diagnosed_replay.json')=='cedc08ccecfd3b5d473872af885d2a8b3050514490b87cbb31ade72ed9e55d10'
assert sha(g/'diagnose_replay.py')=='6279376eaf7d9bf96686140e747d45f71c28f93c9c0b32070d202098e4254561'
assert original['exit_code']==replay['exit_code']==0
assert original['stdout']==replay['stdout'] and original['stderr']==replay['stderr']==''
expected='\n'.join("'BinarySpokeProfiles.%s' depends on axioms: [propext, Classical.choice, Quot.sound]"%n for n in ['sevenProfilesIndependent','noQuadraticOnSeven','conicInterpolation','threePinIdentity'])+'\n'
assert replay['stdout']==expected
assert replay['lean_path']==original['lean_path']
assert replay['command'][:6]==original['command'][:6]
assert replay['command'][7:]==original['command'][7:]
assert replay['command'][6]=='450' and original['command'][6]=='300'
runtime=pathlib.Path('/workspace/scratch/993f2fea07fd/lean-env')
fc=runtime/'formal-conjectures'
def git_head(p):return subprocess.check_output(['git','-C',str(p),'rev-parse','HEAD'],text=True).strip()
assert git_head(fc)==original['formal_conjectures_commit']=='9097e2f90e66d2f6244209cb1c07f7120d17ec53'
assert git_head(fc/'.lake/packages/mathlib')==original['mathlib_commit']=='0df444a360eaa60ab8c11dca51a86af692955474'
version=subprocess.check_output([str(runtime/'lean-4.33.1-linux/bin/lean'),'--version'],text=True).strip()
assert version==original['lean_version']
result={
 'timestamp_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'validation':'Successful frozen-source replay receipt and runtime provenance verified; no new theorem compile performed by this validation script.',
 'source_sha256':sha(source),'diagnostic_script_sha256':sha(g/'diagnose_replay.py'),
 'diagnostic_receipt_sha256':sha(g/'diagnosed_replay.json'),
 'original_receipt_sha256':sha(g/'binary-checker-receipt.json'),
 'replay_exit_code':0,'replay_seconds':replay['seconds'],'axioms':original['axioms'],
 'lean_version':version,'formal_conjectures_commit':original['formal_conjectures_commit'],
 'mathlib_commit':original['mathlib_commit'],'all_checks_passed':True,
 'earlier_timeouts_preserved':True,'original_target_lean_checked':False,
 'paging_observation':'The recorded run read over 37 GB through page-backed reads while loading the runtime; this is consistent with the observed slow reproduction. Causality is not proven.'
}
dest=root/'review/binary_reproduction_validation.json'
dest.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'all_checks_passed':True,'receipt_sha256':sha(dest),'replay_seconds':replay['seconds']}))
