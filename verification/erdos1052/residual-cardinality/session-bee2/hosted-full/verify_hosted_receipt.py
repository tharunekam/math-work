#!/usr/bin/env python3
"""Authenticate the exact original artifact of hosted run 48438327999.

This is an evidence authenticator, not a fresh Lean proof run.
Usage: python3 verify_hosted_receipt.py artifact.zip
"""
import argparse, pathlib, hashlib, io, zipfile, json, re, datetime
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('artifact', type=pathlib.Path)
args = parser.parse_args()
b = args.artifact.read_bytes()
assert len(b)==51248 and hashlib.sha256(b).hexdigest()=='b1e4147035590187d1cc25b383abbfbaf85eaaa7e11c872ae38131ce67ee61b9'
z=zipfile.ZipFile(io.BytesIO(b))
assert len(z.namelist())==12 and len(set(z.namelist()))==12
r=json.loads(z.read('receipt.json'));p=json.loads(z.read('derived-module-plan.json'));o=json.loads(z.read('original-module-plan.json'));repair=json.loads(z.read('source-repair.json'))
assert r['verdict']=='passed' and r['module']=='ResidualSixClassification4d7f'
assert len(r['compiled'])==154 and len(r['commands'])==312 and set(r['compiled'])==set(p)==set(o)
assert z.read('derived-module-plan.json')==z.read('expected-derived-plan.json')
assert hashlib.sha256(z.read('derived-module-plan.json')).hexdigest()=='76479f1ad58b57495d97f5c9b560394955f01d3a6697f0249a31253474645375'
assert hashlib.sha256(z.read('original-module-plan.json')).hexdigest()=='d6f805863bc9ccc69f39ad565f8531a3964ab0e679ddfdb5fc83e65762793a04'
assert all(c['exit']==0 for c in r['commands'])
assert r['commands'][0]['stdout'].strip()=='Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)'
assert r['commands'][1]['stdout'].strip()=='0df444a360eaa60ab8c11dca51a86af692955474'
changed=[n for n in p if p[n]!=o[n]]
assert len(changed)==71 and len(repair['changed_modules'])==71
samples=[]
for i,(n,c) in enumerate(r['compiled'].items()):
 expected=p[n] if isinstance(p[n],str) else p[n]['sha256']
 assert c['source_sha256']==expected,n
 assert re.fullmatch('[0-9a-f]{64}',c['olean_sha256']),n
 comp,kernel=r['commands'][3+2*i:5+2*i]
 assert comp['argv']==['lean','-j1','-DElab.async=false','-DwarningAsError=true','-o',n+'.olean',n+'.lean'],comp['argv']
 assert kernel['argv']==['leanchecker',n],kernel['argv']
 assert comp['stdout']==comp['stderr']==kernel['stdout']==kernel['stderr']=='',n
 if n in ['ResidualSixCase31x4d7f','ResidualSixCase41x4d7f','ResidualSixCase53x4d7f','ResidualSixCase7x4d7f','ResidualSixClassification4d7f']:samples.append({'module':n,**c,'compile_seconds':comp['seconds'],'kernel_seconds':kernel['seconds']})
audit=r['commands'][-1]
expected_names=['ResidualEffectiveBound.no_six_prime_residual_31','ResidualEffectiveBound.no_six_prime_residual_41','ResidualEffectiveBound.no_six_prime_residual_53','ResidualEffectiveBound.six_prime_residual_7_iff','ResidualEffectiveBound.six_prime_residual_mem']
expected_lines=["'"+n+"' depends on axioms: [propext, Classical.choice, Quot.sound]" for n in expected_names]
assert audit['stdout'].splitlines()==expected_lines and audit['stderr']==''
assert audit['argv']==['lean','-j1','-DwarningAsError=true','SixFinsetAudit.lean']
assert z.read('project-head.txt').decode().strip()=='c27d2f1d040005b747c8b2c64bb8baa0e984d49f'
report={'verified_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'artifact_id':16356837510,'run_id':48438327999,'job_id':148782976794,'artifact_bytes':len(b),'artifact_sha256':hashlib.sha256(b).hexdigest(),'receipt_bytes':len(z.read('receipt.json')),'receipt_sha256':hashlib.sha256(z.read('receipt.json')).hexdigest(),'verdict':r['verdict'],'module_count':154,'command_count':312,'all_commands_exit_zero':True,'strict_compile_kernel_pairs':154,'all_compile_kernel_streams_empty':True,'source_plan_sha256':hashlib.sha256(z.read('derived-module-plan.json')).hexdigest(),'original_plan_sha256':hashlib.sha256(z.read('original-module-plan.json')).hexdigest(),'changed_module_count':len(changed),'repair_metadata':{k:v for k,v in repair.items() if k!='changed_modules'},'axiom_lines':expected_lines,'sum_command_seconds':round(sum(c['seconds'] for c in r['commands']),3),'root_modules':samples,'limits':['Object hashes are current-run reports; hosted native .olean bytes are not included in the artifact and were not independently rehashed after download.','The original source-preserving replay uses the standard Lean kernel through a separate leanchecker process, not an independently implemented checker.','This recovers an independent exhaustive replay, not new mathematical authorship or a proof of the open Erdos1052 conjecture.']}
print(json.dumps(report))

