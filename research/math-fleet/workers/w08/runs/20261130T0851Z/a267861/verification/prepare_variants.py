from pathlib import Path
import ast,difflib,hashlib,json
R=Path(__file__).resolve().parent.parent
P=R/'a267861_verification'
specs=[
 ('w08_finite_verification/verify_request.py','verify_request.py','71b2ea5ac0b61b06515ab21466a3fb3e3e071aebfa43b6e948a26273bff7165c','    "oeis-a267861.R1.H1": ("reductions/oeis-a267861.R1.lean", "4d38beda0ec0541fc844319e9b2cdffd5c7787d3"),'),
 ('finite_runtime_audit/verify_artifact.py','verify_artifact.py','fab8f2b5f78180c4a677bb427ed5df8ac62522b96af8d0e26cedf89f57619857','    "oeis-a267861.R1.H1": ("reductions/oeis-a267861.R1.lean", "4d38beda0ec0541fc844319e9b2cdffd5c7787d3", "OMA.R_oeis_a267861_R1.H1", "OMAReductions.R_oeis_a267861_R1"),'),
 ('finite_pr_acceptance_audit/verify_pr_artifact.py','verify_pr_artifact.py','3bee59d9b39c7f38f3b3a89578af16652d7a1dabde90e9f7aa64e87e7d6c2067','    "oeis-a267861.R1.H1": ("OMA.R_oeis_a267861_R1.H1", "OMAReductions.R_oeis_a267861_R1", "reductions/oeis-a267861.R1.lean"),')
]
records=[];diffs=[]
for src,name,baseline,newline in specs:
 raw=(R/src).read_bytes();assert hashlib.sha256(raw).hexdigest()==baseline
 before=raw.decode();start=before.index('TARGETS = {\n');end=before.index('\n}',start)
 after=before[:end]+'\n'+newline+before[end:]
 after=after.replace('two-entry allowlist','target allowlist').replace('two-target allowlist','target allowlist')
 ast.parse(after)
 dest=P/name;dest.write_text(after)
 diffs.extend(difflib.unified_diff(before.splitlines(True),after.splitlines(True),fromfile=src,tofile='a267861_verification/'+name))
 data=after.encode()
 records.append({'source':src,'source_sha256':baseline,'path':name,'sha256':hashlib.sha256(data).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest(),'bytes':len(data)})
(P/'EXACT_DELTA.patch').write_text(''.join(diffs))
workflow=(R/'w08_finite_verification/math-fleet-w08-finite-verify.yml').read_bytes()
assert hashlib.sha256(workflow).hexdigest()=='ec6fd6ca5d344d16e2aecb962430d95bea53d403419e659ffb0d753e02c7ed90'
record={'target':'oeis-a267861.R1.H1','new_allowlist_entry_only':True,'diagnostic_label_changes_only':True,'workflow_unchanged':True,'workflow_sha256':hashlib.sha256(workflow).hexdigest(),'variants':records,'independent_static_review':'pending','proof_request':'pending_exact_source_commit','actual_runtime_invoked':False}
(P/'ADAPTER_BINDINGS.json').write_text(json.dumps(record,indent=2)+'\n')
print(json.dumps(record))

