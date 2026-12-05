from copy import deepcopy
from hashlib import sha1,sha256
from importlib.util import module_from_spec,spec_from_file_location
from pathlib import Path
from datetime import datetime,timezone
import json,subprocess
d=Path(__file__).resolve().parent
ready_file='verification/oma-publication/ready.json'
def git(repo,*args):
    return subprocess.check_output(['git','-C',str(repo),*args])
registry=Path('/tmp/w241-main-registry.git'); fork=Path('/tmp/w241-signed-fork')
base=git(registry,'rev-parse','main').decode().strip()
base_data=git(registry,'show',base+':'+ready_file)
old=json.loads(base_data)
r=json.loads((d/'release.json').read_text())
expected=r['archive_group']; residual=expected[-2:]; oldgroup=[g for g in old['submission_groups'] if g==expected]
assert len(oldgroup)==1
ri=old['submission_groups'].index(expected); new=deepcopy(old);new['submission_groups'][ri]=residual
pos=base_data.index(b'  "submission_groups":')
start,data=base_data[:pos],base_data[pos:]
for target in expected[:-2]:
    line=('      "'+target+'",\n').encode()
    assert data.count(line)==1
    data=data.replace(line,b'',1)
new_bytes=start+data
assert json.loads(new_bytes)==new
(d/'ready-two-unsigned.json').write_bytes(new_bytes)
spec=spec_from_file_location('publisher',d/'publisher.py')
pub=module_from_spec(spec);spec.loader.exec_module(pub)
assert sha1(b'blob '+str(len((d/'publisher.py').read_bytes())).encode()+b'\0'+(d/'publisher.py').read_bytes()).hexdigest()==git(registry,'rev-parse',base+':tools/oma_publish.py').decode().strip()
eindex={f['path']:f for f in r['files']}; registry_entries={x['path']:x for x in old['files']}
def filehash(data):
    return sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
receipt_entries=[]
for path in residual:
    f=eindex[path]; e=registry_entries[path]; raw=git(fork,'show',r['hosted_fork_commit']+':'+path)
    assert len(raw)==f['bytes'] and filehash(raw)==e['blob']==f['blob'] and sha256(raw).hexdigest()==e['sha256']==f['sha256']
    vr=git(registry,'show',base+':'+e['receipt']); digest=sha256(vr).hexdigest()
    assert digest==e['receipt_sha256']==f['checks']['clean']['verdict_sha256']
    verdict=pub.accepted_receipt(vr,path)
    assert verdict['prerequisite']==expected[0]
    receipt_entries.append({'path':path,'gitBlob':filehash(raw),'sha256':f['sha256'],'bytes':len(raw),'ownerCommit':r['hosted_fork_commit'],'canonArchivedSource':e['source'],'kernelReceiptPath':e['receipt'],'kernelReceiptSHA':filehash(vr),'kernelReceiptSHA256':digest,'kernelPrerequisite':verdict['prerequisite']})
def run(group,onmain):
    rows=[{'path':path,'paired_paths':group,'prerequisite_path':expected[0]} for path in residual]
    return [r['path'] for r in pub.check_inputs(rows,{p:eindex[p]['blob'] for p in onmain})]
cases=[('signed-only-parent-old',expected,[],[]),('signed-only-parent-residual',residual,[],[]),('canonical-parent-old',expected,[expected[0]],[]),('canonical-parent-residual',residual,[expected[0]],residual),('canonical-parent-and-other-siblings-old',expected,expected[:3],residual)]
observations=[]
for name,group,main,answer in cases:
    actual=run(group,main);assert actual==answer
    observations.append({'case':name,'selected':actual})
out={'utc':datetime.now(timezone.utc).isoformat(),'source':'tools/oma_publish.py','canonicalRegistryCommit':base,'canonicalRegistryBlob':filehash(base_data),'proposedRegistryBlob':filehash(new_bytes),'exactRegistryChange':'only three already-signed members removed from one group; all per-file data and all unrelated groups unchanged','originalGroup':expected,'unsignedGroup':residual,'signedParent':{'seq':43102,'path':expected[0],'blob':eindex[expected[0]]['blob'],'sha256':eindex[expected[0]]['sha256']},'signedSiblingReceipts':[43098,43099],'envelope':'fe43ccb89e449221d4f9f600','issuerAttribution':'The public six-file signature binds its account and contents; the installed signer program and selection code version are unknown.','files':receipt_entries,'actualPublisherScenarios':observations,'noLiveProofSubmission':True}
(d/'residual-handoff.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out,indent=2))

