"""Pinned compiler, independent exact statement/type and axiom checks."""
import datetime,hashlib,json,re,secrets,subprocess
from pathlib import Path
root=Path(__file__).resolve().parents[2]
folder=Path(__file__).resolve().parent
source=folder/'FirstPassage.lean'
binary=root/'research-runtime/lean-4.33.1-linux/bin/lean'
names=['MathFleet.W28.FirstPassage.rational_crossing_strip','MathFleet.W28.FirstPassage.overshoot_le']
raw=source.read_bytes()
assert not re.search(rb'\b(sorry|admit|axiom|unsafe|native_decide)\b',raw)
needle='W28_FIRST_PASSAGE_'+secrets.token_hex(12)
guard="""
example (A B N P Q U V : Int) :
    ((A*N ≤ B*P) ∧ B*P*(Q-1)<A*N*Q ∧ (A*N*Q-B*P*(Q-1))*V<U*B*N*Q) ↔
    (0≤B*P-A*N ∧ Q*(B*P-A*N)<B*P ∧ V*(B*P)<Q*(V*(B*P-A*N)+U*B*N)) :=
  _root_.MathFleet.W28.FirstPassage.rational_crossing_strip A B N P Q U V
example (A B N P Q : Int) (one_le_Q : 1≤Q) (above : A*N≤B*P) :
    A*N*Q-B*P*(Q-1)≤A*N :=
  _root_.MathFleet.W28.FirstPassage.overshoot_le A B N P Q one_le_Q above
"""
guard += '#print "'+needle+'"\n'+''.join('#print axioms _root_.'+n+'\n' for n in names)
argv=[str(binary),'--json','--stdin']
version=subprocess.check_output([str(binary),'--version'],text=True).strip()
assert 'version 4.33.1,' in version and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version
baseline=subprocess.run([str(binary),str(source)],capture_output=True,timeout=110)
assert baseline.returncode==0 and baseline.stdout==b'' and baseline.stderr==b'', baseline.stdout
result=subprocess.run(argv,input=raw+guard.encode(),capture_output=True,timeout=110)
assert result.returncode==0 and not result.stderr
lines=[json.loads(t) for t in result.stdout.splitlines() if t]
assert len(lines)==3 and lines[0]['data']==needle,lines
audit=[]
for m,n in zip(lines[1:],names):
    v=re.fullmatch(re.escape("'"+n+"' depends on axioms: [")+r'([^\]]*)\]',m['data'])
    assert v and m['severity']=='information',m
    axioms=[a.strip() for a in v[1].split(',') if a.strip()]
    assert set(axioms)<={'propext','Classical.choice','Quot.sound'}
    audit.append({'name':n,'axioms':axioms})
sha=lambda b:hashlib.sha256(b).hexdigest()
receipt={'scope':'two integer first-crossing statements only','root_target':'Erdos50.erdos_50','official_root_verdict':None,'status':'standalone_pinned_kernel_check','time_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'compiler':version,'compiler_sha256':sha(binary.read_bytes()),'source_sha256':sha(raw),'source_git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest(),'parent_checkpoint':'db9f2478ac225518af54c8931288c38fe47dd798','source_path':str(source.relative_to(root)),'cwd':str(root),'original_command':[str(binary),str(source)],'original_exit':baseline.returncode,'original_stdout':baseline.stdout.decode(),'original_stderr':baseline.stderr.decode(),'guard_and_audit_suffix':guard,'guarded_sha256':sha(raw+guard.encode()),'command':argv,'exit_code':result.returncode,'stdout':result.stdout.decode(),'stderr':result.stderr.decode(),'axioms':audit}
assert source.read_bytes()==raw
(folder/'FirstPassage.receipt.json').write_text(json.dumps(receipt,indent=2,ensure_ascii=False)+'\n')
print(json.dumps({k:receipt[k] for k in ('source_sha256','original_exit','exit_code','official_root_verdict')}))
