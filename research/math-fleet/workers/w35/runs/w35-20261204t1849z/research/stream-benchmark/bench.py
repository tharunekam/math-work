from pathlib import Path
from datetime import datetime,timezone
import subprocess,hashlib,json,resource,time,os
d=Path(__file__).resolve().parent;w=d.parent;root=w.parent
sha=lambda b:hashlib.sha256(b).hexdigest()
orig=w/'root-7321/SquarefreeGapCore.lean';eq=w/'gap-memory-fallback/EquivalentCheckerCore.lean'
assert sha(orig.read_bytes())=='533f10768b7ca808a478cd68491cf46bdcd1b0e51a86bea9c590aa2e5edd01d9'
assert sha(eq.read_bytes())=='3e8cfa8a19b657e8f1cc43459290acb01778aa624af472b9a09cfcce5e2c18f7'
s=orig.read_text();i=s.index('set_option maxRecDepth 1000000 in\ndef cert : Cert :=');j=s.index('set_option maxRecDepth 1000000 in\ntheorem cert_ok',i);certificate=s[i:j]
source=eq.read_text()+'\nnamespace MemoryFallback\n\n'+certificate+'''set_option maxRecDepth 1000000 in
theorem cert_stream_ok : checkStream cert [] 1 1 3 = true := by decide +kernel

theorem cert_ok : check cert [] 1 1 3 = true := transfer_cert_ok cert cert_stream_ok

#print axioms cert_stream_ok
#print axioms cert_ok
end MemoryFallback
'''
f=d/'StreamingFullCertCore.lean';f.write_text(source)
lean=root/'runtime/elan/toolchains/leanprover--lean4---v4.33.1/bin/lean'
argv=[str(lean),'--memory=4096','-j1','-DautoImplicit=false','-DrelaxedAutoImplicit=false',str(f)]
r={'scope':'Full unchanged literal, core-only, optional streaming strategy; no Mathlib or catalogue verdict','command':argv,'lean':subprocess.check_output([str(lean),'--version'],text=True).strip(),'source_sha256':sha(f.read_bytes()),'original_certificate_fragment_sha256':sha(certificate.encode()),'unchanged_core_sha256':sha(orig.read_bytes()),'equivalence_sha256':sha(eq.read_bytes()),'started_at':datetime.now(timezone.utc).isoformat(),'official_checked':False,'full_target_checked':False}
(d/'running.json').write_text(json.dumps(r,indent=2)+'\n')
t=time.monotonic()
with (d/'stdout.txt').open('wb') as o,(d/'stderr.txt').open('wb') as e:
 try: rc=subprocess.run(argv,stdout=o,stderr=e,timeout=300).returncode
 except subprocess.TimeoutExpired:rc=124
r.update(exit_code=rc,elapsed_seconds=round(time.monotonic()-t,3),peak_rss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,finished_at=datetime.now(timezone.utc).isoformat(),stdout=(d/'stdout.txt').read_text(),stderr=(d/'stderr.txt').read_text())
r['concrete_kernel_accepted']=rc==0 and "'MemoryFallback.cert_stream_ok' does not depend on any axioms" in r['stdout'] and 'sorryAx' not in r['stdout']
(d/'receipt.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps({k:r[k] for k in ('exit_code','elapsed_seconds','peak_rss_kib','concrete_kernel_accepted')},sort_keys=True),flush=True)
