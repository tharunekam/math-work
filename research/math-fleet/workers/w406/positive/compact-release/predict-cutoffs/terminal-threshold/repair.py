"""Apply the registered finite-43 checker's own product theorem to the concrete child after its proof."""
from pathlib import Path
import difflib
import hashlib
import json
import subprocess
dest=Path(__file__).resolve().parent
origin=dest.parent/'terminal-fix'
s=(origin/'fixed-candidate.lean').read_text()
previous='9d6d13f0be169acddc9a13aa922c1354948053d1cba91ac34c2969b5f57b02f9'
assert hashlib.sha256(s.encode()).hexdigest()==previous
failed='              simpa only [List.map_id] using (List.prod_toFinset (id : ℕ → ℕ) hnodup)'
success="""              have prodList (zs : List ℕ) (hn : zs.Nodup) :
                  (∏ f ∈ zs.toFinset, f) = zs.prod := by simp [List.prod_toFinset _ hn]
              exact prodList (y :: vs') hnodup"""
example='have hp : (∏ f ∈ xs.toFinset, f) = xs.prod := by simp [List.prod_toFinset _ hn]'
assert s.count(example)==3 and s.count(failed)==1
new=s.replace(failed,success)
data=new.encode()
sha256=hashlib.sha256(data).hexdigest()
blob=hashlib.sha1(f'blob {len(data)}\0'.encode()+data).hexdigest()
(dest/'candidate.lean').write_text(new)
inc=(origin/'elided.lean.inc').read_text()
assert inc.count(failed)==1
(dest/'elided.lean.inc').write_text(inc.replace(failed,success))
for n in ['assemble.cjs','check-bridge.py']:
    ss=(origin/n).read_text()
    assert ss.count(previous)==1 and ss.count('522144')==1
    (dest/n).write_text(ss.replace(previous,sha256).replace('522144',str(len(data))))
j=json.loads((origin/'candidate.json').read_text())
j.update(status='PRIVATE_ABSTRACT_PRODUCT_TRANSPORT',source_git_blob=blob,source_sha256=sha256,bytes=len(data))
(dest/'candidate.json').write_text(json.dumps(j,indent=2,ensure_ascii=False)+'\n')
minp=(origin/'ProductTransportMinimal.lean').read_text()
a='  simpa only [List.map_id] using (List.prod_toFinset (id : ℕ → ℕ) hn)'
assert minp.count(a)==1
(dest/'ProductTransportMinimal.lean').write_text(minp.replace(a,
"""  have prodList (zs : List ℕ) (nodup : zs.Nodup) :
      (∏ f ∈ zs.toFinset, f) = zs.prod := by simp [List.prod_toFinset _ nodup]
  exact prodList (y :: vs) hn"""))
r0=json.loads((origin/'fixed-source-receipt.json').read_text())
prefix_marker='/-- The conservative candidate enumeration used by the soundness theorem. -/'
info={'claim':'The entire change is the application of the exact original abstract-list identity to the newly built list. The original typed checker and the projected public-module test remain independent checks.',
      'original_source_sha256':previous,'output_git_blob':blob,'output_sha256':sha256,'bytes':len(data),
      'existing_original_generic_proofs':[i for i,v in enumerate(s.splitlines(),1) if example in v],
      'prior_native_diagnostics':{'isolated_compiler':'Lean 4.33.1','first_test':'675.918 s, error on Nat-to-Nat id versus the goal lambda after simplification',
            'second_test':'1514.038 s, host SIGKILL, no diagnostics','full_original':47699832397},
      'diff':list(difflib.unified_diff(s.splitlines(),new.splitlines(),n=2,lineterm=''))}
(dest/'abstract-product-receipt.json').write_text(json.dumps(info,indent=2,ensure_ascii=False)+'\n')
print(blob,sha256,len(data),info['existing_original_generic_proofs'])
