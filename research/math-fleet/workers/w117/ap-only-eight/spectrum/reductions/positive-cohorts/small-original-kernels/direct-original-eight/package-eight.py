"""Bind each stronger result to its former cube and stage the reproducible source packet."""
import hashlib,json,re
from pathlib import Path
d=Path(__file__).resolve().parent
p='research/math-fleet/workers/w117/ap-only-eight/spectrum/reductions/positive-cohorts/small-original-kernels/direct-original-eight/'
mapping=json.loads((d/'strong-witnesses.json').read_text())
old=(d/'OldCanonicalEight.lean').read_text()
result=old[:old.index('theorem canonical552')]
def lit(x):
    return '('+str(abs(x)-1)+','+('true' if x>0 else 'false')+')'
for case in mapping:
    i=case['id']
    for label,g in [('strong',case['strong']),('canonical',case['guard'])]:
        entries=','.join(map(lit,g))
        result+=f'theorem {label}{i} : ExcludesCube counterexampleCNF [{entries}] := by\n  intro f hf h\n  exact W117Case{i}.historical f (model_of_original f hf)\n'
        result+=''.join(f'    (h {lit(l)} (by decide))\n' for l in case['strong'])+'\n'
result+='end W117DirectOriginal\n\n#print axioms W117DirectOriginal.model_of_original\n'
for case in mapping:
    for lab in ('strong','canonical'):result+=f'#print axioms W117DirectOriginal.{lab}{case["id"]}\n'
(d/'CanonicalStrong.lean').write_text(result)
sha=lambda f: hashlib.sha256(f.read_bytes()).hexdigest()
data=dict(parent='16ed747d018cefcf73a6e42eff998316eeafd55d',original_sha256='0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729',roster_sha256='31ddc2388f82da684bd318eb6a72f0dea6234ed5b0713b3db427735db9c6a612',cases=mapping,removed_assumptions=sum(len(c['guard'])-len(c['strong']) for c in mapping),typed_source_sha256=sha(d/'EightStrong.lean'),canonical_source_sha256=sha(d/'CanonicalStrong.lean'),scope='Original positive source proofs, with an independently checked reference to every original row. A final original-CNF binding requires an actual successful kernel receipt.')
assert data['removed_assumptions']==177, data['removed_assumptions']
(d/'strong-map.json').write_text(json.dumps(data,indent=2)+'\n')
log=(d/'EightDirect.log').read_text()
assert len(re.findall('does not depend on any axioms',log))==8
assert (d/'EightDirect.olean').is_file()
receipt=dict(input_commit='16ed747d018cefcf73a6e42eff998316eeafd55d',source_sha256=sha(d/'EightDirect.lean'),object_sha256=sha(d/'EightDirect.olean'),compiler='Lean 4.33.1 / 819816b2e0a3bf405af45ae5c7af2491d8f5bee6',command=['/home/agent/w117-compact-core/bin/lean','-j','1','-o','EightDirect.olean','EightDirect.lean'],exit=0,axiom_lines=[v for v in log.splitlines() if 'does not depend on any axioms' in v],warnings=log.count('warning:'),stdout_sha256=sha(d/'EightDirect.log'),scope='The original numerical source compiled under the concrete model, with unused hypothesis linter warnings. The strengthened successor removes unused hypothesis binders. These are separate from the physical original-CNF binding.')
(d/'initial-eight-receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
files={p+k:str(d/v) for k,v in [('EightDirect.lean','EightStrong.lean'),('CanonicalEight.lean','CanonicalStrong.lean'),('source-map.json','strong-map.json'),('strengthen-eight.py','strengthen-eight.py'),('package-eight.py','package-eight.py'),('initial-kernel/receipt.json','initial-eight-receipt.json'),('initial-kernel/compiler.log','EightDirect.log')]}
(d/'strong-git-map.json').write_text(json.dumps(files)+'\n')
print(data['removed_assumptions'],receipt['warnings'],data['typed_source_sha256'],flush=True)
