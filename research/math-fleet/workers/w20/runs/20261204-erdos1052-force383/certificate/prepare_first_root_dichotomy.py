from pathlib import Path
import json,hashlib
H=Path(__file__).resolve().parent;W=H.parent.parent
execname='no281-grouped-bounded-literal-96-cached-shared100'
x=W/'verifier-w20'/execname
s=(x/'probe.lean').read_text()
q=json.loads((W/'verifier-w20/exact-import/probe_request.json').read_text())
s=s.replace('import Mathlib','import '+q['exact_target_import_module'],1)
for nm in ['FiniteExclusions','InitialSupport','CanonicalInitialSupport','VerifiedFirstRootDichotomy']:
 raw=(H.parent/'finite-exclusions'/(nm+'.lean')).read_text()
 text='\n'.join(line for line in raw.splitlines() if not line.startswith('import '))
 s+='\nsection\n'+text+'\nend\n'
s+='\n#print axioms FleetInitialSupport.residual_prime_dichotomy\n'
d=W/'verifier-w20/first-root-dichotomy';d.mkdir(exist_ok=True);(d/'probe.lean').write_text(s)
q.update(source_sha256=hashlib.sha256(s.encode()).hexdigest(),timeout_seconds=1800,checker_commit='2d607456481223c3a3ff081ae33a2e5cee688934',purpose='Prove a nonconditional partial result directly under the canonical arithmetic hypotheses. The second support prime is exactly 281 or 383; all others after 127 are respectively at least 681 or 414. This does not prove the target excludes 281.',requested_helper_axiom_reports=['FleetInitialSupport.residual_prime_dichotomy'])
(d/'probe_request.json').write_text(json.dumps(q,indent=2)+'\n')
print(len(s.encode()),q['source_sha256'])
