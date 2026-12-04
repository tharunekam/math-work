"""Exact pinned research source for independent fast evaluators and state-transform lemmas."""
import json,hashlib
from pathlib import Path
HERE=Path(__file__).resolve().parent;W=HERE.parent.parent
CO='certificate/'; FI='finite-exclusions/'
files=[CO+x+'.lean' for x in ('CertificateCoarseSum','CoarseSumSemantics','CertificateChildrenFused','CertificateEagerChildren','CertificateBoundedChoices','CertificateTruncatedDivisors','CertificateAbundancePredicate','CertificateSharedPrice','CertificateSharedFloor')]+[FI+x+'.lean' for x in ('TerminalWindow','TerminalWindowParents','TerminalWindowErase','TerminalWindowExchange')]+[CO+'WindowWitness.lean']
base=W/'verifier-w20/linear-integration-explicit'
source=(base/'probe.lean').read_text().split('namespace FleetCertificate.LinearIntegration')[0]
for p in files:
    source+='\nsection\n'+(HERE.parent/p).read_text().removeprefix('import Mathlib')+'\nend\n'
reports=['FleetCertificate.leafOKCoarseSum_sound','FleetCertificate.childrenFusedTruncated_eq','FleetCertificate.childrenAbundanceFloor_eq','FleetCertificate.SharedPrice.cachedFloor_eq','FleetTerminalWindow.all_terminal_of_no_first_edge','FleetTerminalWindow.parent_cofactor_budget','FleetTerminalWindow.erase_window_balance','FleetTerminalWindow.exchange_identity']
for p in (HERE.parent/'certificate/WindowWitness.lean').read_text().splitlines():
    if p.startswith('theorem '):
        n=p.split()[1]
        reports.append('FleetCertificate.'+n)
source+='\n'+'\n'.join('#print axioms '+n for n in reports)+'\n'
out=W/'verifier-w20/acceleration-bridges';out.mkdir(exist_ok=True);(out/'probe.lean').write_text(source)
r=json.loads((base/'probe_request.json').read_text());r.update(source_sha256=hashlib.sha256(source.encode()).hexdigest(),purpose='Independent semantic checks: additive cap, recursive truncated divisors, cached floor/abundance, simultaneous finite windows/erasure/exchange. No root or official confirmation.',requested_helper_axiom_reports=reports)
(out/'probe_request.json').write_text(json.dumps(r,indent=2)+'\n')
print(len(source.encode()),r['source_sha256'],reports)
