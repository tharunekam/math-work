"""Add the checked exponent lists to the verified-cost/whole-child forest packets."""
from pathlib import Path
import sys,hashlib,json
C=Path(__file__).resolve().parent;W=C.parent.parent
for label in sys.argv[1:] or ['child751','no281']:
    old=W/('verifier-w20/combined-fast-'+label)
    src=(old/'probe.lean').read_text()
    h=src.index('namespace FleetCertificate.ForestChunks');pre=src[:h];forests=src[h:]
    for n in ('CertificatePowerBands','CertificateCoverChildren','PowerBands100','PowerBandCombined'):
        pre+='\nsection\n'+(C/(n+'.lean')).read_text().removeprefix('import Mathlib')+'\nend\n'
    pre+='\n#print axioms FleetCertificate.PowerBands.maskedChildren_sound\n'
    forests=forests.replace('private def B := eagerChildrenWith (childrenCombinedFast isComposite)','private def B := eagerChildrenWith PowerBands.maskedChildren')
    a=forests.index(' := by',forests.index('private theorem B_sound '));z=forests.index('\nprivate theorem sm',a)
    forests=forests[:a]+''' := by
  have h : PowerBands.maskedChildren s = some cs :=
    (eagerChildrenWith_eq PowerBands.maskedChildren s).symm.trans accepted
  exact PowerBands.maskedChildren_sound s cs h bad
'''+forests[z:]
    src=pre+forests
    d=W/('verifier-w20/masked-fast-'+label);d.mkdir(exist_ok=True);(d/'probe.lean').write_text(src)
    r=json.loads((old/'probe_request.json').read_text());r.update(source_sha256=hashlib.sha256(src.encode()).hexdigest(),purpose=r['purpose']+' Replace standard candidate powers with kernel-checked lists for 100 repeated divisors, retaining ordinary ranges for misses.');(d/'probe_request.json').write_text(json.dumps(r,indent=2)+'\n');print(label,len(src.encode()),r['source_sha256'])
