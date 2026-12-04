"""Independently validated viable-exponent rows for frequently queried odd divisors."""
from pathlib import Path
import sys,json,gzip,hashlib
HERE=Path(__file__).resolve().parent;W=HERE.parent.parent
sys.path.insert(0,str(HERE.parent/'mathematics'))
from branch_mask_census import top,powers
P,m,seeds,entries=json.loads(gzip.decompress((HERE.parent/'mathematics/oracle-threshold/dispatch-short.json.gz').read_bytes()))
def bad(n):
    q=n//P;s=seeds[n%P];d=entries[((q%m)+(q//m%(m-1)+1)*s)%m]
    return any(1<t<n and n%t==0 for t in [3,5,7,d])
rows={}
for d,_ in top[:100]:
    hi=max(powers[d]);live=[a for a in range(1,hi+1) if not bad(d*(1<<a)-1)]
    rows[d]=(hi,live)
def mk(keys):
    if not keys:return '.empty'
    j=len(keys)//2;d=keys[j];hi,l=rows[d]
    return '(.node '+str(d)+' ⟨'+str(hi)+',['+','.join(map(str,l))+']⟩ '+mk(keys[:j])+' '+mk(keys[j+1:])+')'
sheet='''namespace FleetCertificate.PowerBands
open W20ShortFactorDispatch
def popularBands : Table := '''+mk(sorted(rows))+'''
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem popularBands_valid : valid isComposite popularBands = true := by decide +kernel
theorem fastChildren_sound (s : State) (cs : List State)
    (ok : coveredChildren isComposite (divisorPowers popularBands) s = some cs) (h : Counterexample s) :
    ∃ t ∈ cs, Counterexample t :=
  coveredChildren_sound isComposite (@W20ShortFactorDispatch.isComposite_sound) _
    (divisorPowers_complete isComposite (@W20ShortFactorDispatch.isComposite_sound) popularBands popularBands_valid) s cs ok h
end FleetCertificate.PowerBands
'''
(HERE/'PowerBands100.lean').write_text('import Mathlib\n'+sheet)
base=W/'verifier-w20/no281-grouped-bounded-literal-96-cached-shared100-child751';src=(base/'probe.lean').read_text().split('namespace FleetCertificate.ForestChunks')[0]
for p in ['CertificatePowerBands.lean','CertificateCoverChildren.lean']:
    src+='\nsection\n'+(HERE/p).read_text().removeprefix('import Mathlib')+'\nend\n'
src+='\n'+sheet+'\n#print axioms FleetCertificate.PowerBands.popularBands_valid\n#print axioms FleetCertificate.PowerBands.fastChildren_sound\n'
for nm,initial in [('A','no383Initial'),('B','with281Initial')]:
    src+='\nset_option maxHeartbeats 0 in\nset_option maxRecDepth 100000 in\ntheorem FleetCertificate.PowerBands.test'+nm+' : coveredChildren W20ShortFactorDispatch.isComposite (divisorPowers popularBands) '+initial+' = childrenFusedBounded W20ShortFactorDispatch.isComposite '+initial+' := by decide +kernel\n#print axioms FleetCertificate.PowerBands.test'+nm+'\n'
d=W/'verifier-w20/power-bands';d.mkdir(exist_ok=True);(d/'probe.lean').write_text(src);r=json.loads((base/'probe_request.json').read_text());r.update(source_sha256=hashlib.sha256(src.encode()).hexdigest(),purpose='Verify 100 cached dyadic exponent lists, existential branch semantics, and both concrete root child-list equalities. Not a full numeric tree or exact canonical proof.')
(d/'probe_request.json').write_text(json.dumps(r,indent=2)+'\n');print(len(src.encode()),r['source_sha256'],len(sheet.encode()))
