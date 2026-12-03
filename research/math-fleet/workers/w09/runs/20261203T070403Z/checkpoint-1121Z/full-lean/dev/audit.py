"""Check source/log receipts and report every audited public axiom dependency."""
from pathlib import Path
from hashlib import sha256
import json
import re
own=Path(__file__).resolve().parent.parent
mods=['TopKernel','Elementary','GlobalIteration','PartialIteration','TopLayers','Exterior',
      'ComponentMerge','ThreeShape','RoundedMixture','H2Assembly','FourEndpoint','MuirheadTransfer',
      'MuirheadBalance','OriginalReduction','R1Reduction','DenseScalar','DenseDouble','DenseMoments',
      'DenseComplete','RemainingCases','EndpointRepresentation','FiniteGridRecords','FiniteGridLicense']
expected={'propext','Classical.choice','Quot.sound'}
reports={}
for mod in mods:
    check=json.loads((own/(mod+'.check.json')).read_text())
    src=(own/(mod+'.lean')).read_bytes()
    log=(own/(mod+'.log')).read_bytes()
    assert check['exit_code']==0 and check['cmd'][0].endswith('/lean-runtime/run'),mod
    assert (sha256(src).hexdigest(),sha256(log).hexdigest())==(
        check['source_sha256'],check['log_sha256']),mod
    assert not re.search(rb'\b(sorry|admit|native_decide|axiom)\b',src),mod
    results={}
    for name,dep in re.findall(r"'([^']+)' depends on axioms: \[([^]]*)\]",log.decode()):
        ds=dep.split(', ') if dep else []
        assert set(ds)<=expected,(mod,ds)
        results[name]=ds
    reports[mod]={'source_sha256':check['source_sha256'],'log_sha256':check['log_sha256'],
                  'finished_utc':check['finished_utc'],'axiom_reports':results}
out={'lean':'4.33.1','mathlib':'0df444a360eaa60ab8c11dca51a86af692955474',
     'scope':'checked unconditional constituent theorems and conditional root reduction',
     'modules':reports}
(own/'checked-modules.json').write_text(json.dumps(out,indent=2)+'\n')
print(len(mods),'modules;',sum(len(x['axiom_reports']) for x in reports.values()),'axiom reports')
