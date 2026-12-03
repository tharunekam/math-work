"""Extend the original-wrapper constituent manifest with independently checked development steps."""
from pathlib import Path
import json,hashlib,re,datetime
own=Path(__file__).resolve().parent.parent
base=json.loads((own/'checked-modules.json').read_text())
take=['RootSplit','RootTwo','FiniteActive','ActivePartitions','ActivePilot','ActiveFinite','FastSchedule',
      *[f'ActiveGroup{g:02}' for g in range(2,40)],'ActiveCoverage','FiniteNumeric']
result={}
for m in take:
 c=own/(m+'.check.json'); o=own/(m+'.olean')
 if not c.exists() or not o.exists():continue
 v=json.loads(c.read_text());s=(own/(m+'.lean')).read_bytes();l=(own/(m+'.log')).read_bytes()
 if v['exit_code'] or hashlib.sha256(s).hexdigest()!=v['source_sha256']:continue
 assert hashlib.sha256(l).hexdigest()==v['log_sha256']
 assert len(re.findall(rb'\b(sorry|admit|native_decide|axiom)\b',s))==0
 deps=re.findall(r"'([^']+)' depends on axioms: \[([^]]*)\]",l.decode())
 assert all(set(d.split(', '))<={'propext','Classical.choice','Quot.sound'} for _,d in deps)
 result[m]={'source_sha256':v['source_sha256'],'log_sha256':v['log_sha256'],'finished_utc':v['finished_utc'],
            'runner':v['cmd'][0].split('/')[-1],'axiom_reports':dict(deps)}
receipt={'as_of_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'scope':'conditional all-n root and constituent certificate checks',
 'prior_original_wrapper_manifest_sha256':hashlib.sha256((own/'checked-modules.json').read_bytes()).hexdigest(),'additional_kernel_checks':result}
(own/'progress-checks.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(', '.join(result))
