"""Audit original Lean inputs, object bytes, stdout, and axiom reports in the two canonical recurrences."""
import hashlib,json,re,zipfile
from pathlib import Path
area=Path(__file__).resolve().parent
source=area/'16015890875.zip';digest=lambda b:hashlib.sha256(b).hexdigest()
assert source.stat().st_size==1355433 and digest(source.read_bytes())=='1e14d7c1bf6c39ebcfa7f659b0187a4cc710545139fa4e0874372bea619796d3'
z=zipfile.ZipFile(source);assert z.testzip() is None
read=lambda n:json.loads(z.read(n))
runtime=read('runtime.json');assert runtime['worker']=='c25b59688dd6147f5de10244e0d3989dbf64e756' and runtime['formal']=='9097e2f90e66d2f6244209cb1c07f7120d17ec53' and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in runtime['lean']
main=read('transfers.json');assert main['complete'] and main['runtime']==runtime and main['worker']==runtime['worker']
modules={};allowed={'Classical.choice','Quot.sound','propext'}
for path in z.namelist():
 if not path.endswith('.json'):continue
 rec=read(path)
 if not {'source_sha256','olean_sha256','command','axioms'}<=rec.keys():continue
 folder,name=path.rsplit('/',1);name=name[:-5]
 s=z.read(folder+'/sources/'+name+'.lean');o=z.read(folder+'/objects/'+name+'.olean')
 assert digest(s)==rec['source_sha256'] and digest(o)==rec['olean_sha256'] and '-DwarningAsError=true' in rec['command'] and rec['exit']==0 and rec['stderr']=='' and 'warning:' not in rec['stdout']
 assert not re.search(rb'\b(?:sorry|admit|axiom|sorryAx|native_decide)\b',s)
 for d,axs in rec['axioms'].items():
  assert set(axs)<=allowed and "'"+d+"' " in rec['stdout']
 modules[name]={'source_sha256':digest(s),'object_sha256':digest(o),'stdout_sha256':digest(rec['stdout'].encode()),'command':rec['command'],'stdout':rec['stdout'],'axioms':rec['axioms'],'exit':rec['exit']}
assert len(modules)==11 and all(('Transfer'+str(n)) in modules for n in [9,10])
commands={}
for n in ('canonical-import','mathlib-cache','canonical-split-transfers'):
 row=read(n+'.json');assert row['exit']==0 and row['log_sha256']==digest(z.read(n+'.log'));commands[n]=row
cases={}
for i in (9,10):
 k='Case'+str(i);x=main['cases'][k];assert x['complete']
 s=z.read(k+'/sources/Transfer'+str(i)+'.lean').decode()
 exact=s[s.index('theorem next_prime_bound'):s.index(' := by')]
 cases[k]={'statement':exact,'restored_modules':len(x['restored']),'frontier':x['fully_audited_frontier_modules'],'internal':x['fully_audited_internal_modules'],'declaration':next(iter(modules['Transfer'+str(i)]['axioms']))}
report={'status':'PINNED_KERNEL_ACCEPTED','run':47697568090,'job':146233945549,'finished':'2026-12-06T23:26:02Z','original_artifact':16015890875,'original_bytes':source.stat().st_size,'original_sha256':digest(source.read_bytes()),'runtime':runtime,'stock_environment_commands':commands,'cases':cases,'verified_modules':modules,'scope':'The pre-existing canonical Y definition is used in both conditional one-prime extension theorems. The full registered asymptotic problem remains open.'}
(area/'canonical-transfer-audit.json').write_text(json.dumps(report,indent=2)+'\n')
print('Strict modules',len(modules),'genuine axiom reports',sum(len(x['axioms']) for x in modules.values()),'cases',[(k,v['frontier'],v['internal']) for k,v in cases.items()])
