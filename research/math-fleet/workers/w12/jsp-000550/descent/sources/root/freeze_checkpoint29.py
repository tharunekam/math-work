from pathlib import Path
import json
R=Path(__file__).resolve().parents[1];B=R/'root';T={}
def put(n,d,o,c,m=[],ex=[]):T[n]=dict(cwd=d,target=o,command=c,manifests=[[d+'/'+v,d] for v in m],extra=ex)
d='general/last-two-review'
for n,src,target in [('actual-index-three','check.py','check.json'),('third-terminal','terminal_crosscheck.py','terminal.json')]:
 put(n,d,target,['@PYTHON',src],['MANIFEST.sha256'])
d='root/certified-overlap'
put('fresh-overlap-kernel',d,'clean.json',['@PYTHON','clean.py'],[],[d+'/clean.py',d+'/clean.json']+['c/'+n+'.lean' for n in ['Transport','SeamDivisors','CertifiedOverlap']])
d='search2/length7-pencil'
if (R/d/'PENCIL_SHA256SUMS').exists():
 put('generic-pencil',d,'grid.json',['@PYTHON','grid.py'],['PENCIL_SHA256SUMS']);put('specialized-finite',d,'finite.json',['@PYTHON','finite.py'],['PENCIL_SHA256SUMS'],['general/length7-factors/factors.json'])
d='c/gaudron-audit'
if (R/d/'MANIFEST.sha256').exists():
 for n,f,target,cmd in [('gaudron-recalculation','verify.py','numeric.json',[]),('bound-to-periods','inputs.py','analytic.json',[]),('nonperiodicity-witnesses','replay_witnesses.py','witnesses.json',['--gp','@GP'])]:
  put(n,d,target,['@PYTHON',f]+cmd,['MANIFEST.sha256'])
(B/'checkpoint29-tasks.json').write_text(json.dumps(T,indent=2)+'\n')
