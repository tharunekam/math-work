from pathlib import Path
import json
R=Path(__file__).resolve().parents[1];B=R/'root';T={}
def put(n,d,o,c,m=[],ex=[]):T[n]=dict(cwd=d,target=o,command=c,manifests=[[d+'/'+v,d] for v in m],extra=ex)
d='search2/last-two-five'
put('last-two-everything',d,'replay.json',['@PYTHON','replay.py','--gp','@GP','--integrals'],['LAST_TWO_SHA256SUMS'])
d='root/binomial-seven-ratios'
put('independent-unrestricted-terminal',d,'last_two_farey.json',['@PYTHON','last_two_farey.py'],[],[d+'/last_two_farey.py',d+'/last_two_farey.json','root/arch-height/farey.py'])
put('combine-five-classifications',d,'combine.json',['@PYTHON','combine.py'],[],[d+'/combine.py',d+'/combine.json',d+'/README.md'])
d='c/length7-global'
put('seven-rank-lower',d,'rank_lower.json',['@PYTHON','rank_lower.py'],['MANIFEST.sha256'])
d='general/length7-bypass'
if (R/d/'MANIFEST.sha256').exists():
 put('seven-bypass-tests',d,'replay.txt',['@PYTHON','replay.py','--gp','@GP'],['MANIFEST.sha256'])
(B/'checkpoint28-tasks.json').write_text(json.dumps(T,indent=2)+'\n')
