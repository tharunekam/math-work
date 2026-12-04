from pathlib import Path
import json
R=Path(__file__).resolve().parents[1];B=R/'root';T={}
def put(n,d,o,c,m=[],ex=[]):T[n]=dict(cwd=d,target=o,command=c,manifests=[[d+'/'+v,d] for v in m],extra=ex)
for n in ['support','factors']:
 d='general/length7-'+n
 put('seven-'+n,d,'replay.txt',['@PYTHON','replay.py','--gp','@GP'],['MANIFEST.sha256'])
if (R/'c/length7-local/MANIFEST.sha256').exists():
 d='c/length7-local'
 for n in ['local','unit_primes']:
  put('seven-'+n,d,n+'.json',['@PYTHON',n+'.py'],['MANIFEST.sha256'])
d='root/shifted-rows'
if (R/d/'overlaps.json').exists():put('shifted-row-overlaps',d,'overlaps.json',['@PYTHON','overlaps.py'],[],[d+'/'+n for n in ['overlaps.py','overlaps.json','ROWS.md']])
d='general/length7-poles'
if (R/d/'MANIFEST.sha256').exists():
 put('seven-poles',d,'poles.json',['@PYTHON','poles.py'],['MANIFEST.sha256'])
(B/'checkpoint27-tasks.json').write_text(json.dumps(T,indent=2)+'\n')
