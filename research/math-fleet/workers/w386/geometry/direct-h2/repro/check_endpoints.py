"""Run isolated pinned-kernel probes on the actual emitted source table, including the longest ordered RUP row."""
from pathlib import Path
from hashlib import sha256
import json,sys,subprocess,os,time,shutil,resource
from render_endpoints import Q,OUT,N
def main(key):
 src=OUT/'engine';work=src/(key+'-flat1');q=src/(key+'-kernel');q.mkdir(exist_ok=True);m=json.loads((work/'manifest.json').read_text())
 for name,path in {'GroundTable':src/(key+'-source-table.lean'),'GroundBase':src/(key+'-ground')/'GroundBase.lean','FlatLearned':work/'FlatLearned.lean','FlatHints':work/'FlatHints.lean','FlatBase':work/'FlatBase.lean'}.items():
  txt=path.read_text().replace('import Basis','import GroundTable');(q/(name+'.lean')).write_text(txt)
 lean=Q.parents[2]/'checker-runtime/lean/bin/lean';env=dict(os.environ,LEAN_PATH=':'.join(map(str,[q,N,Q])));out=[]
 def run(name,mod):
  f=q/(name+'.lean');t=time.monotonic()
  try:
   p=subprocess.run([str(lean),'-j1','-M','830','-DmaxHeartbeats=0','-DmaxRecDepth=100000']+(['-o',name+'.olean'] if mod else [])+[name+'.lean'],cwd=q,env=env,capture_output=True,timeout=90);rc=p.returncode;logs=(p.stdout+p.stderr).decode(errors='replace')
  except subprocess.TimeoutExpired as e:rc=124;logs=(e.stdout or b'').decode(errors='replace')
  rec={'name':name,'exit':rc,'seconds':round(time.monotonic()-t,3),'sha256':sha256(f.read_bytes()).hexdigest(),'stdout':logs[-450:]};out.append(rec);print(key,rec,flush=True);(q/'probes.json').write_text(json.dumps(out,indent=2)+'\n');return rc==0 and (not mod or (q/(name+'.olean')).stat().st_size>1024)
 for name in ['GroundTable','GroundBase','FlatHints','FlatLearned','FlatBase']:
  if not run(name,True):return
 n=m['base'];last=m['last'];geo='import GroundBase\nnamespace endpointProbe\n'
 for j in [0,n//2,n-1]:geo+=f'theorem geo{j} : W386Ground.checkAt {j}=true := by decide +kernel\n'
 (q/'GeometrySamples.lean').write_text(geo+f'end endpointProbe\n#print axioms endpointProbe.geo{n-1}\n');run('GeometrySamples',False)
 for j in [n,last,m['probes'][2]]:
  name='Numeric'+str(j);(q/(name+'.lean')).write_text(f'import FlatBase\n#time theorem {name} : W386Flat.good {j}=true := by decide +kernel\n#print axioms {name}\n');run(name,False)
if __name__=='__main__':
 for k in sys.argv[1:]:main(k)

