"""Compare full compressed reasons with their independently read exact numeric lowerings."""
from pathlib import Path
import sys,os,time,json,subprocess,resource
Q=Path(__file__).resolve().parent; mode,which=sys.argv[1:3];j=Q/('scalar-'+mode+'-'+which);c=Q.parents[2]/'checker-runtime/lean/bin/lean'
os.environ['LEAN_PATH']=':'.join(map(str,[j,Q/('cheap-'+mode+'-'+which),Q/('cache-'+mode+'-'+which),Q.parent/'native/H3-c48-ground',Q.parent/'native',Q/'lex-H3-c48',Q/'lex-geometry',Q]));out=[]
def test(name,mod=False):
 t=time.monotonic();cmd=[str(c),'-j1','-M','830']+(['-o',name+'.olean'] if mod else [])+[name+'.lean']
 try:
  p=subprocess.run(cmd,cwd=j,capture_output=True,timeout=70);rc=p.returncode;logs=(p.stdout+p.stderr).decode()
 except subprocess.TimeoutExpired as e:rc=124;logs=(e.stdout or b'').decode()
 r={'name':name,'wall':round(time.monotonic()-t,3),'exit':rc,'maxchildrss':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,'stdout':logs[-350:]};print(r,flush=True);out.append(r);(j/'mixed-actual.json').write_text(json.dumps(out,indent=2)+'\n');return rc
if test('ScalarMixedGround',True):sys.exit(1)
for n in [8550]:
 for stride in [0,4,2,8]:
  fn='compressed'
  id='m'+str(stride)+fn+str(n);(j/(id+'.lean')).write_text('import ScalarMixedGround\nopen W386ScalarMixedGround\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n#time theorem '+id+' : good '+str(stride)+' '+fn+' '+str(n)+' = true := by decide +kernel\n#print axioms '+id+'\n')
  test(id)

