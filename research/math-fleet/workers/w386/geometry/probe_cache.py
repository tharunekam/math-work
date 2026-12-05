"""Pinned pure Lean checks for cached reconstructed rows and the final empty clause."""
from pathlib import Path
import os,time,json,subprocess,sys
Q=Path(__file__).resolve().parent;mode=sys.argv[1];J=Q/('cache-'+mode);z=json.loads((J/'manifest.json').read_text())
LEAN=Q.parents[2]/'checker-runtime/lean/bin/lean';os.environ['LEAN_PATH']=str(J)+':'+str(Q)
out=[];probes=[('last','W386Joined.last = W386Resolution.bottom')]+[(f'row{i}',f'W386Joined.good {i} = true') for i in z['probes']]
if len(sys.argv)>2:
 probes=[(f'row{i}',f'W386Joined.good {i} = true') for i in map(int,sys.argv[2:])]
for name,prop in probes:
 f=J/(name+'.lean');f.write_text('import Joined\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n#time theorem '+name+' : '+prop+' := by decide +kernel\n#print axioms '+name+'\n')
 t=time.monotonic()
 try:
  p=subprocess.run([str(LEAN),'-j1','-M','800',f.name],cwd=J,capture_output=True,timeout=70)
  rc=p.returncode;log=(p.stdout+p.stderr).decode()
 except subprocess.TimeoutExpired as e:rc=124;log=(e.stdout or b'').decode()
 d={'probe':name,'wall_sec':round(time.monotonic()-t,3),'returncode':rc,'stdout':log[-1000:]};print(d,flush=True);out.append(d)
 (J/('numeric-probes'+(('-'+sys.argv[2]) if len(sys.argv)>2 else '')+'.json')).write_text(json.dumps(out,indent=2)+'\n')
 if rc not in (0,124,-9):break

