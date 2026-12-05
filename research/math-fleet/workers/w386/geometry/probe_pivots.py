from pathlib import Path
import json,sys,time,subprocess,os,resource
Q=Path(__file__).resolve().parent;d=Q/('cheap-'+sys.argv[1]+'-'+sys.argv[2]);clock=Q.parents[2]/'checker-runtime/lean/bin/lean';ground=Q.parent/'native/H3-c48-ground';cache=Q/('cache-'+sys.argv[1]+'-'+sys.argv[2]);os.environ['LEAN_PATH']=':'.join(map(str,[d,cache,ground,Q.parent/'native',Q/'lex-H3-c48',Q/'lex-geometry',Q]));rows=[]
def test(name,mod=False):
 p=d/(name+'.lean');t=time.monotonic();rc=None;cmd=[str(clock),'-j1','-M','830']+(['-o',name+'.olean'] if mod else [])+[p.name]
 try:
  z=subprocess.run(cmd,cwd=d,env=os.environ,capture_output=True,timeout=90)
  rc=z.returncode;log=(z.stdout+z.stderr).decode(errors='replace')
 except subprocess.TimeoutExpired as e:rc=124;log=(e.stdout or b'').decode(errors='replace')
 r={'module':name,'wall':round(time.monotonic()-t,3),'max_process_rss_kb':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,'returncode':rc,'output':log[-350:]};rows.append(r);(d/'pinned-probes.json').write_text(json.dumps(rows,indent=2)+'\n');print(r,flush=True);return rc
if len(sys.argv)<4:
 for f in ['Reasons','Pivots','Ground']:
  if test(f,True)!=0:sys.exit(2)
for i in (sys.argv[3:] or ['8550','8927','10556']):
 n='cheap'+i;(d/(n+'.lean')).write_text('import Ground\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n#time theorem '+n+' : W386CheapGround.good '+i+' = true := by decide +kernel\n#print axioms '+n+'\n');test(n)

