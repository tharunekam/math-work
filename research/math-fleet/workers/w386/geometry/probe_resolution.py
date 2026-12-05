"""Pinned Lean kernel prefix probes over the entire rendered source table."""
from pathlib import Path
import sys,time,hashlib,subprocess,json,os,resource
Q=Path(__file__).resolve().parent; ROOT=Q.parents[2]; LEAN=(ROOT/'checker-runtime/lean/bin/lean').resolve()
mode=sys.argv[1];job=Q/('kernel-'+mode);os.environ['LEAN_PATH']=str(Q)+':'+str(job)
config=json.loads((Q/(mode+'-resolution-data.json')).read_text());expect=json.loads((job/'expected.json').read_text());results=[]
def call(name,cmd,tm):
 before=time.monotonic()
 try:
  p=subprocess.run(cmd,cwd=job,env=os.environ,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=tm)
  code=p.returncode;output=p.stdout.decode(errors='replace')
 except subprocess.TimeoutExpired as e:
  code=124;output=(e.stdout or b'').decode(errors='replace')
 result={'name':name,'wall_sec':round(time.monotonic()-before,3),'returncode':code,'output':output[-1000:]};results.append(result);print(result,flush=True);record();return result
def record():
 (job/'numeric-kernel-probes.json').write_text(json.dumps({'mode':mode,'data_sha256':config['numeric_sha256'],'checks':results},indent=2)+'\n')
out=job/'ResolutionData.olean'
if len(sys.argv)<3 or sys.argv[2]!='reuse':
 r=call('definitions',[str(LEAN),'-j1','-M','850','-o','ResolutionData.olean','ResolutionData.lean'],110)
 if r['returncode'] or not out.is_file() or out.stat().st_size<100:sys.exit(2)
for n in map(int,sys.argv[3:] or ['1','4','16','40','80','160']):
 a,b=expect[str(n)]
 nm='prefix'+str(n);(job/(nm+'.lean')).write_text(f'import ResolutionData\nopen W386Resolution W386Compact\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n#time theorem {nm} : finish ctx {n} {config["base"]+n-1} = ⟨0x{a:x},0x{b:x}⟩ := by decide +kernel\n#print axioms {nm}\n')
 r=call(nm,[str(LEAN),'-j1','-M','850',nm+'.lean'],100)
 if r['returncode'] or 'depends on axioms' not in r['output']:break

