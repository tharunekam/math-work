import hashlib,json,os,re,shutil,subprocess,sys,time
from pathlib import Path
base=Path(__file__).resolve().parent;out=Path(sys.argv[1]).resolve();out.mkdir(exist_ok=False)
lean=Path(sys.argv[2]).resolve();ver=subprocess.check_output([lean,'--version'],text=True).strip()
assert '4.33.1'in ver and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'in ver
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();env=dict(os.environ,LEAN_PATH=str(out)+os.pathsep+str(base)+os.pathsep+os.environ['LEAN_PATH']);rows=[]
for n,count in [('OldInterval',1),('Cover810047',2)]:
 s=out/(n+'.lean');shutil.copy2(base/s.name,s);obj=s.with_suffix('.olean')
 cmd=[str(lean),'-j1','-M1250','-DElab.async=false','-DwarningAsError=true','--json','--root='+str(out),'-o',str(obj),str(s)]
 t=time.monotonic();p=subprocess.run(cmd,env=env,cwd=out,capture_output=True);raw=p.stdout+p.stderr
 msgs=[json.loads(l) for l in raw.splitlines() if l];aud=[m['data']for m in msgs if 'axioms'in m['data']];ax={a for m in aud for g in re.findall(r'\[([^\]]*)\]',m)for a in g.split(', ')}
 ok=p.returncode==0 and len(aud)==count and all(m['severity']=='information'for m in msgs)and ax<={'propext','Classical.choice','Quot.sound'}and obj.exists()
 rows.append(dict(name=n,accepted=ok,source_sha256=sha(s),object_sha256=sha(obj)if obj.exists()else None,argv=cmd,exit=p.returncode,elapsed=round(time.monotonic()-t,3),stdout=raw.decode()))
 (out/'clean-root.json').write_text(json.dumps(dict(release=ver,modules=rows,ld_library_path=env.get('LD_LIBRARY_PATH'),lean_path=env['LEAN_PATH']),indent=2)+'\n')
 print(n,p.returncode,ok,flush=True)
 if not ok:sys.exit(1)
