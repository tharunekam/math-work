import hashlib,json,os,pathlib,resource,subprocess,sys,time
name=sys.argv[1]
exe='/workspace/scratch/09373218be96/lean-audit/installed-lean-4.33.1/bin/lean'
src=pathlib.Path(name+'.lean');obj=pathlib.Path(name+'.olean')
cmd=[exe,'-j1','-DElab.async=false','-o',str(obj),str(src)]
start=time.monotonic()
with open(name+'.log','w') as stdout:
 result=subprocess.run(cmd,stdout=stdout,stderr=subprocess.STDOUT,env={**os.environ,'LEAN_PATH':str(pathlib.Path.cwd())})
out={'command':cmd,'exit':result.returncode,'elapsed':round(time.monotonic()-start,3),'peak_kib':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,'source_sha256':hashlib.sha256(src.read_bytes()).hexdigest(),'object_sha256':hashlib.sha256(obj.read_bytes()).hexdigest() if result.returncode==0 else None,'stdout':pathlib.Path(name+'.log').read_text()}
pathlib.Path(name+'-kernel.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out));sys.exit(result.returncode)
