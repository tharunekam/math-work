from pathlib import Path
import subprocess,os,time,hashlib,json
p=Path(__file__).resolve().parent
lean=(p/'../../checker-runtime/lean/bin/lean').resolve()
env=os.environ.copy();env['LEAN_PATH']='.:../erickson-upper/xor-blocks'
rows=[]
for name in ['SevenFiniteCore']+[q.stem for q in sorted(p.glob('SevenFiniteChunk*.lean'))]+['SevenFiniteRows','SevenFiniteFinish']:
    cmd=[str(lean),'-j1','-M600','-o',name+'.olean',name+'.lean'];start=time.monotonic()
    with (p/(name+'.log')).open('wb') as log:
        code=subprocess.run(cmd,cwd=p,stdout=log,stderr=subprocess.STDOUT,env=env).returncode
    rows.append({'source':name,'sha256':hashlib.sha256((p/(name+'.lean')).read_bytes()).hexdigest(),'exit':code,'elapsed_seconds':round(time.monotonic()-start,3),'stdout':(p/(name+'.log')).read_text()})
    (p/'kernel-run.json').write_text(json.dumps(rows,indent=2)+'\n')
    if code:raise SystemExit(code)
