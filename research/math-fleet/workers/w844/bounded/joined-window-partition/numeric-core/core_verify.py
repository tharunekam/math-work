from pathlib import Path
import datetime, hashlib, json, os, time, sys
import subprocess, shutil
d=Path(__file__).resolve().parent
base=d.parents[1]/'native-lean'
extra=os.environ.get("W844_MODULE_PATH","")
original=dict(os.environ,LEAN_PATH=os.pathsep.join([str(d),extra]) if extra else str(d))
local=base/'toolchains/lean-4.33.1-linux/bin/lean'
lean=Path(os.environ.get('W844_LEAN') or (str(local) if local.is_file() else shutil.which('lean') or 'lean'))
for name in sys.argv[1:]:
    src=d/(name+'.lean')
    args=[str(lean),'-j','1','-M','750','-o',name+'.olean',name+'.lean']
    start=time.monotonic()
    now=lambda:datetime.datetime.now(datetime.timezone.utc).isoformat()
    begin=now()
    with (d/(name+'.stdout')).open('w') as stdout,(d/(name+'.stderr')).open('w') as stderr:
        proc=subprocess.Popen(args,env=original,cwd=d,stdout=stdout,stderr=stderr)
        _,code,usage=os.wait4(proc.pid,0)
    result={'start':begin,'end':now(),'command':args,'seconds':round(time.monotonic()-start,3),'exit':os.waitstatus_to_exitcode(code),'maximum_rss_kib':usage.ru_maxrss,'user_cpu_seconds':round(usage.ru_utime,3),'system_cpu_seconds':round(usage.ru_stime,3),'source_sha256':hashlib.sha256(src.read_bytes()).hexdigest(),'stdout':(d/(name+'.stdout')).read_text(),'stderr':(d/(name+'.stderr')).read_text(),'lean':subprocess.check_output([lean,'--version'],text=True).strip()}
    receipt_path = d/(name+'.receipt.json')
    pending = receipt_path.with_suffix('.pending')
    pending.write_text(json.dumps(result,indent=2)+'\n')
    pending.replace(receipt_path)
    print(name,result['exit'],result['seconds'],result['stdout'][-1300:],result['stderr'][-200:],flush=True)
    if result['exit']!=0:sys.exit(1)
