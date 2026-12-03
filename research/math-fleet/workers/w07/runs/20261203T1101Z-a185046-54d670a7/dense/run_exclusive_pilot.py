from pathlib import Path
from hashlib import sha256
import os,datetime as dt,subprocess,sys,time,json
p=Path(__file__).resolve().parent
r=p.parents[1]/'runtime'
shared=Path('/workspace/scratch/993f2fea07fd/lean-env')
source=(p/(sys.argv[1] if len(sys.argv)>1 else 'CombinedPilot.lean')).resolve()
name=sys.argv[2] if len(sys.argv)>2 else 'pilot'
def now():return dt.datetime.now(dt.timezone.utc).isoformat()
env=dict(os.environ)
env.update(PATH=str(shared/'lean-4.33.1-linux/bin')+':'+env['PATH'],MATHLIB_NO_CACHE_ON_UPDATE='1',
           GIT_OPTIONAL_LOCKS='0',GIT_TERMINAL_PROMPT='0',XDG_CACHE_HOME='/tmp',MATHLIB_CACHE_DIR='/tmp/mathlib')
command=['flock','--exclusive','--timeout','1200','--conflict-exit-code','75',str(shared/'runtime.lock'),'bash','-c','date -u "+canonical exclusive lock acquired %FT%TZ"; exec "$@"','bash','bwrap','--ro-bind','/','/','--dev','/dev',
         '--proc','/proc','--tmpfs','/tmp','--chdir',str(r/'formal'),'--','stdbuf','-oL','-eL','lake','env','lean','-j1',str(source)]
receipt={'started_utc':now(),'file_sha256':sha256(source.read_bytes()).hexdigest(),'source_file':str(source),'command':command,
         'status':'running'}
receiptfile=p/(name+'-receipt.json');receiptfile.write_text(json.dumps(receipt,indent=2)+'\n')
with (p/(name+'.log')).open('w',buffering=1) as log:
    begun=time.monotonic()
    proc=subprocess.Popen(command,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,bufsize=1)
    for line in proc.stdout:
        log.write(f'{time.monotonic()-begun:.3f} {line}')
    result=proc.wait()
receipt.update(exit_code=result,finished_utc=now(),elapsed_seconds=round(time.monotonic()-begun,3),status='finished')
receiptfile.write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps({k:receipt[k] for k in ['started_utc','finished_utc','exit_code','elapsed_seconds','file_sha256']}))
sys.exit(result)
