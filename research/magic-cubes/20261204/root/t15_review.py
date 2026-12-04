"""Replay the proof tables and exact height bounds for the numerical t=15 strip."""
from pathlib import Path
import datetime,hashlib,json,os,subprocess,sys

root=Path(__file__).resolve().parents[1]
work=root/'w14_t15'
gp=root/'elliptic/runtime/usr/bin/gp-2.17'
env=os.environ.copy()
env['LD_LIBRARY_PATH']=str(root/'elliptic/runtime/usr/lib/x86_64-linux-gnu')
receipts=[]
commands=[([str(gp),'-fq','-s','128M','local_verify.gp'],'t15_native_replay.log'),
          ([sys.executable,'verify_stages.py'],'t15_stages_replay.log'),
          ([sys.executable,'height_floor.py'],'t15_height_replay.log')]
for command,name in commands:
    run=subprocess.run(command,cwd=work,env=env,text=True,capture_output=True,timeout=180)
    (root/'root'/name).write_text(run.stdout)
    assert run.returncode==0 and not run.stderr.strip(), (name,run.returncode,run.stderr)
    if name=='t15_native_replay.log':
        assert run.stdout==(work/'native_tables.hex').read_text()
    receipts.append({'command':command,'cwd':str(work),'exit_status':run.returncode,
                     'stdout_file':'root/'+name,'stderr':'',
                     'stdout_sha256':hashlib.sha256(run.stdout.encode()).hexdigest()})
L=[226456877,1023254724,1426725294];U=[1009574597,1278295554,1576954824]
assert len({u**3-l**3 for u,l in zip(U,L)})==1
h=21174;b=193062509277365
assert L[2]**3-L[1]**3==b*h**3
P=(121582267716,42203758351845636);Q=(164250273756,66445969995525996)
for x,y in [P,Q]: assert y*y==x*x*x-432*b*b
files=['local_verify.gp','verify_primes.gp','native_tables.hex','verify_stages.py',
       'height_floor.py','stages.tsv','positive_strip.md','sat.log']
data={'scope':'Ordinary auxiliary theorem for one numerical strip; does not exclude a third column',
      'checked_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),
      'receipts':receipts,'root_point_identities':True,
      'source_sha256':{p:hashlib.sha256((work/p).read_bytes()).hexdigest() for p in files},
      'root_lean_check':False}
(root/'root/t15_review_receipts.json').write_text(json.dumps(data,indent=2)+'\n')
print(json.dumps({'all_replays_exit_zero':True,'native_tables_byte_exact':True,
                  'receipts_file':'root/t15_review_receipts.json'}))
