from pathlib import Path
import sys,subprocess,datetime,json,time
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from replay_ratio2 import LANE,GP,ENV,sha
D=Path(__file__).resolve().parent;b=LANE/'c/ratio6'
paths=[(b/'../next-ratio/fields.gp').resolve(),b/'pair.gp',D/'trace_control.gp']
h={str(p.relative_to(LANE)):sha(p) for p in paths};t=time.monotonic()
r=subprocess.run([str(GP),'-fq','-s','410M',*map(str,paths)],cwd=b,env=ENV,capture_output=True,timeout=600)
(D/'trace-control.stdout').write_bytes(r.stdout);(D/'trace-control.stderr').write_bytes(r.stderr)
assert not r.stderr and r.returncode==0,(r.returncode,r.stderr[:1400])
assert 'VERIFIED Tr(R)' in r.stdout.decode() and h=={str(p.relative_to(LANE)):sha(p) for p in paths}
v=dict(source_sha256=h,returncode=r.returncode,stderr_empty=True,stdout_sha256=sha(D/'trace-control.stdout'),gp_sha256=sha(GP),seconds=time.monotonic()-t,finished_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),scope='Nonzero distinguished class b is a trace; neither h40 nor c is certified to be a Selmer corestriction.')
(D/'trace-control.receipt.json').write_text(json.dumps(v,indent=2)+'\n');print(r.stdout.decode().splitlines()[-2:]);print(v['seconds'])
