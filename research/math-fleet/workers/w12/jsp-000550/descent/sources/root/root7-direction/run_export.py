from pathlib import Path
import subprocess,sys
P=Path(__file__).resolve().parent
sys.path.insert(0,str(P.parent));from replay_ratio2 import GP,ENV,LANE
D=LANE/'general/ratio2/matching-descent'
args=['../classes.gp','../pair.gp','../shared45.gp','../outer_fields.gp','global.gp',str(P/'export.gp')]
r=subprocess.run([str(GP),'-fq','-s','410M',*args],cwd=D,env=ENV,capture_output=True,timeout=2400)
(P/'export.stderr').write_bytes(r.stderr);assert not r.stderr and r.returncode==0,r.stderr[:750]
lines=[x[6:] for x in r.stdout.splitlines(keepends=True) if x.startswith(b'KDATA ')]
assert len(lines)==34,len(lines);sys.stdout.buffer.write(b''.join(lines))
