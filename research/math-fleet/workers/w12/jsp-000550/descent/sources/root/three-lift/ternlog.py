from pathlib import Path
import json,itertools,ast,sys,subprocess,tempfile
H=Path(__file__).resolve().parent;R=H.parents[1];B=R/'general/ratio2';sys.path.insert(0,str(R/'root'));from replay_ratio2 import GP,ENV
old=[tuple(a[:2])for a in json.loads((H/'targets.json').read_text())];cur={(t,k)for t,k in itertools.product(range(3),repeat=2) if t}
def qp(t,k):return (t**5-2)*k**4-5*(t**3-2)*k*k+4*(t-2)
for e in range(1,10):
 m=3**e
 if e>1:cur={(t+a*m//3,k+b*m//3) for t,k in cur for a,b in itertools.product(range(3),repeat=2)}
 cur={(t,k)for t,k in cur if qp(t,k)%m==0}
 if e>=5:cur={(t,k)for t,k in cur if (t%243,(2*(t**5-2)*k*k-5*(t**3-2))%243)in old}
ds=sorted({(t%729,(2*(t**5-2)*k*k-5*(t**3-2))%729)for t,k in cur})
prog=(B/'twist7-certificate/bad3log.gp').read_text().replace('m=243','m=729').replace('r[2],5)','r[2],6)')
with tempfile.TemporaryDirectory() as tmp:
 P=Path(tmp);(P/'even.gp').write_text((B/'twist4-certificate/even.gp').read_text());(P/'bad3log_cells.gp').write_text('disksJ='+str([list(k)for k in ds])+';\n');f=P/'lift.gp';f.write_text(prog)
 a=subprocess.run([str(GP),'-fq','-s','480M',f],cwd=P,capture_output=True,env=ENV,timeout=1000);assert a.returncode==0 and not a.stderr,a.stderr[:450]
 out=a.stdout.decode().splitlines();gr,=[ast.literal_eval(l[11:])for l in out if l.startswith('GENERATORS ')];disk=[ast.literal_eval(l[8:])for l in out if l.startswith('TERNLOG ')];assert [tuple(u)for u,v in disk]==ds
 oldgr=json.loads((B/'twist7-certificate/final.json').read_text())['ternary_logs'][0];assert gr==oldgr
 print(json.dumps(dict(initial=old,disks=ds,modulus=729,logarithm_modulus=81,generators=gr,logs=disk,original_solved=False),separators=(',',':')))
