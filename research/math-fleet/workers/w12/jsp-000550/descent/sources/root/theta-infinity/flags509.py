from pathlib import Path
import json,tempfile,subprocess,sys,ast
P=Path(__file__).resolve().parent;R=P.parents[1];sys.path.insert(0,str(R/'root'));from replay_ratio2 import GP,ENV
B=R/'general/ratio2';rows=[r for r in json.loads((P/'nodal-data.json').read_text())if r[2] in [1,5]];assert not any(t==2 for t,z,j in rows)
with tempfile.TemporaryDirectory() as s:
 f=Path(s)/'rows.gp';f.write_text('cells='+str(rows)+';\n')
 a=subprocess.run([str(GP),'-fq','-s','450M',*[str(B/k)for k in ['classes.gp','pair.gp','shared45.gp','outer_fields.gp','matching-descent/global.gp']],str(f),str(P/'flags509.gp')],env=ENV,capture_output=True,cwd=s,timeout=1200)
 assert a.returncode==0 and not a.stderr,a.stderr[:2200]
 rr=[ast.literal_eval(s[5:])for s in a.stdout.decode().splitlines()if s.startswith('LIFT ')];fl=[ast.literal_eval(s[7:])for s in a.stdout.decode().splitlines()if s.startswith('LABELS ')];assert len(rr)==len(rows) and len(fl)==1
 out=[u for u,v in rr if v];assert ([8*pow(7,-1,509)%509,-822*pow(343,-1,509)%509,5] in out),out
 print(json.dumps(dict(labels=fl[0],all=rr,counts=[sum(u[2]==j for u in out)for j in [1,5]],original_solved=False),separators=(',',':')))
