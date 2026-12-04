from pathlib import Path
import json,tempfile,ast,sys,subprocess
H=Path(__file__).resolve().parent;R=H.parents[1];sys.path.insert(0,str(R/'root'));from replay_ratio2 import GP,ENV
B=R/'general/ratio2';d=json.loads((B/'twist7-certificate/final.json').read_text());Ds=[(t,z)for i,t,z,v in d['dyadic_disks']if 13975888 in v and i==0];assert len(Ds)==32
with tempfile.TemporaryDirectory() as raw:
 P=Path(raw);f=P/'data.gp';f.write_text('dys='+str([list(row)for row in Ds])+';\n')
 args=[str(GP),'-fq','-s','400M',*[str(B/n)for n in ['classes.gp','pair.gp','shared45.gp','outer_fields.gp','matching-descent/global.gp']],str(f),str(H/'dyadic.gp')]
 a=subprocess.run(args,cwd=P,env=ENV,capture_output=True,timeout=1200);assert not a.stderr and a.returncode==0,a.stderr[:1300]
 rows=[ast.literal_eval(s[7:])for s in a.stdout.decode().splitlines()if s.startswith('DYSIGN ')];assert len(rows)==32
 print(json.dumps(rows,separators=(',',':')))
