"""Check the two other withheld canonical guards directly, preserving true original certificates."""
from pathlib import Path
import gzip,json,subprocess,sys
here=Path(__file__).resolve().parent
roots=json.loads(gzip.decompress((here.parents[1]/'historical-six/projected-units/catalogue14/secondary/source-guards.json.gz').read_bytes()))
out=here/'withheld';out.mkdir(exist_ok=True)
v=int(sys.argv[1]);g=roots[v];assert v in [1242,1705]
tasks=[('direct',g)];ext=[-207]if v==1242 else [];choices=[241,243]if v==1242 else[234,235]
for i,x in enumerate(choices):tasks.append(('red'+str(x),g+ext+[-k for k in choices[:i]]+[x]))
for tag,guard in tasks:
 name=f'case{v}-{tag}';req=out/(name+'-request.json');req.write_text(json.dumps(dict(id=name,guard=guard)));dest=out/(name+'.json')
 if not dest.exists():subprocess.run([sys.executable,str(here/'native_branch.py'),str(req),'140',str(out)],check=True)
 r=json.loads(dest.read_text())
 if tag=='direct' and r['exit']==20:break
