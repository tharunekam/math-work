"""Split a quota proof at declaration boundaries; each module reuses the checked preceding declarations."""
import argparse,hashlib,json,subprocess,sys
from pathlib import Path
p=argparse.ArgumentParser()
p.add_argument('q',nargs=3,type=int);p.add_argument('--chunk',type=int,default=800);p.add_argument('--budget',type=int,default=150)
a=p.parse_args();slug=''.join(map(str,a.q));main='TripleCase'+slug
source=Path(main+'.lean')
subprocess.run([sys.executable,'-I',str(Path(__file__).resolve().with_name('gen_triple.py')),str(source),*map(str,a.q),'--budget',str(a.budget)],check=True)
root=json.loads(source.with_suffix('.json').read_text())
lines=[l.replace('private theorem','theorem',1) for l in source.read_text().splitlines() if l.startswith('private theorem node')]
assert len(lines)==root['nodes']
mods=[];last='Triple92';space='Green17Upper.Quota92.Q'+slug
for pos in range(0,len(lines),a.chunk):
    m=main+'P'+f'{pos//a.chunk:03}'
    data='\n'.join(['import '+last,'','namespace '+space,'set_option maxHeartbeats 0','set_option maxRecDepth 100000','']+lines[pos:pos+a.chunk]+['','end '+space,''])
    Path(m+'.lean').write_text(data);mods.append(m);last=m
label=root['root']
raw='\n'.join(['import '+last,'import LiteralTriple','','namespace Green17Upper.Quota92','',f'theorem {label} : triple {a.q[0]} {a.q[1]} {a.q[2]}=false := triple_of_walk {a.q[0]} {a.q[1]} {a.q[2]} Q{slug}.node{len(lines)-1}',f'#print axioms {label}','end Green17Upper.Quota92',''])
source.write_text(raw);mods.append(main)
Path('module-order.txt').write_text('\n'.join(mods)+'\n')
root['physical_modules']=[{'name':m,'source_sha256':hashlib.sha256(Path(m+'.lean').read_bytes()).hexdigest()} for m in mods]
Path('quota-manifest.json').write_text(json.dumps(root,indent=2)+'\n')
