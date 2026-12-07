"""Generate opaque propagation equalities and coloring contradictions from a real DPLL branch certificate."""
from pathlib import Path
import argparse,hashlib,json,sys,time
from collections import Counter
d=Path(__file__).resolve().parent;sys.path.insert(0,str(d.parent/'solver'))
from pack_fixture import parse
P=argparse.ArgumentParser(description=__doc__);P.add_argument('tree',type=Path);P.add_argument('root_json',type=Path);P.add_argument('name');P.add_argument('--batch',type=int,default=32);args=P.parse_args()
s=json.loads(args.root_json.read_text());r0,b0=[int(x,16) for x in s['root_state']];raw=args.tree.read_bytes();tree=parse(raw)
mask=(1<<218)-1
def next_state(r,b):
 nb=b
 for v in range(1,109):
  nb|=(r>>v & r>>(2*v))|((r&r>>(2*v))<<v)|((r&r>>v)<<(2*v))
 nb&=mask
 nr=r
 for v in range(1,16):
  start=mask>>(14*v); shifts=[nb>>(j*v) for j in range(15)];pr=[start]
  for x in shifts: pr.append(pr[-1]&x)
  suf=start
  for j in range(14,-1,-1):
   nr|=(pr[j]&suf)<<(j*v)
   suf&=shifts[j]
 return nr&mask,nb
data=[];cnt=Counter()
def visit(node,r,b):
 rr,bb=r,b;n=0
 while not rr&bb:
  new=next_state(rr,bb)
  if new==(rr,bb):break
  n+=1;rr,bb=new
 assert n<220
 if rr&bb:
  cnt['clash']+=1;child='(close_clash (by decide +kernel))'
 elif node.p<218:
  cnt['branch']+=1
  p=node.p
  left=visit(node.left,rr|1<<p,bb);right=visit(node.right,rr,bb|1<<p)
  child=f'(br {p} {left} {right})'
 else:raise ValueError(f'Unclosed candidate leaf {r:x}/{b:x}')
 i=len(data);name='proved_'+args.name+str(i).zfill(4)
 u='('+hex(rr)+', '+hex(bb)+')'
 # Force each ground equation only once and keep the resulting theorem opaque.
 source=f'theorem {name} : ClosedState 218 ({hex(r)}, {hex(b)}) :=\n  close_advance (u := {u}) (n := {n}) (by decide +kernel) {child}\n'
 data.append(source);cnt['rounds']+=n
 return name
top=visit(tree,r0,b0)
out=[]
for i in range(0,len(data),args.batch):
 name=args.name+'Part'+str(i//args.batch).zfill(3)
 deps=out[-1] if out else 'LaneCheck'
 src=f'prelude\nimport {deps}\nnamespace OMA.W315FirstRed\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n'+'\n'.join(data[i:i+args.batch])+'\nend OMA.W315FirstRed\n'
 if i+args.batch>=len(data):
  src+=f'\n#print axioms OMA.W315FirstRed.{top}\n'
 (d/(name+'.lean')).write_text(src);out.append(name)
rec=dict(source_tree_sha256=hashlib.sha256(raw).hexdigest(),seed=s['root_state'],theorem='OMA.W315FirstRed.'+top,counts=dict(cnt),total=len(data),modules=out,pin='819816b2e0a3bf405af45ae5c7af2491d8f5bee6')
(d/(args.name+'.json')).write_text(json.dumps(rec,indent=2)+'\n');print(args.name,len(data),cnt,'batches',len(out),flush=True)
