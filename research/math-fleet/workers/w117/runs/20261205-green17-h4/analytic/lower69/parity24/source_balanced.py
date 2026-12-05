"""Bind each used balanced-tree clause to the true original 278-cell coloring and its actual count of red even positions."""
from pathlib import Path
import json,sys,hashlib
n=278
cnf,layout,proofdir,out=map(Path,sys.argv[1:5]);out.mkdir(parents=True,exist_ok=True)
mapping={int(k):v for k,v in json.loads((proofdir/'initial-map.json').read_text()).items()}
spec=json.loads((proofdir/'manifest.json').read_text())
with cnf.open() as f:
 header=f.readline().split();target=[tuple(map(int,line.split()[:-1])) for line in f]
assert header[:2]==['p','cnf'] and len(target)==int(header[3])
rows=[];details=[];gates={};tags={}
def append(c,info):
 rows.append(tuple(c));details.append(info)
for d in range(1,139):
 for a in range(n-2*d):
  append([-(a+1),-(a+d+1),-(a+2*d+1)],('free',a,d))
for d in range(1,18):
 for a in range(n-16*d):
  append([a+j*d+1 for j in range(17)],('hit',a,d))
vcount=n;nodes=[]
def neg(x):return not x if type(x)==bool else -x
def clause(ls,kind):
 v=[]
 for l in ls:
  if l is True:return
  if l is False:continue
  if -l in v:return
  if l not in v:v.append(l)
 append(v,kind)
def combine(x,y):
 global vcount
 s,w,L=x;right,v,R=y;assert s+w==right
 zlen=min(w+v,12);Z=[True]+list(range(vcount+1,vcount+1+zlen));vcount+=zlen
 for k,g in enumerate(Z[1:],1):gates[g]=(s,w+v,k)
 for i in range(len(L)):
  for j in range(len(R)):
   if i+j:
    k=min(i+j,zlen)
    clause([neg(L[i]),neg(R[j]),Z[k]],('lower',s,w,v,i,j,k,L[i],R[j],Z[k]))
   k=i+j+1
   if k<=zlen:
    a=L[i+1] if i+1<len(L) else False;b=R[j+1] if j+1<len(R) else False
    clause([a,b,neg(Z[k])],('upper',s,w,v,i,j,k,a,b,Z[k]))
 nodes.append(dict(start=s,length=w+v,left=w,right=v,first=Z[1],width=zlen))
 return s,w+v,Z
def rec(xs):
 if len(xs)==1:return xs[0]
 m=len(xs)//2;return combine(rec(xs[:m]),rec(xs[m:]))
leaves=[(j,1,[True,2*j+1]) for j in range(139)]
root=rec(leaves);top=root[2][12];append([-top],('cap',top))
assert rows==target and vcount==int(header[2]) and nodes==json.loads(layout.read_text())
def write(name,ss):
 p=out/(name+'.lean');p.write_text('\n'.join(ss)+'\n')
 return hashlib.sha256(p.read_bytes()).hexdigest()
def tuple3(a):return '('+','.join(map(str,a))+')'
dig={}
triples=[tuple3(gates[i]) for i in range(279,vcount+1)]
dig['Values24']=write('Values24',['import Gate24','import Four69Rules','namespace Green17ParityCNF',
 'def locations : Array (Nat × Nat × Nat) := #['+','.join(triples)+']',
 'def val (f : Nat → Bool) (i : Nat) : Bool := if i<278 then f i else',
 '  let (s,w,k) := locations[i-278]!','  gate f s w k','end Green17ParityCNF'])
def ref(bit,sgn,s,w,k,h):
 if bit is True:
  assert sgn;return f'(zero f {s} {w})'
 if bit is False:
  assert not sgn and w<k;return f'(too_large f {s} {w} {k} (by decide))'
 if bit<=n:
  assert w==1 and k==1 and bit==2*s+1
  return f'(leaf_{"true" if sgn else "false"} f {s} {h})'
 assert gates[bit]==(s,w,k)
 return h
groups={}
for row,(group,ix) in sorted(mapping.items()):groups.setdefault(ix,[]).append(row)
for ix,batch in groups.items():
 short=f'Input{ix:03}';name=f'Original24Part{ix:03}';ss=[f'import Bool{short}','import Values24','namespace Green17ParityCNF','open Green17Tight139 Green17BoolProof','set_option maxHeartbeats 0','set_option maxRecDepth 100000',f'theorem block{ix} (f : Nat → Bool) (_m : Original278 f) (_cap : Green17Prefix204.count (even f) 0 139≤11) : {short} (val f) where']
 for row in batch:
  info=details[row-1];cl=rows[row-1];key=info[0];args={l:f'h{j}' for j,l in enumerate(cl)};ss.append(f'  i{row} := by');ss.append('    intro '+' '.join(args.values()))
  if key in ('free','hit'):
   _,a,d=info
   head=f'_m.free {a} {d} (by decide) (by decide)' if key=='free' else f'Green17Four69.no_blue f _m {a} {d} (by decide) (by decide)'
   rhs=head+' '+' '.join(args.values())
  elif key=='cap':
   rhs=f'capped f _cap {args[-info[1]]}'
  else:
   _,s,w,v,i,j,k,L,R,Z=info
   if key=='lower':
    aa=ref(L,True,s,w,i,args.get(-L) if type(L)==int else None);bb=ref(R,True,s+w,v,j,args.get(-R) if type(R)==int else None)
    rhs=f'lower f {s} {w} {v} {i} {j} {k} (by decide) {aa} {bb} {args[Z]}'
   else:
    aa=ref(L,False,s,w,i+1,args.get(L) if type(L)==int else None);bb=ref(R,False,s+w,v,j+1,args.get(R) if type(R)==int else None)
    rhs=f'upper f {s} {w} {v} {i} {j} {aa} {bb} {args[-Z]}'
  assert 'None' not in rhs
  ss.append('    exact '+rhs)
 ss.extend([f'#print axioms block{ix}','end Green17ParityCNF']);dig[name]=write(name,ss)
groups=sorted(groups)
if spec["pages"]:
 last=spec['pages'][-1]['page'];rootname='Final24'
 dig[rootname]=write(rootname,[f'import BoolFacts{last:04}','import Parity24']+[f'import Original24Part{i:03}' for i in groups]+['namespace Green17ParityCNF','open Green17Prefix204 Green17Tight139 Green17BoolProof',
 'theorem no_sparse_even (f : Nat → Bool) (m : Original278 f) (small : count (even f) 0 139≤11) : False :=',
 '  no_model (val f) ⟨'+','.join(f'block{i} f m small' for i in groups)+'⟩',
 'theorem true_twenty_four (f : Nat → Bool) (m : Original278 f) : 24≤count f 0 278 :=',
 '  Green17ParityBound.twenty_four (fun g h cap => no_sparse_even g h (Nat.le_of_lt_succ cap)) f m',
 '#print axioms no_sparse_even','#print axioms true_twenty_four','end Green17ParityCNF'])
(out/'original24-sources.json').write_text(json.dumps({'cnf_sha256':hashlib.sha256(cnf.read_bytes()).hexdigest(),'layout_sha256':hashlib.sha256(layout.read_bytes()).hexdigest(),'input_groups':len(groups),'physical_original_clauses':len(mapping),'gates':len(gates),'sources':dig},indent=2)+'\n')
print('pure original clauses',len(mapping),'semantic groups',len(groups),'balanced gate atoms',len(gates),flush=True)
