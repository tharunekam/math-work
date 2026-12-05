"""Bind each used prefix-counter clause to the true original 278-cell coloring and its actual count of red even positions."""
from pathlib import Path
import json,sys,hashlib
n=278
cnf,proofdir,out=map(Path,sys.argv[1:4]);out.mkdir(parents=True,exist_ok=True)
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
M=[[True]+[False]*12]
for s in range(139):
 bit=2*s+1;prev=M[-1];nxt=[True]+list(range(vcount+1,vcount+13));vcount+=12
 for t in range(1,13):
  clause([neg(prev[t]),nxt[t]],('prev',s,t,prev[t],nxt[t]))
  clause([neg(bit),neg(prev[t-1]),nxt[t]],('increase',s,t,bit,prev[t-1],nxt[t]))
  clause([neg(nxt[t]),prev[t],bit],('no_bit',s,t,nxt[t],prev[t],bit))
  clause([neg(nxt[t]),prev[t],prev[t-1]],('low_prev',s,t,nxt[t],prev[t],prev[t-1]))
 M.append(nxt)
top=M[-1][12];clause([neg(top)],('cap',top))
for w,b in [(17,1),(34,2),(51,3),(68,4),(73,5),(85,6),(102,8)]:
 for s in range(140-w):
  for k in range(12):
   z=M[s+w][k+b] if k+b<=12 else False
   clause([neg(M[s][k]),z],('window',s,w,b,k,M[s][k],z))
assert rows==target and vcount==int(header[2])
def write(name,ss):
 p=out/(name+'.lean');p.write_text('\n'.join(ss)+'\n')
 return hashlib.sha256(p.read_bytes()).hexdigest()
dig={}
dig['Values24']=write('Values24',['import Known24','import Four69Rules','namespace Green17ParityCNF',
 'def val (f : Nat → Bool) (i : Nat) : Bool := if i<278 then f i else pref f ((i-278)/12+1) ((i-278)%12+1)',
 'end Green17ParityCNF'])
def boolarg(atom,value,s,k,args):
 if type(atom)==bool:
  assert atom==value
  if atom:
   assert k==0;return f'(base_zero f {s})'
  assert s==0 and k>0;return f'(initial f {k} (by decide))'
 return args[-atom if value else atom]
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
  elif key=='window':
   _,s,w,b,k,previous,after=info
   a=boolarg(previous,True,s,k,args)
   if after is False:rhs=f'overflow f _m _cap {s} {w} {b} {k} (by decide) (by decide) (by decide) {a}'
   else:rhs=f'window f _m {s} {w} {b} {k} (by decide) (by decide) {a} {args[after]}'
  else:
   _,s,t,*atoms=info;k=t-1
   if key=='prev':terms=[boolarg(atoms[0],True,s,t,args),args[atoms[1]]]
   elif key=='increase':terms=[args[-atoms[0]],boolarg(atoms[1],True,s,k,args),args[atoms[2]]]
   elif key=='no_bit':terms=[args[-atoms[0]],boolarg(atoms[1],False,s,t,args),args[atoms[2]]]
   else:terms=[args[-atoms[0]],boolarg(atoms[1],False,s,t,args),boolarg(atoms[2],False,s,k,args)]
   rhs=f'{key} f {s} {k} '+' '.join(terms)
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
(out/'original24-sources.json').write_text(json.dumps({'cnf_sha256':hashlib.sha256(cnf.read_bytes()).hexdigest(),'input_groups':len(groups),'physical_original_clauses':len(mapping),'gates':139*12,'sources':dig},indent=2)+'\n')
print('pure original clauses',len(mapping),'semantic groups',len(groups),'counter gate atoms',139*12,flush=True)
