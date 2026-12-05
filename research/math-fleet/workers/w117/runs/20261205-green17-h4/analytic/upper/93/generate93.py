"""Partition each original 93-cell extremal search into concrete ordinary-kernel reductions."""
from pathlib import Path
import json,sys,hashlib
out=Path(sys.argv[1]);out.mkdir(exist_ok=True,parents=True);threshold=int(sys.argv[2]) if len(sys.argv)>2 else 2400;per=10
def save(mod,s):
 raw=('\n'.join(s)+'\n').encode();(out/(mod+'.lean')).write_bytes(raw);return hashlib.sha256(raw).hexdigest()
def vol(n,l,b,k,limit):
 if n==0 or k==0 or n-(b&((1<<n)-1)).bit_count()<k:return 1
 a=1+vol(n-1,l<<1,b>>1,k,limit-1)
 if a>limit or b&1:return a
 return a+vol(n-1,(l<<1)|2,(b|l)>>1,k-1,limit-a)
def stmt(t,n,l,b,k):return f'walk (rightWalk {t}) {n} {l} {b} {k}=false'
leaf=[];internal=[];roots=[];volumes=[]
def visit(n,l,b,k,t):
 w=vol(n,l,b,k,threshold);s=stmt(t,n,l,b,k)
 if w<=threshold:
  idx=len(leaf);leaf.append((s,w));return f'leaf{idx}'
 no=visit(n-1,l<<1,b>>1,k,t)
 if b&1:proof=f'locked {n-1} {l} {b} {k-1} (by decide) {no}'
 else:
  yes=visit(n-1,(l<<1)|2,(b|l)>>1,k-1,t)
  proof=f'fork {n-1} {l} {b} {k-1} {no} {yes}'
 idx=len(internal);internal.append((s,proof));return f'node{idx}'
for x,y in [(16,13),(15,14)]:roots.append(visit(45,2,0,x-1,y))
ns='Green17Upper.Ends93';head=['namespace '+ns,'open Quota92','set_option maxHeartbeats 0','set_option maxRecDepth 1000000']
mods=[];hashes={}
for i in range(0,len(leaf),per):
 mod=f'R93Leaf{i//per:04}';mods.append(mod)
 source=['import Ends93',*head]
 for j in range(i,min(i+per,len(leaf))):source.append(f'theorem leaf{j} : {leaf[j][0]} := by decide +kernel')
 source.extend([f'#print axioms leaf{i}',f'end {ns}']);hashes[mod]=save(mod,source);volumes.append(sum(w for _,w in leaf[i:i+per]))
joins=[];width=100
for i in range(0,len(internal),width):
 mod=f'R93Join{i//width:04}';sm=internal[i:i+width];deps=set()
 for s,proof in sm:
  for v in proof.split():
   if v.startswith('leaf'):deps.add(f'R93Leaf{int(v[4:])//per:04}')
   if v.startswith('node') and int(v[4:])//width!=i//width:deps.add(f'R93Join{int(v[4:])//width:04}')
 source=['import '+v for v in sorted(deps)]+head
 for j,(s,proof) in enumerate(sm,i):source.append(f'theorem node{j} : {s} := {proof}')
 source.append(f'end {ns}');hashes[mod]=save(mod,source);joins.append(mod)
deps={('R93Leaf'+f'{int(v[4:])//per:04}') if v.startswith('leaf') else ('R93Join'+f'{int(v[4:])//width:04}') for v in roots}
hashes['Ends93Numbers']=save('Ends93Numbers',['import '+v for v in sorted(deps)]+head+[f'theorem numeric16 : halves 16 13=false := {roots[0]}',f'theorem numeric15 : halves 15 14=false := {roots[1]}','#print axioms numeric16','#print axioms numeric15',f'end {ns}'])
mf={'leaf_cases':len(leaf),'internal':len(internal),'leaf_modules':mods,'join_modules':joins,'threshold':threshold,'per_module_nodes':volumes,'sha256':hashes};(out/'rank93-certificate.json').write_text(json.dumps(mf,indent=2)+'\n')
print(len(leaf),len(internal),len(mods),len(joins),max(volumes),flush=True)
