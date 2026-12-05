"""Generate each plateau proof from exact, checked affine-dual leaves and the previous width."""
from pathlib import Path
import argparse,gzip,json
D=Path(__file__).resolve().parent
DATA=D.parent/'survey/ladder'
NS='FourTermInterval.AffineCover.Plateaus'
def wrap(imports,ns,body):return '\n\n'.join(['\n'.join('import '+n for n in imports),'namespace '+ns,'set_option maxHeartbeats 0\nset_option maxRecDepth 65536',*body,'end '+ns])+'\n'
def store(path,body):
 if not path.exists() or path.read_text()!=body:path.write_text(body)

def generate(n,dest):
 m=json.loads((DATA/f'{n}.json').read_text());t=json.loads(gzip.decompress((DATA/f'{n}.json.gz').read_bytes()))
 keys={int(i):b for i,b in m['premises'].items()}
 rows=[(a,d,w,b) for w,b in keys.items() for d in range(1,(n-1)//(w-1)+1) for a in range(n-(w-1)*d)]
 prior=max(k for k in [32,35,36,38,39,41,42,44,46,47] if k<n)
 prev='PlateauBase' if prior==32 else f'Plateau{prior}'
 ns=NS+f'.W{n}';bank=f'bank{prior}';bound=m['cap'];k=0;proofs=[];joins=[]
 def raw(t):
  if t[0]=='s':return f'(.split {t[1]} {raw(t[2])} {raw(t[3])})'
  den,weights=(0,[(t[1],1)]) if t[0]=='c' else t[1:]
  out=[]
  for i,v in weights:
   a,d,w,b=rows[i];out.append(f'⟨{a},{d},{w},{b},{v}⟩')
  return f'(.dual {den} [{",".join(out)}])'
 def size(t):return size(t[2])+size(t[3]) if t[0]=='s' else 1
 def walk(t,ys,ns):
  ty=f'ConditionalBranch {bank} {n} {bound} {ys} {ns}'
  if size(t)<=5:
   ident=len(proofs);name=f'c{ident}';proofs.append(f'private def t{ident} : Certificate := {raw(t)}\n\ntheorem {name} : {ty} := branch_leaf t{ident} (by decide +kernel)');return name,1
  i=t[1];y,c=walk(t[2],[i,*ys],ns);z,e=walk(t[3],ys,[i,*ns]);expr=f'(branch_split {i} {y} {z})'
  if c+e<20:return expr,c+e
  name=f'j{len(joins)}';joins.append(f'private theorem {name} : {ty} := {expr}');return name,1
 root,_=walk(t,[n-1,0],[]);defs=[];parts=[]
 per_file=5 if n<=36 else 1
 for j in range(0,len(proofs),per_file):
  name=f'Plateau{n}Part{j//per_file:03d}'
  store(dest/(name+'.lean'),wrap([prev],ns,proofs[j:j+per_file]));parts.append(name)
 defs+=joins+[f'theorem endpoints : ConditionalBranch {bank} {n} {bound} [{n-1},0] [] := {root}']
 store(dest/(f'Plateau{n}Inner.lean'),wrap(parts,ns,defs))
 nexts={32:[33,34],35:[],36:[37],38:[],39:[40],41:[],42:[43],44:[45],46:[],47:[48]}[n]
 bs=[f'theorem upper{n} : Endpoint.Upper {n} {bound} :=\n  Endpoint.plateau upper{n-1} (fun s hf first last => W{n}.endpoints sound{prior} s hf (by simp [first,last]) (by simp))',
     f'def bank{n} := ({n},{bound}) :: {bank}',f'theorem sound{n} : BankSound bank{n} := extend upper{n} sound{prior}']
 for x in nexts:bs.append(f'theorem upper{x} : Endpoint.Upper {x} {bound+x-n} := Endpoint.deletion upper{x-1}')
 bs.append(f'#print axioms upper{n}')
 store(dest/(f'Plateau{n}.lean'),wrap([f'Plateau{n}Inner'],NS,bs))
 return [*parts,f'Plateau{n}Inner',f'Plateau{n}']
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('n',type=int);p.add_argument('--dest',type=Path,default=D);args=p.parse_args();args.dest.mkdir(exist_ok=True,parents=True)
 print('\n'.join(generate(args.n,args.dest)))
