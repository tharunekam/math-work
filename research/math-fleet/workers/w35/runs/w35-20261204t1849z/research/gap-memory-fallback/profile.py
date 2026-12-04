"""Profile the actual Boolean certificate using its unchanged integer semantics. No Lean run."""
from pathlib import Path
from hashlib import sha256
from collections import Counter
import re,json,math
D=Path(__file__).resolve().parent;W=D.parent
f=W/'root-7321/SquarefreeGapCases.lean';s=f.read_text()
tree=s.split('def cert : Cert :=',1)[1].split('set_option',1)[0].strip()
tokens=iter(re.findall(r'\.[AKTU]|\d+|[(),\[\]]',tree));t=next(tokens)
def pop(ex=None):
 global t
 y=t
 if ex is not None: assert y==ex,(y,ex)
 t=next(tokens,None);return y
def ls():
 pop('[');r=[]
 while t!=']':
  r.append(int(pop()))
  if t==',':pop(',')
 pop(']');return r
def node():
 par=t=='('
 if par:pop()
 k=pop()[1:]
 if k=='A': x=(k,int(pop()),ls(),node())
 elif k=='K':x=(k,ls(),int(pop()),node(),node())
 else:assert k in 'UT';x=(k,)
 if par:pop(')')
 return x
root=node();assert t is None
metrics=Counter();depths=Counter();rows=[];maxima=Counter()
def visit(x,rt,n,d,L,path):
 k=x[0];depths[len(path)]+=1;metrics['node_'+k]+=1
 maxima['roots']=max(maxima['roots'],len(rt));maxima['depth']=max(maxima['depth'],len(path));maxima['L_bits']=max(maxima['L_bits'],L.bit_length())
 if k=='A':
  _,ll,ws,z=x;assert L<=ll;Dvals=[1]
  for r in rt:Dvals+=[v*r for v in Dvals]
  count=0;tests=0;divs=0;ws_scans=0
  for v in Dvals:
   q=(ll//v).bit_length() # log2 + 1; Lean log2(0)=0.
   q=max(1,q)
   while q>0 and (1<<q)*v>L:
    count+=1;y=(1<<q)*v-1;tests+=1
    if L<=y<ll:
     for q0 in ws:
      ws_scans+=1
      if 1<q0<y:
       divs+=1
       if y%q0==0:break
     else:raise AssertionError((path,y))
    q-=1
   if q==0:tests+=1
  rows.append({'path':path,'kind':k,'root_count':len(rt),'subsets':len(Dvals),'candLoop_steps':count,'candTests':tests,'witness_scans':ws_scans,'mod_operations':divs,'L':L,'Lprime':ll})
  for name,num in [('cand_subsets',len(Dvals)),('candLoop_steps',count),('candTests',tests),('witness_scans',ws_scans),('mod_checks',divs)]:metrics[name]+=num
  visit(z,rt,n,d,ll,path+'A')
 elif k=='K':
  _,S,b,t1,t2=x;assert (1<<b)*math.prod(S)==L+1 and all(r in rt for r in S)
  visit(t1,[r for r in rt if r not in S]+[L],n*(L+1),d*L,L+1,path+'I');visit(t2,rt,n,d,L+1,path+'O')
 elif k=='U':assert 2*d<n and 3279440713572311808638054941250*d<=(n-2*d)*10889035739830310474041831533497555295967
visit(root,[],1,1,3,'')
out={'scope':'shape/candidate-operation profile, not Lean acceptance; terminal T not rechecked','source_sha256':sha256(f.read_bytes()).hexdigest(),'metrics':dict(metrics),'maxima':dict(maxima),'ten_largest_A_by_steps':sorted(rows,key=lambda r:r['candLoop_steps'],reverse=True)[:10]}
assert sum(metrics['node_'+k] for k in 'AKTU')==2821
(D/'geometry.json').write_text(json.dumps(out,indent=2)+'\n')
print(metrics,maxima)
