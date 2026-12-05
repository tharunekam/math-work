"""Evaluate actual reflected filtered cells by propagating all terminal paths as parallel bits."""
from pathlib import Path
from dataclasses import dataclass
import argparse,json,time,collections
p=argparse.ArgumentParser();p.add_argument('cnf',type=Path);p.add_argument('assumptions',type=Path);p.add_argument('trees',type=Path);p.add_argument('ids',type=Path);p.add_argument('out',type=Path);p.add_argument('--index',type=int);p.add_argument('--lean',type=Path)
a=p.parse_args()
rows=[]
for l in a.cnf.read_text().splitlines():
 if l and l[0] not in 'pc':rows.append(tuple(map(int,l.split()[:-1])))
ass=a.assumptions.read_text().splitlines();ts=a.trees.read_text().splitlines();groups=a.ids.read_text().splitlines();selected=range(len(ts)) if a.index is None else [a.index]
def signed(v):return 2*(abs(v)-1)+int(v>0)
@dataclass
class T:
 k:int
 yes:object=None
 no:object=None
 size:int=1
def tree(it):
 k=next(it)
 if not k:return T(0)
 a,b=tree(it),tree(it);return T(k,a,b,a.size+b.size)
def seed(t,base,s):
 if not t.k:return
 n=t.yes.size;m=t.no.size;s[signed(t.k)]|=((1<<n)-1)<<base;s[signed(-t.k)]|=((1<<m)-1)<<(base+n);seed(t.yes,base,s);seed(t.no,base+n,s)
def put(t,mp):
 if not t.k:return '.leaf'
 yes=t.yes if t.k>0 else t.no;no=t.no if t.k>0 else t.yes
 return f'(.split {mp[abs(t.k)]} {put(yes,mp)} {put(no,mp)})'
def emit(i,t,formula,rounds,mp):
 nm='ReflectedBoard'+str(i);s='import PCheck\nnamespace '+nm+'\nopen W40PackedBoard\n';s+='def tree : Tree := '+put(t,mp)+'\n'
 def lrow(c):return '['+','.join(f'({mp[abs(l)]},{str(l>0).lower()})' for l in c)+']'
 for j in range(0,len(formula),32):
  s+=f'def part{j//32} : List (List Lit) := ['+','.join(map(lrow,formula[j:j+32]))+']\n'
 s+='def formula := '+' ++ '.join('part'+str(j//32) for j in range(0,len(formula),32))+'\n'
 s+=f'set_option maxRecDepth 100000 in\nset_option maxHeartbeats 50000000 in\ntheorem yes : check tree formula {len(mp)} {rounds} = true := by decide +kernel\n'
 s+=f'theorem impossible (v : Nat → Bool) (h : ∀ c ∈ formula,modelsClause v c) : False := check_sound tree formula {len(mp)} {rounds} yes v h\n#print axioms impossible\nend {nm}\n';(a.lean/(nm+'.lean')).write_text(s)
data=[];start=time.monotonic()
for i in selected:
 tok=list(map(int,ts[i].split()[4:]));t=tree(iter(tok));u=(1<<t.size)-1;given=list(map(int,ass[i].split()[2:]));ids=list(map(int,groups[i].split()));cs=[(v,) for v in given]+[rows[x] for x in ids]
 forms=[tuple(map(signed,c)) for c in cs];vals=[0]*2080;seed(t,0,vals)
 pairs={abs(v)-1 for c in cs for v in c};pairs.update(abs(v)-1 for v in tok if v)
 for n in range(1,90):
  for c in forms:
   if len(c)==1:vals[c[0]]|=u
   elif len(c)==2:
    x,y=c;fx,fy=vals[x^1],vals[y^1];vals[x]|=fy;vals[y]|=fx
   elif len(c)==3:
    x,y,z=c;fx,fy,fz=vals[x^1],vals[y^1],vals[z^1];vals[x]|=fy&fz;vals[y]|=fx&fz;vals[z]|=fx&fy
   else:
    x,y,z,h=c;fx,fy,fz,fh=vals[x^1],vals[y^1],vals[z^1],vals[h^1];vals[x]|=fy&fz&fh;vals[y]|=fx&fz&fh;vals[z]|=fx&fy&fh;vals[h]|=fx&fy&fz
  conf=0
  for v in pairs:conf|=vals[2*v]&vals[2*v+1]
  if conf==u:break
 else:raise ValueError((i,hex(conf),hex(u)))
 data.append([i,len(ids),len(pairs),t.size,n,n*len(cs)])
 if a.lean:emit(i,t,cs,n,{v+1:j for j,v in enumerate(sorted(pairs))})
stats=dict(count=len(data),terminals=sum(x[3] for x in data),iterations=sum(x[4] for x in data),min_rounds=min(x[4] for x in data),max_rounds=max(x[4] for x in data),clause_visits=sum(x[5] for x in data),seconds=round(time.monotonic()-start,3),rows=data)
a.out.write_text(json.dumps(stats,separators=(',',':'))+'\n');print({k:v for k,v in stats.items() if k!='rows'},flush=True)
