from fractions import Fraction as F
from pathlib import Path
from math import lcm,gcd,prod
from concurrent.futures import ThreadPoolExecutor
import json,subprocess,os,sys,time
from sympy import isprime
from sympy.ntheory import primitive_root
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent));from fixed_ratio_selmer import matrix_rank_mod_three
allruns=json.loads((here/'rank22_4.json').read_text())['runs']
gp=here.parents[1]/'elliptic/runtime/usr/bin/gp-2.17'
env=os.environ.copy();env['LD_LIBRARY_PATH']=str(here.parents[1]/'elliptic/runtime/usr/lib/x86_64-linux-gnu')
def rankupper(fact):
 cols=[p**a for p,a in fact];matrix=[];k=prod(cols)
 for i,(p,_) in enumerate(fact):
  if p%3!=1:continue
  g=2
  while pow(g,(p-1)//3,p)==1:g+=1
  n=pow(g,(p-1)//3,p);ch={pow(n,t,p):t for t in range(3)}
  row=[0 if j==i else ch[pow(c,(p-1)//3,p)] for j,c in enumerate(cols)]
  row[i]=-sum(row)%3;matrix.append(row)
 if k%9 in (0,1,8):
  ch={pow(2,i,9):i%3 for i in range(6)};r=[0 if p==3 else ch[(p**a)%9] for p,a in fact]
  if k%9==0:r[next(i for i,(p,a) in enumerate(fact) if p==3)]=-sum(r)%3
  matrix.append(r)
 return {'columns':cols,'rows':matrix,'rank':matrix_rank_mod_three(matrix),'upper':len(cols)+len(matrix)-1-2*matrix_rank_mod_three(matrix)}
jobs={}
for run in allruns:
 a,b,c=map(F,run['top']);s=lcm(a.denominator,c.denominator);u,v=int(a*s),int(c*s);g=gcd(u,v);u//=g;v//=g
 if u>v:u,v=v,u
 jobs.setdefault((u,v),[]).append([*run['seed_indices'],*run['shared_root_choices']])
def work(item):
 (u,v),keys=item;h=u**3+v**3
 # Split the sum of cubes first. Only the combined exact factorization is used.
 cmd=f'a={u};b={v};F=factor(a+b);G=factor(a^2-a*b+b^2);for(i=1,matsize(F)[1],if(!isprime(F[i,1]),error("nonprime"));print(F[i,1]," ",F[i,2]));for(i=1,matsize(G)[1],if(!isprime(G[i,1]),error("nonprime"));print(G[i,1]," ",G[i,2]));quit;\n'
 result={'primitive_pair':[str(u),str(v)],'row_keys':keys,'sum':str(h)}
 try:r=subprocess.run([str(gp),'-fq','-s','64M'],input=cmd,text=True,capture_output=True,env=env,timeout=45)
 except subprocess.TimeoutExpired:return dict(result,factor_status='time limit')
 if r.returncode or r.stderr.strip():return dict(result,factor_status='failed')
 fx={}
 for l in r.stdout.splitlines():
  p,e=map(int,l.split());assert isprime(p);fx[p]=fx.get(p,0)+e
 assert prod(p**e for p,e in fx.items())==h
 f=sorted((p,a%3) for p,a in fx.items() if a%3);s=prod(p**(a//3) for p,a in fx.items())
 d=prod(p**a for p,a in f);assert s**3*d==h
 U=F(u,s);V=F(v,s);x=12*d/(U+V);y=36*d*(U-V)/(U+V);assert y*y==x**3-432*d*d
 return dict(result,factor_status='complete',factorization=sorted(fx.items()),d=str(d),scale=str(s),visible=[str(x),str(y)],selmer=rankupper(f))
with ThreadPoolExecutor(max_workers=2) as t:out=list(t.map(work,jobs.items()))
(here/'rank22_third.json').write_text(json.dumps(out,indent=2)+'\n')
print([(l['row_keys'][0],l.get('selmer',{}).get('upper'),l['factor_status']) for l in out])
