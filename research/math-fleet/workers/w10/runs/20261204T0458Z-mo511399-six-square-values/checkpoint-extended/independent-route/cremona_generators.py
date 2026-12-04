"""Search positive primitive models of finite balls in the tabulated rational generators."""
import hashlib,itertools,json,sys,math
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
from gcd_cliques import compute

def add(p,q,B,C):
 if p is None:return q
 if q is None:return p
 x,y=p;z,w=q
 if x==z:
  if y==-w:return None
  m=(3*x*x+2*B*x+C)/(2*y)
 else:m=(y-w)/(x-z)
 new=m*m-B-x-z
 return new,m*(x-new)-y

def scaled(p,k,B,C):
 r=None
 while k:
  if k&1:r=add(r,p,B,C)
  p=add(p,p,B,C);k//=2
 return r

def parse_point(raw,a1,a3):
 X,Y,Z=map(int,raw[1:-1].replace(':',',').split(','));x,y=F(X,Z),F(Y,Z)
 return 4*x,4*(2*y+a1*x+a3)

def visit(gens,radius,B,C,ts,two,bitcap):
 pts=set();rows=[]
 for p in gens:
  row={0:None};q=None
  for i in range(1,radius+1):
   q=add(q,p,B,C);row[i]=q;row[-i]=(q[0],-q[1])
  rows.append(row)
 def rec(i,R,q,positive):
  if i==len(rows):
   for tor in ts:
    z=add(q,tor,B,C)
    orbit=[add(z,t,B,C) for t in two]
    finite=[p[0] for p in orbit if p is not None]
    if any(max(x.numerator.bit_length(),x.denominator.bit_length())<=bitcap for x in finite):pts.update(finite)
   return
  for k in range(-R if positive else 0,R+1):
   rec(i+1,R-abs(k),add(q,rows[i][k],B,C),positive or k!=0)
 rec(0,radius,None,False)
 return pts

def emit(f,out,mode,minimum):
 radius,rankminimum,bitcap=map(int,mode.split('-'));stats=Counter();models={};samples=[];sha=hashlib.sha256();maxpts=0
 for raw in f:
  sha.update(raw);stats['raw_rows']+=1
  fields=raw.decode().split();conductor,iso,num,ai,rnk,tors=fields[:6];rnk=int(rnk)
  if rnk<rankminimum or ',' not in tors:continue
  label=conductor+iso+num;stats['full_torsion_rank_eligible']+=1;stats[f'rank_{rnk}']+=1
  a1,a2,a3,a4,a6=map(int,ai[1:-1].split(','));b2=a1*a1+4*a2;b4=a1*a3+2*a4;b6=a3*a3+4*a6;B,C,D=b2,8*b4,16*b6
  orders=list(map(int,tors[1:-1].split(',')));assert len(orders)==2 and orders[0]==2 and orders[1]%2==0
  ps=[parse_point(st,a1,a3) for st in fields[6:]];assert len(ps)==rnk+2
  assert all(y*y==x*(x*(x+B)+C)+D for x,y in ps)
  t1=ps[-2];t2=scaled(ps[-1],orders[1]//2,B,C);t3=add(t1,t2,B,C)
  assert t1[1]==t2[1]==t3[1]==0 and len({t1[0],t2[0],t3[0]})==3
  # Each selected orbit is completed under all four translations by rational 2-torsion.
  # Higher even torsion order contributes representatives modulo that subgroup.
  ts=[scaled(ps[-1],j,B,C) for j in range(orders[1]//2)]
  pts=visit(ps[:rnk],radius,B,C,ts,[None,t1,t2,t3],bitcap);maxpts=max(maxpts,len(pts));stats['point_occurrences']+=len(pts)
  rep=compute([],pts,roots=[t1[0],t2[0],t3[0]],minimum=minimum,affine_only=True)
  for chart in rep['charts']:
   stats['charts']+=1;stats['cliques']+=chart['nodes'][-1];stats['capped']+=len(chart['unsearched_large'])
   for sol in chart['found']:
    abc=tuple(sol['coeffs']);models.setdefault(abc,set()).update(sol['x']);stats['model_occurrences']+=1
    if len(samples)<50:samples.append([label,list(abc),sol['x']]);
 result={'source_commit':'6fedd3ab463a70e52061ebc0b04832ad19fd2e01','mode':mode,'minimum':minimum,'content_sha256':sha.hexdigest(),'counts':dict(stats),'largest_point_pool':maxpts,'examples':samples,'found':[{'coeffs':abc,'x':sorted(xs)} for abc,xs in models.items()]}
 Path(out).write_text(json.dumps(result,indent=2)+'\n');print(dict(stats),maxpts,len(models),flush=True)
