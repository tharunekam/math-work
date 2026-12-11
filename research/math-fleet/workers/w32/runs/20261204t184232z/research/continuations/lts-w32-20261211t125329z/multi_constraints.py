"""Research only; solve simultaneous integer affine constraints on inside-only center classes."""
import two_group as t
import itertools as it,math,json
from pathlib import Path
b=t.b

def dot(a,c):return sum(x*y for x,y in zip(a,c))
def add(a,c):return tuple(x+y for x,y in zip(a,c))
def scale(a,k):return tuple(x*k for x in a)
def sub(a,c):return add(a,scale(c,-1))
def nn(a):return dot(a,a)
def row_reduce(row):
 # Unimodular column transform: row*cols=(g,0,...,0).
 r=list(row);m=len(r);cols=[tuple(int(i==j) for i in range(m)) for j in range(m)]
 for j in range(1,m):
  if not r[j]:continue
  a,c=r[0],r[j];g,u,v=t.egcd(a,c);p,q=cols[0],cols[j]
  cols[0]=add(scale(p,u),scale(q,v));cols[j]=add(scale(p,c//g),scale(q,-a//g));r[0]=g;r[j]=0
 if r[0]<0:r[0]=-r[0];cols[0]=scale(cols[0],-1)
 assert [dot(row,c) for c in cols]==r
 return r[0],cols

def combine(B,c):
 return tuple(sum(c[j]*B[j][i] for j in range(len(B))) for i in range(len(B[0])))

def solve_rows(rows,m=4):
 x=(0,)*m;B=[tuple(int(i==j) for i in range(m)) for j in range(m)]
 for r,v in rows:
  rhs=v-dot(r,x);s=[dot(r,c) for c in B]
  if not any(s):
   if rhs:return None
   continue
  g,C=row_reduce(s)
  if rhs%g:return None
  B=[combine(B,c) for c in C];x=add(x,scale(B[0],rhs//g));B=B[1:]
 if len(B)==2:
  a,c=B
  # Lagrange-Gauss basis reduction in Euclidean norm.
  while True:
   if nn(c)<nn(a):a,c=c,a
   q=t.rounddiv(dot(a,c),nn(a))
   if q==0:break
   cc=sub(c,scale(a,q))
   if nn(cc)>=nn(c):break
   c=cc
  aa,cc,ac=nn(a),nn(c),dot(a,c);d=aa*cc-ac*ac;assert d>0
  ax,cx=dot(a,x),dot(c,x);i=t.rounddiv(ac*cx-cc*ax,d);j=t.rounddiv(ac*ax-aa*cx,d)
  x=min((add(x,add(scale(a,i+u),scale(c,j+v))) for u,v in it.product(range(-2,3),repeat=2)),key=nn)
 elif len(B)==1:
  x=add(x,scale(B[0],t.rounddiv(-dot(x,B[0]),nn(B[0]))))
 assert all(dot(r,x)==v for r,v in rows)
 return x

def classes(x,A,B,z):
 AA=[];BB=[];Q0=math.prod(x['R']+x['S']);r0=len(x['R'])
 for i,g in enumerate(x['groups']):
  typ=g['type'];p=(z[2*typ],z[2*typ+1]);bit=g['h'][0 if typ==0 else r0]
  if bit:p=t.conj(p)
  shift=t.mul(t.scale(g['V'],Q0),p)
  AA.append([t.add(a,shift) for a in A[i]]);BB.append([t.add(a,shift) for a in B[i]])
 return AA,BB

def run():
 x,A,B,es=t.setup([5],[13],3,3);Q0=65;gs=x['groups'];base=t.stats(x,A,B,True);rows={};raw=0
 for h,g in it.product(range(len(gs)),repeat=2):
  if gs[h]['type']==gs[g]['type'] or gs[h]['h'][:2]==gs[g]['h'][:2]:continue
  D=[t.sub(a,c) for a in A[h] for c in B[g]]
  for i,j in it.combinations(range(len(D)),2):
   W=t.sub(D[i],D[j]);v=t.norm(D[j])-t.norm(D[i]);r=[0]*4
   for l,sgn in [(h,1),(g,-1)]:
    typ=gs[l]['type'];bit=gs[l]['h'][typ];V=t.scale(gs[l]['V'],Q0*sgn)
    r[2*typ]=2*t.dot(V,W);r[2*typ+1]=2*t.det(V,W)*(-1 if bit else 1)
   d=math.gcd(*r);assert d
   if v%d:continue
   raw+=1;r=tuple(a//d for a in r);v//=d
   if next(a for a in r if a)<0:r=scale(r,-1);v=-v
   rows.setdefault((r,v),[]).append((h,g,i,j))
 keys=list(rows);print('rows',raw,len(keys),'base',base['K'],flush=True)
 # All unordered pairs of distinct primitive solvable constraints.
 feasible=0;sols={};pairs=0
 for i,j in it.combinations(range(len(keys)),2):
  pairs+=1;z=solve_rows([keys[i],keys[j]])
  if z is None:continue
  feasible+=1;sols.setdefault(z,(i,j))
 print('pairs',pairs,'feasible',feasible,'solutions',len(sols),flush=True)
 checks=[]
 for attempt,(z,(i,j)) in enumerate(sorted(sols.items(),key=lambda kv:nn(kv[0]))[:300]):
  if attempt%50==0:print("attempt",attempt,"shift bits",nn(z).bit_length(),"checked",len(checks),flush=True)
  AA,BB=classes(x,A,B,z);s=t.stats(x,AA,BB)
  if s is None:continue
  try:assert t.stats(x,AA,BB,True)==s
  except AssertionError:continue
  hit=[(h,g,a,c) for key in keys if dot(key[0],z)==key[1] for h,g,a,c in rows[key]]
  for h,g,a,c in hit:
   D=[t.norm(t.sub(u,v)) for u in AA[h] for v in BB[g]];assert D[a]==D[c]
  checks.append(dict(z=z,stats=s,hit_count=len(hit),constraints=sum(dot(r,z)==v for r,v in keys),witnesses=hit))
  if len(checks)>=30:break
 print('checked',len(checks),'best',min((c['stats']['K'] for c in checks),default=None),'maxhits',max((c['hit_count'] for c in checks),default=None),flush=True)
 out=dict(n=x['n'],baseline=base,raw_constraints=raw,distinct_rows=len(keys),pairs=pairs,feasible_pairs=feasible,unique_solutions=len(sols),checked=checks,attempts=attempt+1)
 Path(__file__).with_name('multi-results.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':run()
