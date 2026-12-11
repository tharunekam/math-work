"""Research only: exact two-center lattice cosets, complete attained palettes.
Run with base_construct.py and coupled.py from generation 133; centered.py fallback
is the identical factory archived from generation 132. No floats.
"""
import itertools as it, math, json, sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'lts-w32-20261211t115321z'))
try: from coupled import factory
except ImportError: from centered import factory
import base_construct as b
add,sub,mul,conj,norm,scale=b.add,b.sub,b.mul,b.conj,b.norm,b.scale
Z=(0,0); ONE=(1,0)
def dot(a,c):return a[0]*c[0]+a[1]*c[1]
def det(a,c):return a[0]*c[1]-a[1]*c[0]
def rounddiv(a,d):return (2*a+d)//(2*d)
def divnear(a,c):return tuple(rounddiv(t,norm(c)) for t in mul(a,conj(c)))
def divexact(a,c):
 t=mul(a,conj(c));d=norm(c)
 return None if any(x%d for x in t) else tuple(x//d for x in t)
def xgcd(a,c):
 u,v,s,t=ONE,Z,Z,ONE
 while c!=Z:
  q=divnear(a,c);a,c=c,sub(a,mul(q,c));u,s=s,sub(u,mul(q,s));v,t=t,sub(v,mul(q,t))
 return a,u,v
def lift(U,V,G,u,v,T):
 # U*x+V*y=T; reduce simultaneous normalized shifts modulo kernel.
 q=divexact(T,G)
 if q is None:return None
 x,y=mul(u,q),mul(v,q);a=divexact(V,G);c=scale(divexact(U,G),-1)
 d=norm(a)+norm(c);r=add(mul(x,conj(a)),mul(y,conj(c)))
 z=tuple(rounddiv(-w,d) for w in r);x,y=add(x,mul(a,z)),add(y,mul(c,z))
 assert add(mul(U,x),mul(V,y))==T
 return x,y
def egcd(a,c):
 if c==0:return abs(a),1 if a>=0 else -1,0
 g,x,y=egcd(c,a%c);return g,y,x-a//c*y
def solve(a,c,t):
 g=math.gcd(a,c)
 if not g or t%g:return None
 g,x,y=egcd(a,c);x*=t//g;y*=t//g;dx=c//g;dy=-a//g
 q=rounddiv(-(x*dx+y*dy),dx*dx+dy*dy)
 return x+q*dx,y+q*dy
def setup(R,S,k,bb):
 b.witness=factory(math.prod(R),'centered',2*k+2);x=b.construct(R,S,bb,k);ps=R+S;d=k//2;es=[];A=[];B=[]
 for g in x['groups']:
  w=x['witness'][g['type']];q=w['q'];xx=[];yy=[]
  for i,p in enumerate(ps):
   r=b.root_small(p)*(-1 if g['h'][i] else 1)
   if q%p==0:xx.append((2*d+1)*pow(2,-1,p)%p);yy.append(-pow(2*r,-1,p)%p)
   else:xx.append(next(i for i in range(p) if i not in {d%p,(d+1)%p}));yy.append(0)
  e=(b.crt(xx,ps),b.crt(yy,ps));es.append(e);V=g['V']
  A.append([mul(V,add(e,b.sumz(w['z'][j] for j in I))) for I in w['ix']]);B.append([mul(V,add(e,b.sumz(w['z'][j] for j in J))) for J in w['iy']])
 return x,A,B,es
def stats(x,A,B,check=False):
 a=list(it.chain.from_iterable(A));c=list(it.chain.from_iterable(B));n=x['n'];Q=x['Q']
 if len(set(a))!=n or len(set(c))!=n or set(a)&set(c):return None
 rad=max(map(norm,a+c))
 if rad>=Q**4:return None
 groups=x['groups'];ps=x['R']+x['S']+[p[0] for p in x['buffer_certificates']];P=[set(),set()];support={};gcd=0
 for h,g in it.product(range(len(A)),repeat=2):
  typ=int(groups[h]['type']!=groups[g]['type']);q=x['witness'][groups[g]['type']]['q']
  D={norm(sub(u,v)) for u in A[h] for v in B[g]};P[typ].update(D)
  if check:
   mask=tuple(i for i,p in enumerate(ps) if q%p==0 or groups[h]['h'][i]==groups[g]['h'][i]);support.setdefault(mask,set()).update(D)
 if P[0]&P[1]:return None
 K=len(P[0])+len(P[1]);gcd=math.gcd(*(P[0]|P[1]))
 if math.gcd(gcd,Q)!=1:return None
 if check:assert all(tuple(i for i,p in enumerate(ps) if v%p==0)==m for m,D in support.items() for v in D)
 return dict(K=K,same=len(P[0]),cross=len(P[1]),gcd=gcd,radius2=rad)
def run(R,S,k,bb):
 x,A,B,es=setup(R,S,k,bb);Q=x['Q'];Q0=math.prod(R+S);gs=x['groups'];N=x['N'];n=x['n'];base=stats(x,A,B,True);assert base
 r0=len(R)+len(S);m=len(gs);seen=set();best=[];triples=rank2=triple_integral=triple_coset=rank2_integral=rank2_coset=singles=one=both=both_only=0;tested=0;dups=0
 # Common outside rotations and simultaneous conjugation preserve relative center cosets.
 # To keep the triple experiment finite, use all group pairs at k=3, one representative
 # per relative-word class at k>3 and only the first 12 edge indices for rank-two tests.
 for h,g in it.product(range(m),repeat=2):
  if gs[h]['type']==gs[g]['type']:continue
  if not any(gs[h]['h'][i]!=gs[g]['h'][i] for i in range(r0)):continue
  U=scale(gs[h]['V'],Q0);V=scale(gs[g]['V'],-Q0);G,u,v=xgcd(U,V);assert add(mul(U,u),mul(V,v))==G
  D=[sub(a,c) for a in A[h] for c in B[g]];assert len(set(D))==len(D);tested+=1
  eq=[]
  for i,j in it.combinations(range(len(D)),2):
   if k>3 and (h>=4 or g>=16):continue
   W=sub(D[i],D[j]);t=norm(D[j])-norm(D[i]);assert W!=Z;singles+=1
   ss=solve(2*dot(G,W),2*det(G,W),t)
   single=any(solve(2*dot(M,W),2*det(M,W),t) is not None for M in [U,V]);one+=single
   if ss is None:assert not single;continue
   both+=1;both_only+=not single
   T=mul(G,ss);assert 2*dot(T,W)==t
   xy=lift(U,V,G,u,v,T);assert xy is not None
   # prioritize genuinely two-sided-only candidates, then small normalized shifts
   if T!=Z:
    score=(int(single),norm(xy[0])+norm(xy[1]));rec=(score,h,g,xy,i,j,'single')
    best.append(rec)
   eq.append((i,j,W,t))
  # All triples and all unordered pairs of collision constraints, k=3.
  if k!=3:continue
  for i,j,l in it.combinations(range(len(D)),3):
   triples+=1;W=sub(D[i],D[j]);W2=sub(D[i],D[l]);t=norm(D[j])-norm(D[i]);t2=norm(D[l])-norm(D[i]);d=2*det(W,W2)
   if not d:continue
   a=t*W2[1]-t2*W[1];c=W[0]*t2-W2[0]*t
   if a%d or c%d:continue
   triple_integral+=1;T=(a//d,c//d);xy=lift(U,V,G,u,v,T)
   if xy is None:continue
   triple_coset+=1;assert len({norm(add(D[z],T)) for z in (i,j,l)})==1
   best.append(((0,norm(xy[0])+norm(xy[1])),h,g,xy,i,j,'triple'))
  for (i,j,W,t),(l,e,W2,t2) in it.combinations(eq,2):
   d=2*det(W,W2)
   if not d:continue
   rank2+=1;a=t*W2[1]-t2*W[1];c=W[0]*t2-W2[0]*t
   if a%d or c%d:continue
   rank2_integral+=1;T=(a//d,c//d);xy=lift(U,V,G,u,v,T)
   if xy is None:continue
   rank2_coset+=1;assert norm(add(D[i],T))==norm(add(D[j],T)) and norm(add(D[l],T))==norm(add(D[e],T))
   best.append(((0,norm(xy[0])+norm(xy[1])),h,g,xy,i,j,'rank2'))
 # normalized class shifts: preserve every outside rotation and conjugation of inside centers.
 def classkey(h):
  typ=gs[h]['type'];q=x['witness'][typ]['q'];return typ,tuple(gs[h]['h'][i] for i,p in enumerate(R+S) if q%p==0)
 def moved(h,g,xy):
  changes={}
  for idx,delta in [(h,xy[0]),(g,xy[1])]:
   typ,w=classkey(idx);changes[typ,w]=delta;changes[typ,tuple(1-i for i in w)]=conj(delta)
  AA=[];BB=[]
  for l in range(m):
   delta=mul(scale(gs[l]['V'],Q0),changes.get(classkey(l),Z));AA.append([add(a,delta) for a in A[l]]);BB.append([add(a,delta) for a in B[l]])
  return AA,BB,changes
 checks=[];best.sort();
 for score,h,g,xy,i,j,kind in best:
  AA,BB,changes=moved(h,g,xy);key=tuple(sorted(changes.items()))
  if key in seen:continue
  seen.add(key);s=stats(x,AA,BB)
  if s is None:continue
  # Full support verification of accepted proposals.
  try:assert stats(x,AA,BB,True)==s
  except AssertionError:continue
  DD=[norm(sub(a,c)) for a in AA[h] for c in BB[g]];assert DD[i]==DD[j]
  checks.append(dict(h=h,g=g,xy=xy,kind=kind,edges=[i,j],pair_palette=len(set(DD)),stats=s))
  if len(checks)>=48:break
 out=dict(R=R,S=S,k=k,b=bb,n=n,N=N,Q=Q,baseline=base,pair_count=tested,singles=singles,one_group_solvable=one,two_group_solvable=both,two_group_only=both_only,triples=triples,triple_integral=triple_integral,triple_coset=triple_coset,rank2_pairs_of_solvable_constraints=rank2,rank2_integral=rank2_integral,rank2_coset=rank2_coset,proposals=len(best),checked=checks)
 print({key:v for key,v in out.items() if key not in ('Q','checked','baseline')},'baseline',base['K'],'checked',len(checks),'best',min((z['stats']['K'] for z in checks),default=None),flush=True)
 return out
if __name__=='__main__':
 out=[]
 for spec in [([5],[13],3,3)]:
  out.append(run(*spec));Path(__file__).with_name('results.json').write_text(json.dumps(out,indent=2)+'\n')
