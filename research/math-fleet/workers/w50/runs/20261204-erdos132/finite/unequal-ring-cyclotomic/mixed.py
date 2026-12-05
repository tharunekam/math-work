import itertools as I, math, sys, json, hashlib
from collections import Counter
import sympy as S
from sympy.polys.rings import ring
z,t=S.symbols('z t')
def palettes(m,k):
 L=math.lcm(m,k)
 mp=S.Poly(S.resultant(S.cyclotomic_poly(2*L,z),z*z-t*z+1,z),t).sqf_part().monic(); assert mp.is_irreducible
 K=S.QQ.algebraic_field((mp,S.CRootOf(mp,0))); R,x=ring('x',K); one=K.one; two=K.convert(2)
 co=[two,K.unit]
 for j in range(2,2*L+1): co.append(K.unit*co[-1]-co[-2])
 assert co[-1]==two
 def factors(p):
  c,fs=p.factor_list(); prod=R(c)
  for q,e in fs: prod*=q**e
  assert prod==p
  return [q.monic() for q,e in fs]
 patterns={}; counts=Counter()
 def record(vals,q,kind):
  if q is not None: vals=[v.rem(q) for v in vals]
  if any(not v for v in vals): return
  ids={}; pattern=tuple(ids.setdefault(v,len(ids)+1) for v in vals)
  patterns.setdefault(pattern,kind); counts[kind]+=1
 for phase in (0,1):
  pts=[(x,2*L*i//m) for i in range(m)]+[(R.one,2*L*j//k+phase) for j in range(k)]+[(R.zero,0)]
  vals=[a*a+b*b-a*b*co[(i-j)%(2*L)] for (a,i),(b,j) in I.combinations(pts,2)]
  record(vals,None,'special'+str(phase))
  pol=list(set(vals)); diffs={(a-b).monic() for a,b in I.combinations(pol,2) if (a-b).degree()>0}
  fs={q for d in diffs for q in factors(d)}
  for q in fs:
   if q not in (x,x-1,x+1): record(vals,q,'special'+str(phase))
 C=co[2]; cs=[two,C]; sn=[K.zero,one]
 for j in range(2,L+1): cs.append(C*cs[-1]-cs[-2]); sn.append(C*sn[-1]-sn[-2])
 assert cs[-1]==two and sn[-1]==K.zero
 chord=[two-v for v in cs]; s2=one-(C/two)**2
 for i in range(1,m//2+1):
  for j in range(1,k//2+1):
   A=chord[L*i//m]; B=chord[L*j//k]; rho=B/A
   if rho==one: continue
   a=rho+one-B; h=x*x-(K.convert(4)*rho-a*a)*s2; vals=[]
   for u,v in I.combinations(range(m+k+1),2):
    if v==m+k: d=R(rho if u<m else one)
    elif v<m: d=R(rho*chord[(v-u)*L//m])
    elif u>=m: d=R(chord[(v-u)*L//k])
    else:
     offset=((v-m)*L//k-u*L//m)%L; d=R(rho+one-a*cs[offset]/two)+x*sn[offset]
    vals.append(d)
   for q in factors(h): record(vals,q,'generic-phase')
 return patterns,counts

def check(m,k,patterns):
 N=m+k+1; E=list(I.combinations(range(N),2)); lookup={p:i for i,p in enumerate(E)}; rows=[]
 for n in range(8,min(10,N)+1):
  selections=[tuple(lookup[p] for p in I.combinations(s,2)) for s in I.combinations(range(N),n)]
  checks=hits=0; raremin=n*n
  for pat in patterns:
   for s in selections:
    c=Counter(pat[i] for i in s); rare=sum(v<=n for v in c.values()); raremin=min(raremin,rare); checks+=1
    if rare<=1: hits+=1; print('CANDIDATE',m,k,n,pat,s,dict(c),file=sys.stderr)
  rows.append(dict(n=n,subsets=len(selections),checks=checks,hits=hits,min_rare=raremin))
 return rows
if __name__=='__main__':
 for pair in sys.argv[1:]:
  m,k=map(int,pair.split(',')); assert m!=k and min(m,k)>=3
  pats,counts=palettes(m,k); sha=hashlib.sha256(json.dumps(sorted(pats),separators=(',',':')).encode()).hexdigest()
  print(json.dumps(dict(m=m,k=k,partitions=len(pats),raw=dict(counts),palette_sha256=sha,results=check(m,k,pats))),flush=True)
