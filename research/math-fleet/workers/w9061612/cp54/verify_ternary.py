"""Exact ternary fan-angle rank checks for the CP40 (2,5,6) pending inputs.
Reconstruct each tree component in unit diameter-edge coordinates, compare squared
lengths, and eliminate only by necessary polynomial identities.  A missing
certificate leaves the corresponding rank assignment open.
"""
from collections import Counter,defaultdict
from itertools import combinations,product
from math import comb,prod
from functools import lru_cache
import time,sys,json
import sympy as S
N=13
def ck(a,b):return (a,b-a) if b-a<=6 else (b,13+a-b)

def coordinate_lengths(J,K,w):
    e=[]
    for a in range(N):
        if (a-6)%N not in J:e.append((a,(a+6)%N))
        if a in J and not K>>a&1:e.append((a,(a+5)%N))
    ns=[sorted([b if a==i else a for a,b in e if i in (a,b)],key=lambda j:(j-i)%N) for i in range(N)]
    labels=sorted(set(w)-{'0'});assert len(labels)==3
    def inc(i,a,b):
        h=[0,0,0];p,q=ns[i].index(a),ns[i].index(b)
        for z in range(min(p,q),max(p,q)):
            k=labels.index(w[ns[i][z]]);h[k]+=1 if q>p else -1
        return tuple(h)
    co={};comp={};sizes=[]
    for root in range(N):
        if root in co:continue
        co[root]=Counter();comp[root]=root;q=[(root,None,(0,0,0),1)];sizes.append(0)
        for i,pa,e,sign in q:
            sizes[-1]+=1
            for j in ns[i]:
                if j==pa:continue
                assert j not in co
                z=inc(i,ns[i][0] if pa is None else pa,j);h=tuple(a+b for a,b in zip(e,z))
                a=co[i].copy();a[h]+=sign;co[j]=a;comp[j]=root;q.append((j,i,h,-sign))
    assert sorted(sizes)==[2,5,6]
    out={}
    for a,b in combinations(range(N),2):
        if comp[a]!=comp[b]:continue
        d=co[b].copy();d.subtract(co[a]);v=Counter()
        for e,i in d.items():
            for f,j in d.items():
                h=tuple(a-b for a,b in zip(e,f));v[min(h,tuple(-a for a in h))]+=i*j
        out[ck(a,b)]=tuple(sorted((h,c) for h,c in v.items() if c))
    assert len(out)==26
    return out


def get_groups(row):
 d=coordinate_lengths(tuple(row['J']),row['mask'],row['word']);groups=defaultdict(list)
 for key,form in d.items():groups[form].append(key)
 iv={(i,t):tuple(map(int,row['ranks'][2*(6*i+t-1):2*(6*i+t)])) for i in range(13) for t in range(1,7)}
 opts=[range(max(iv[k][0] for k in es),1+min(iv[k][1] for k in es)) for es in groups.values()]
 return groups,iv,opts
x,y,w=S.symbols('x y w')
V=(x,y,w)
@lru_cache(None)
def rat_cos(e):
 a,b=S.Integer(1),S.Integer(0);den=S.Integer(1)
 for h,u in zip(e,V):
  if not h:continue
  N=2*abs(h);zeta=u if h>0 else -u
  real=sum((-1)**(i//2)*comb(N,i)*zeta**i for i in range(0,N+1,2))
  imag=sum((-1)**((i-1)//2)*comb(N,i)*zeta**i for i in range(1,N+1,2))
  a,b=a*real-b*imag,b*real+a*imag
  den*=((1+u*u)**abs(h))
 return a/den
@lru_cache(None)
def squared(f):return S.factor(sum(c*rat_cos(h) for h,c in f))
def eqs_for(ranks,groups):
 known={};eqns=[]
 for j,(rank,f) in enumerate(zip(ranks,groups)):
  if rank in known: eqns.append((rank,known[rank],j,S.factor(squared(f)-squared(tuple(groups)[known[rank]]))))
  else:known[rank]=j
 return eqns

BOUNDS={x:S.Rational(1,4),y:S.Rational(3,5),w:S.Rational(3,5)}
@lru_cache(None)
def box_nonzero(expr):
 vs=tuple(a for a in V if a in expr.free_symbols)
 if not vs:return expr!=0
 p=S.Poly(expr,*vs,domain=S.ZZ)
 if len(vs)==1:
  u=vs[0];p=p.sqf_part()
  for edge in (0,BOUNDS[u]):
   linear=S.Poly(u-edge,u,domain=S.QQ)
   p=p.to_field().exquo(p.to_field().gcd(linear))
  return p.degree()==0 or p.count_roots(0,BOUNDS[u])==0
 deg=p.degree_list();terms=dict(p.terms())
 for i,u in enumerate(vs):
  n,d=map(int,BOUNDS[u].as_numer_denom());repl=defaultdict(int)
  for es,coef in terms.items():
   j=es[i];coeff=int(coef)*n**j*d**(deg[i]-j)
   for k in range(deg[i]-j+1):
    idx=es[:i]+(j+k,)+es[i+1:];repl[idx]+=coeff*comb(deg[i]-j,k)
  terms=repl
 signs={a>0 for a in terms.values() if a}
 return len(signs)==1
@lru_cache(None)
def factors(e):
 if e==0:return None
 res=S.Poly(e,*V,domain=S.QQ).clear_denoms(convert=True)[1]
 return tuple(f.as_expr() for f,k in res.factor_list()[1] if not box_nonzero(f.as_expr()))
def variables(eqs):
 return set().union(*(f.free_symbols for f in eqs))
def eliminate(eqs):
 # Every same-rank equality must vanish. Factor choices form an exact disjunction.
 system=[];seen=set()
 for e in eqs:
  fs=factors(e)
  if fs is None:continue
  if not fs:return {'reason':'nonvanishing equality','polynomial':str(e)}
  if fs not in seen:seen.add(fs);system.append(fs)
 if not system:return None
 branches=[]
 for branch in product(*system):
  equations=tuple(dict.fromkeys(branch));vars=variables(equations)
  if len(equations)<2 or not vars:return None
  success=None
  for u in sorted(vars,key=lambda k:(max(S.degree(f,k) for f in equations),sum(S.degree(f,k) for f in equations),-V.index(k))):
   with_u=[f for f in equations if u in f.free_symbols]
   without=[f for f in equations if u not in f.free_symbols]
   if len(with_u)<2:continue
   pivot=min(with_u,key=lambda f:(S.degree(f,u),S.count_ops(f)))
   # Any common root annihilates the resultant, including degree-drop specializations.
   cons=without+[S.resultant(pivot,f,u) for f in with_u if f!=pivot]
   check=eliminate(cons)
   if check is not None:
    success={'factors':[str(f) for f in equations],'eliminate':str(u),'certificate':check};break
  if success is None:return None
  branches.append(success)
 return {'branches':branches}
def evaluate(row):
 groups,iv,opts=get_groups(row);out=[]
 for ranks in product(*opts):
  equalities=eqs_for(ranks,groups)
  nums=[e.as_numer_denom()[0] for _,_,_,e in equalities]
  check=eliminate(nums)
  out.append({'ranks':ranks,'ties':[(r,i,j) for r,i,j,_ in equalities],'certificate':check})
 return {'marked':row['J'],'mask':row['mask'],'word':row['word'],'coordinate_pairs':sum(map(len,groups.values())),'distinct_forms':len(groups),'assignments':out,'all_excluded':all(e['certificate'] is not None for e in out)}

if __name__=='__main__':
 import hashlib
 from pathlib import Path
 raw=Path(sys.argv[1]).read_bytes()
 assert hashlib.sha256(raw).hexdigest()=='ea8248df64de72fdb5dd7601fcc32f0f1df6a45381d1e201f8ced6f1d7bad8b7'
 rows=[r for r in json.loads(raw) if r['arity']==3]
 assert len(rows)==30
 number=int(sys.argv[2])
 assert 1<=number<=len(rows)
 data=evaluate(rows[number-1])
 print(json.dumps(data,indent=2))
