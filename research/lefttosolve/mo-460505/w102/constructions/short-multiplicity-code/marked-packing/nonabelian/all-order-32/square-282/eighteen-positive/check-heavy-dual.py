"""Separate integer-only verifier for a single sparse hyperplane packing contradiction."""
from itertools import combinations
from pathlib import Path
import hashlib,json,sys
V=tuple(tuple((n//3**k)%3 for k in range(7))for n in range(2187))
def code(v):return sum(3**k*x for k,x in enumerate(v))
C=tuple(min(n,code([(-q)%3 for q in v]))for n,v in enumerate(V));R=[i for i in range(1,2187)if C[i]==i]
def rest(a,b):return tuple(C[code([(x+s*y)%3 for x,y in zip(V[a],V[b])])]for s in (1,-1))
def inside(h,v):return sum(x*y for x,y in zip(V[h],V[v]))%3==0
def check(cell,models,layouts,domain,mode):
 i,src,z=cell['index'],cell['source'],cell['pivot'];rs=list(map(int,domain[i].split()))
 src2,j,w,z2,n,d,*pool=rs;assert src==src2 and z==z2 and d==len(pool)and hashlib.sha256((' '.join(map(str,rs))+'\n').encode()).hexdigest()==cell['domain_sha256']
 raw=models[src];orig=raw[3:] if mode=='bare'else raw[2:20]
 Q=[{orig[i]for i in quad}for quad in layouts[j]['blocks']]
 if mode=='completed':Q+=[set(raw[20:24]),set(raw[24:28])]
 K=list(orig)+sorted(set.union(*Q)-set(orig));assert len(K)==n
 weights={v:(4 if i<5 else 1 if i<18 else 3)for i,v in enumerate(K)}
 M=set(orig[:5]);ordinals={p for b in Q for a,c in combinations(b,2)for p in rest(a,c)};missing=39-n
 incidence={p:[q for q in Q if p in q]for p in K};exact={}
 def bounds(k):
  if k in exact:return exact[k]
  h=R[k];S={x for x in K if inside(h,x)};zin=inside(h,z);wb=sum(weights[x]for x in S)
  assert wb%3==0
  counts={frozenset(q):len(q&S)for q in Q};assert all(x!=3 for x in counts.values())
  contained=[q for q in Q if len(q&S)==4];known=sum(len(q&M)for q in contained)
  maxP=0
  if zin:maxP=(84-len({min(o,*rest(o,z))for o in ordinals if inside(h,o)}))//3
  eligible=[int(inside(h,x))for x in pool];cap=sum(eligible);allow=[]
  for t in range(max(0,missing-len(pool)+cap),min(missing,cap)+1):
   num=t+len(S)
   if wb+3*t+12*zin>75:continue
   outside=39-num
   if t<missing and num>29:continue
   if any(num>(38-9*weights[x])+6*weights[x]-sum(max(0,2-len(q&S))for q in incidence[x]) for x in set(K)-S):continue
   req={}
   for x in S:
    base=sum(x in q for q in contained)
    cnt=sum(len(s&S)==1 for s in incidence[x]);minimum=num-1-(38-9*weights[x])
    while 3*weights[x]+2*base-cnt<minimum:base+=1
    req[x]=base
   if any(k>3*weights[x]for x,k in req.items()):continue
   extra=max(0,(num-20)//2)
   for pz in range(maxP+1):
    internal=(wb+3*t)//3+4*zin-8-pz
    if zin and num>37+3*pz:continue
    if internal<len(contained)or 6*internal>num*(num-1)//2:continue
    if sum(req[x]for x in S&M)>known+(internal-len(contained))+(10-len(Q)):continue
    if sum(req.values())+t*extra>4*internal:continue
    allow.append(t);break
  exact[k]=(eligible,allow);return eligible,allow
 if 'empty'in cell:assert not bounds(cell['empty'])[1];return 1
 if 'rows'not in cell:return 0
 coeff=[0]*len(pool);rhs=0
 for row,m in cell['rows']:
  assert isinstance(m,int)and m>0
  if row<2*len(R):
   k=row%len(R);sgn=1 if row<len(R)else -1;es,al=bounds(k)
   assert al
   rhs+=m*(max(al)if sgn==1 else -min(al));coeff=[p+sgn*m*x for x,p in zip(es,coeff)]
  elif row in [2*len(R),2*len(R)+1]:
   a=1 if row==2*len(R)else -1;rhs+=m*missing*a;coeff=[p+m*a for p in coeff]
  else:
   col=row-2*len(R)-2;assert 0<=col<len(pool);coeff[col]+=m;rhs+=m
 assert min(coeff)>=0 and rhs<0 and rhs==cell['rhs'],(rhs,min(coeff))
 return 1
if __name__=='__main__':
 mode=sys.argv[1];modelsFile,domainFile=('eight-physical-r7.tsv','bare-eight-domains.tsv')if mode=='bare'else ('twelve-pair-sections.tsv','twelve-pivot-domains.tsv')
 rows=[list(map(int,s.split()))for s in Path(modelsFile).read_text().splitlines()];dom=Path(domainFile).read_text().splitlines();layouts=json.loads(Path('signed-subsystems.json').read_text());num=0
 for fname in sys.argv[2:]:
  for s in Path(fname).read_text().splitlines():
   cert=json.loads(s);v=check(cert,rows,layouts,dom,mode);num+=v;print(cert['index'],v,cert.get('rhs'),flush=True)
 print('PASS checked',num,'exact contradictions')
