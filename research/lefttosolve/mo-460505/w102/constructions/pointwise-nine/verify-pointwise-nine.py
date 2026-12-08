from itertools import combinations,product
from collections import Counter
# H index a+3b+9z, field a+3b
V=range(27); F=range(9); T=[1,3,4,7]
def add(a,b):return sum(((a//p+b//p)%3)*p for p in [1,3,9])
def neg(a):return sum((-(a//p)%3)*p for p in [1,3,9])
def sub(a,b):return add(a,neg(b))
def mul(a,b):return ((a%3*(b%3)-(a//3)*(b//3))%3)+3*((a%3*(b//3)+a//3*(b%3))%3)
def can(a):return min(a,neg(a))
def tr(a):return add(a,mul(mul(a,a),a)) # in 0,1,2
plus=[[add(a,b) for b in V] for a in V]; minus=[[sub(a,b) for b in V] for a in V]; N=[neg(a) for a in V]; M=[[mul(a,b) for b in F] for a in F];sq=[M[a][a] for a in F]; cube=[M[a][sq[a]] for a in F]; inv=[0]+[next(b for b in range(1,9) if M[a][b]==1) for a in range(1,9)]; pts=sorted({can(a) for a in range(1,27)}); Qs=[q for q in combinations(pts,4) if all(can(plus[a][b]) not in q and can(minus[a][b]) not in q for a,b in combinations(q,2))]; assert len(Qs)==234
S=[set(M[t][sq[a]] for a in range(1,9)) for t in T]
# allowed local masks

def local(q,i):
 forbidden={can(x) for x in S[i]}|set(q); A=[[] for _ in range(5)]
 def rec(chosen,cand):
  A[len(chosen)].append(tuple(chosen))
  for k,x in enumerate(cand):
   rest=[y for y in cand[k+1:] if can(minus[x][y]) not in forbidden and all(plus[plus[x][y]][z] not in S[i]|{0} for z in chosen)]
   rec(chosen+[x],rest)
 rec([],list(V));return A

def norm(a):return tuple(a)==min(tuple(sorted(plus[x][b] for x in a)) for b in V)
# triple normalized signs from chart dependency; forbidden signed offset sum
# field function returns correction for j, t with parameter coefficients
from functools import lru_cache
@lru_cache(None)
def triples(lam,beta):
 out={}
 for ii in combinations(range(4),3):
  i,j,k=ii; a,b=next((a,b) for a,b in product([1,2],repeat=2) if plus[plus[T[i]][M[a][T[j]]]][M[b][T[k]]]==0); signs=(1,a,b)
  def corr(jj,t):
   u=M[jj][inv[t]]; d=M[cube[u]][t]; return plus[M[2][M[sq[u]][t]]][M[lam][d]]+9*tr(M[beta][d])
  Z=set()
  for x in F:
   y=M[M[neg(a)][b]][x]; # j_j = -a*b*j_k, since j_i=0
   Z.add(neg(plus[corr(0,T[i])][plus[corr(y,T[j]) if a==1 else neg(corr(y,T[j]))][corr(x,T[k]) if b==1 else neg(corr(x,T[k]))]]))
  out[ii]=(signs,Z)
 return out
@lru_cache(None)
def tables(q):
 a=[local(q,i) for i in range(4)]; return [[[(sum(1<<x for x in l),l) for l in z] for z in aa] for aa in a], [[[(sum(1<<x for x in l),l) for l in z if norm(l)] for z in aa] for aa in a]
def solve(q,lam,beta,all_solutions=False):
 results=set()
 a,an=tables(q); tt=triples(lam,beta); forbidden={}
 for ij in combinations(range(4),2):
  for k in range(4):
   if k in ij:continue
   ii=tuple(sorted((*ij,k))); signs,Z=tt[ii]; i,j=ij;s=[signs[ii.index(l)] for l in (i,j,k)]
   f=[]
   for x in V:
    row=[]
    for y in V:
     d=plus[x if s[0]==1 else neg(x)][y if s[1]==1 else neg(y)]; row.append(sum(1<<(minus[z][d] if s[2]==1 else neg(minus[z][d])) for z in Z))
    f.append(row)
   forbidden[i,j,k]=f
 def forb(i,j,k,A,B):
  if i>j:i,j,A,B=j,i,B,A
  f=forbidden[i,j,k];m=0
  for x in A:
   for y in B:m|=f[x][y]
  return m
 for i,j in combinations(range(4),2):
  k,l=[x for x in range(4) if x not in [i,j]]
  for sz,sz2 in product([3,4],repeat=2):
   rem=12-sz-sz2
   if rem>2*min(sz,sz2):continue
   for _,A in an[i][sz]:
    for _,B in an[j][sz2]:
     m1=forb(i,j,k,A,B);m2=forb(i,j,l,A,B)
     for c in range(max(0,rem-min(sz,sz2)),min(sz,sz2)+1):
      d=rem-c
      if d<0 or d>4:continue
      Cs=[C for m,C in a[k][c] if not m&m1];Ds=[(m,D) for m,D in a[l][d] if not m&m2]
      if not Cs or not Ds:continue
      for C in Cs:
       fm=forb(i,k,l,A,C)|forb(j,k,l,B,C)
       for m,D in Ds:
        if not m&fm:
         sol={i:A,j:B,k:C,l:D}
         if not all_solutions:return sol
         results.add(tuple(sol[z] for z in range(4)))
 return sorted(results) if all_solutions else None
def qreps(beta):
 unseen=set(Qs); reps=[]
 while unseen:
  q=min(unseen); orb=set()
  for a,s,e,frob in product(range(1,9),[1,2],range(9) if not beta else [0],[0,1]):
   def transform(x):
    az,z=x%9,x//9
    if frob:az=cube[az]
    return can(plus[M[a][az]][M[e][z]]+9*(s*z%3))
   orb.add(tuple(sorted(map(transform,q))))
  assert orb<=unseen; unseen-=orb; reps.append((q,len(orb)))
 return reps
# Independent physical cross-chart check: all j triples, not the reduced one-parameter formula.
def correction(u,t,lam,beta):
 d=M[cube[u]][t]
 return plus[M[2][M[sq[u]][t]]][M[lam][d]]+9*tr(M[beta][d])
def signed(x,s):return x if s==1 else neg(x)
def check_cross(lam,beta):
 for ii,(signs,Z) in triples(lam,beta).items():
  actual=set()
  for us in product(F,repeat=3):
   j=[signed(M[u][T[i]],s) for u,i,s in zip(us,ii,signs)]
   if plus[plus[j[0]][j[1]]][j[2]]:continue
   h=[signed(correction(u,T[i],lam,beta),s) for u,i,s in zip(us,ii,signs)]
   actual.add(neg(plus[plus[h[0]][h[1]]][h[2]]))
  assert actual==Z
# Physical coordinates in little-endian ternary encoding (a,b,z,j1,j2,t1,t2).
def digits(x):return [(x//3**i)%3 for i in range(7)]
def point_groups(q,lam,beta,sol):
 groups=[[x] for x in q]
 for t,A in zip(T,sol):
  for r in A:
   groups.append([plus[r][correction(u,t,lam,beta)]+27*M[u][t]+243*t for u in F])
 assert len(groups)==16 and sum(map(len,groups))==112
 return groups
# No optimization solver is needed: integer dual multipliers certify each exclusion.
def check_dual(groups,certificate):
 assert certificate and all(0<n<2187 and isinstance(v,int) and v>0 for n,v in certificate)
 totals=[0]*len(groups)
 for n,v in certificate:
  f=digits(n)
  for i,G in enumerate(groups):
   totals[i]+=v*sum(sum(a*b for a,b in zip(f,digits(p)))%3==0 for p in G)
 bound=max((c+len(G)-1)//len(G) for c,G in zip(totals,groups))
 assert 24*sum(v for _,v in certificate)>108*bound
 return bound
if __name__=='__main__':
 import json,gzip,base64,hashlib
 from pathlib import Path
 data=Path(__file__).with_name('dual-certificates.json.gz.b64').read_bytes()
 certs=json.loads(gzip.decompress(base64.b64decode(data)))
 used=set(); total=0; zero=0; classes=0
 for lam,beta in [(0,0),(1,0),(0,1)]:
  check_cross(lam,beta)
  for q,n in qreps(beta):
   res=solve(q,lam,beta,True); classes+=1
   key='-'.join(map(str,(lam,beta,*q)))
   if res:
    assert len(res)==len(certs[key]); used.add(key)
    for sol,certificate in zip(res,certs[key]):
     bound=check_dual(point_groups(q,lam,beta,sol),certificate)
     zero+=bound==0; total+=1
   else:assert key not in certs
   print(lam,beta,q,n,len(res),flush=True)
 assert used==set(certs) and classes==31 and total==1134 and zero==2
 print('classes',classes,'caps',total,'empty',zero,'exact dual',total-zero,'certificate archive sha256',hashlib.sha256(data).hexdigest())
