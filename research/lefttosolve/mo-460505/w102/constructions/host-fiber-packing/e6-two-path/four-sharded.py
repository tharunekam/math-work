from verify import *
from collections import defaultdict

# all normalized distinct-direction 4+4 allocations, not only first Y witness

def cap(K):
 return all(not(sec(x,y)&K) for x,y in combinations(K,2))

def ys_all(L,M,data,must):
 K=set(A)|set(L)|must;AL=set(A)|set(L);span={(0,)*7}
 for col in zip(*M):span |= {add(x,col) for x in span}|{sub(x,col) for x in span}
 ys=[]
 for y in span:
  if not any(y) or canon(y)!=y or y in AL:continue
  if not any(y[5:]) and sum(bool(v) for v in y[:5])<=3:continue
  if any(sec(y,x)&K for x in K-{y}):continue
  if any((y in H and y not in C) or any(sec(a,y)&H and not(a in S and y in C) for a in A) for H,S,C in data):continue
  ys.append(y)
 mat=tuple(M[i][j] for i in range(7) for j in range(i,7));outs={y:tuple(y[i]*y[j]%3 for i in range(7) for j in range(i,7)) for y in ys}
 pairs=defaultdict(list)
 ys=sorted(ys)
 for i,j in combinations(range(len(ys)),2):pairs[add(outs[ys[i]],outs[ys[j]])].append((i,j))
 for s,ij in pairs.items():
  for i,j in ij:
   for k,l in pairs.get(sub(mat,s),[]):
    if j>=k:continue
    yy={ys[i],ys[j],ys[k],ys[l]}
    if cap(K|yy):yield yy

def roster_domains(data,K):
 out=[]
 for H,S,C in data:
  if not C:
   if H&K!=S:return None
   out.append((H,S,[None]));continue
  known=H&K-S
  if known:
   if len(known)!=1 or not known<=C:return None
   out.append((H,S,list(known)));continue
  domain=[]
  for t in C:
   if any(sec(t,k)&K for k in K):continue
   if any((t in J and t not in B and t not in T) or any(sec(a,t)&J and not(a in T and t in B|T) for a in A) for J,T,B in data):continue
   domain.append(t)
  if not domain:return None
  out.append((H,S,domain))
 return out

def full_pair_rosters(data,K):
 dom=roster_domains(data,K)
 if dom is None:return
 for choices in product(*(d for H,S,d in dom)):
  KK=K|{t for t in choices if t is not None}
  if not cap(KK):continue
  h=[(H,S|({t} if t is not None else set())) for (H,S,d),t in zip(dom,choices)]
  if any(H&KK!=S for H,S in h):continue
  if any(sec(a,t)&H and not(a in S and t in S) for H,S in h for a in A for t in KK-{a}):continue
  yield KK,h

def forced_hosts(K,h):
 # Collisions between distinct compulsory secants require a host containing their union.
 at=defaultdict(set)
 for a in A:
  for x in K-{a}:
   for q in sec(a,x):at[q].update((a,x))
 known={H:frozenset(S) for H,S in h}
 for q,S in at.items():
  if len(S)<4:continue
  if len(S)>4:return None
  span={(0,)*7}
  for x in S:span|={add(x,y) for y in span}|{sub(y,x) for y in span}
  if len(span)!=27:return None
  H=frozenset(canon(x) for x in span if any(x));S=frozenset(S)
  if H&K!=S:return None
  if H in known and known[H]!=S:return None
  known[H]=S
 for H,J in combinations(known,2):
  I=H&J
  if len(I)>1 or not I<=known[H]&known[J]:return None
 for H,S in known.items():
  if any(q in H and not T<=S for q,T in at.items()):return None
 return known

def num(x):return sum(v*3**i for i,v in enumerate(x))

def main():
 shard=int(sys.argv[1]) if len(sys.argv)>1 else 0
 shards=int(sys.argv[2]) if len(sys.argv)>2 else 1
 counts=Counter();survivors=[]
 for ia,(a,f) in enumerate(paths(first,fl,4)):
  if ia%shards!=shard:continue
  for b,s in paths([zero],[],4,f):
   al=list(allocate(f,s))
   if not al:continue
   L=[x+(1,0) for x in a]+[x+(0,1) for x in b]; M=matrix(L)
   if rank(M) not in (3,4):continue
   L=[canon(x) for x in L]
   for t in al:
    status,dat=hosts(L,f,s,t,4)
    if not dat:continue
    counts['host allocations']+=1;data,must=dat;yy=list(ys_all(L,M,data,must));counts['Y sets']+=len(yy)
    if yy:counts['allocations with Y']+=1
    for Y in yy:
     K=set(A)|set(L)|Y|must
     for KK,h in full_pair_rosters(data,K):
      counts['pair roster completions']+=1
      T=KK-(set(A)|set(L)|Y)
      H=forced_hosts(KK,h)
      if H is None:continue
      counts['forced host completions']+=1
      survivors.append(dict(L=list(map(num,L)),Y=sorted(map(num,Y)),T=sorted(map(num,T)),labels=f+s,allocation=t,hosts=sorted([sorted(map(num,S)) for S in H.values()])))
 print(dict(counts));open(f'four-survivors-{shard}.json','w').write(json.dumps(survivors,separators=(',',':'))+'\n')
if __name__=='__main__':main()
