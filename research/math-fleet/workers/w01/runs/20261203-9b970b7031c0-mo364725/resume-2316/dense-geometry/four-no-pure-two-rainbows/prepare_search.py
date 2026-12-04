from two_rainbow_scout import *
from pathlib import Path
D=json.load(open('stage1.json'));U=list(map(tuple,D['ts'][0]));idx={v:i for i,v in enumerate(U)}
@lru_cache(None)
def det(c):
 if not c:return 1
 return sum((-1)**i*v[0]*det(tuple(c[j][1:]for j in range(len(c))if j!=i))for i,v in enumerate(c)if v[0])
units=[sum(1<<i for i in ids)for ids in combinations(range(len(U)),4)if abs(det(tuple(U[i]for i in ids)))==1]
def Smap(p,sg):return [idx[norm(tuple(s*v[i]for s,i in zip(sg,p)))[0]]for v in U]
maps=[Smap(p,(1,)+s)for p in permutations(range(4))for s in product((-1,1),repeat=3)]
def tr(m,p):return sum(1<<p[i]for i in range(len(U))if m>>i&1)
starts=[]
for i,s in enumerate((1,-1)):
 ts=list(map(tuple,D['ts'][i+1]));maximal=[]
 for m in sorted(D['ss'][i],key=int.bit_count,reverse=True):
  if not any(not(m&~z)for z in maximal):maximal.append(m)
 base=(1<<idx[(1,1,1,0)])|(1<<idx[(1,s,0,1)])
 stabil=[p for p in maps if tr(base,p)==base];can={}
 for m in maximal:
  tt={ts[j]for j in range(len(ts))if m>>j&1}|{(0,0)}
  old=sum(1<<j for j,v in enumerate(U)if norm(proj(v,s))[0]in tt)
  can[min(tr(old,p)for p in stabil)]=1
 print(s,'upper orbit',len(can),'stab',len(stabil))
 starts += [(base,m) for m in can]
nr=D['rs'][0]
with open('upper-input.txt','w')as f:
 print(len(U),len(units),len(nr),len(starts),file=f);print(*units,file=f)
 for r,ms in nr:print(sum((v%2)<<j for j,v in enumerate(r)),len(ms),*ms,file=f)
 for b,m in starts:print(b,m,file=f)
print('starts',len(starts),'units',len(units),'relations',len(nr))
