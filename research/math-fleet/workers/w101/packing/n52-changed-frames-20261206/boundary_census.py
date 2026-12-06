from itertools import combinations,permutations,product
import json
S=198; seed=[tuple(map(int,l.split())) for l in open('seed.txt')];B={n for n,x,y,w,h in seed if x in (0,S-w) or y in (0,S-h)};C=(40,43,47,51); I=set(n for n,*_ in seed)-B
rows=[]; admissible=0
for old,new in product(sorted(B-set(C)),sorted(I)):
 b=B-{old}|{new}; need=4*S-sum(b)-sum(C)-4
 if not 0<=need<=10:continue
 admissible+=1; E=sorted(b-set(C)); choices=[[] for _ in range(S+1)]
 for m in range(1,1024):
  a=sum(E[i] for i in range(10) if m>>i&1)
  for v in range(a,min(S,a+m.bit_count())+1):choices[v].append(m)
 for tail in permutations(C[1:]):
  if tail[0]>tail[-1]:continue
  c=(C[0],)+tail
  for r in range(16):
   w=[n+((r>>i)&1) for i,n in enumerate(c)];h=[2*n+1-x for n,x in zip(c,w)]
   t=[S-w[0]-w[1],S-h[1]-h[2],S-w[2]-w[3],S-h[3]-h[0]]
   a,b,d,e=[choices[v] for v in t]; eset=set(e)
   count=sum(1 for x in a for y in b if not x&y for z in d if not (x|y)&z and (1023^(x|y|z)) in eset)
   if count:rows.append(list(c)+[r,count,old,new])
print('eligible swaps',admissible,'candidates',len(rows),'partitions',sum(x[5] for x in rows),'sets',len({tuple(x[6:]) for x in rows}))
json.dump(rows,open('boundary-candidates.json','w'));open('boundary-candidates.txt','w').write(''.join(' '.join(map(str,r))+'\n' for r in rows))
