from itertools import combinations,permutations,product
import json
S=198
seed=[tuple(map(int,l.split())) for l in open('seed.txt')]
B=sorted(n for n,x,y,w,h in seed if x==0 or y==0 or x+w==S or y+h==S)
C=(40,43,47,51)
assert len(B)==14 and sum(n*(n+1) for n,*_ in seed)==S*S
rows=[]
for cs in combinations(B,4):
 if cs==C: continue
 need=4*S-sum(B)-sum(cs)-4
 if not 0<=need<=10:continue
 E=[n for n in B if n not in cs]; choices=[[] for _ in range(S+1)]
 for m in range(1,1<<10):
  a=sum(E[i] for i in range(10) if m>>i&1)
  for v in range(a,min(S,a+m.bit_count())+1):choices[v].append(m)
 for tail in permutations(cs[1:]):
  if tail[0]>tail[-1]:continue
  c=(cs[0],)+tail
  for r in range(16):
   w=[n+((r>>i)&1) for i,n in enumerate(c)];h=[2*n+1-x for n,x in zip(c,w)]
   t=[S-w[0]-w[1],S-h[1]-h[2],S-w[2]-w[3],S-h[3]-h[0]]
   a,b,d,e=[choices[v] for v in t]; eset=set(e)
   count=sum(1 for x in a for y in b if not x&y for z in d if not (x|y)&z and (1023^(x|y|z)) in eset)
   if count:rows.append((list(c),r,count))
print('boundary',B,'candidates',len(rows),'partitions',sum(x[2] for x in rows),'corner_sets',len(set(tuple(sorted(x[0])) for x in rows)))
json.dump(rows,open('candidates.json','w'));open('candidates.txt','w').write(''.join(' '.join(map(str,c+[r,k]))+'\n' for c,r,k in rows))
