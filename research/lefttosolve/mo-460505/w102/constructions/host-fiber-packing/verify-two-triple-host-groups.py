from itertools import product,combinations
from collections import Counter
P=list(product(range(3),repeat=2));Q=[(1,0),(0,1),(1,1),(1,2)]
M=list(product(P,repeat=2));O=((0,0),(0,0));I=((1,0),(0,1))
det=lambda m:(m[0][0]*m[1][1]-m[0][1]*m[1][0])%3
diff=lambda a,b:tuple(tuple((x-y)%3 for x,y in zip(u,v)) for u,v in zip(a,b))
dot=lambda a,b:sum(x*y for x,y in zip(a,b))%3
# normalize A0=0 and A1=I, both are graph matrices mod e1
A3=[m for m in M if det(m) and det(diff(m,I))];print('normalized third matrices',len(A3))
# encode projective 5-vectors as ternary integer
P5=[x for x in product(range(3),repeat=5) if any(x) and next(y for y in x if y)==1];ix={x:i for i,x in enumerate(P5)}
norm=lambda x:tuple((next(y for y in x if y)*y)%3 for y in x)
conf=[[0]*len(P5) for _ in P5]
for i,j in combinations(range(len(P5)),2):
 a,b=P5[i],P5[j];c=ix[norm(tuple((x+y)%3 for x,y in zip(a,b)))];d=ix[norm(tuple((x-y)%3 for x,y in zip(a,b)))];conf[i][j]=conf[j][i]=(1<<c)|(1<<d)
H=[ix[x+(0,0)] for x in ((1,0,0),(0,1,0),(0,0,1),(1,1,1))]
base=sum(1<<i for i in H);start=0
for i,j in combinations(H,2):start|=conf[i][j]
def extend(mask,forbid,ps):
 for p in ps:
  if (mask|forbid)>>p&1:return None
  s=mask
  while s:
   b=s&-s;s^=b;forbid|=conf[p][b.bit_length()-1]
  mask|=1<<p
 return mask,forbid
stat=Counter();examples=[]
for a in A3:
 A=[O,I,a];B=[b for b in M if all(b[1]!=v[1] for v in A)];stat['B matrices']+=len(B)
 points={b:[] for b in B}
 for b in B:
  for v in A:
   q=next(q for q in Q if dot(diff(v,b)[1],q)==0)
   points[b].append(ix[norm((dot(b[0],q),dot(v[0],q),dot(b[1],q))+q)])
 # all choices of three B with invertible differences; no cap pruning in census
 for b,c,d in combinations(B,3):
  if not(det(diff(b,c)) and det(diff(b,d)) and det(diff(c,d))):continue
  stat['structural triples']+=1
  result=extend(base,start,points[b]+points[c]+points[d]);
  if result is None:continue
  stat['cap survivors']+=1
  if len(examples)<3:examples.append((A,[b,c,d], [P5[i] for x in (b,c,d) for i in points[x]]))
print(dict(stat));print('examples',examples)
