"""Independent exhaustive color and common-neighbor checks for a nonsymmetric table."""
import itertools,json,random
domain=list(itertools.product(range(2),range(2),range(3)))
fiber=list(itertools.product(range(2),range(3)))
def sub(x,y):return ((x[0]-y[0])%2,(x[1]-y[1])%3)
def B(x,y):return (x[0]*y[1]%2,x[2]*y[2]%3)
def plus(x,y):return tuple((a+b)%n for a,b,n in zip(x,y,[2,2,3]))
def sumC(x,y):return ((x[0]+y[0])%2,(x[1]+y[1])%3)
assert all(B(plus(x,y),z)==sumC(B(x,z),B(y,z)) and B(z,plus(x,y))==sumC(B(z,x),B(z,y)) for x,y,z in itertools.product(domain,repeat=3))
assert B((1,0,0),(0,1,0))!=B((0,1,0),(1,0,0))
R=lambda x:x[:2]
S=lambda x:2*x[2]%3
colors=0
for x,y,u,v in itertools.product(domain,repeat=4):
 if (R(x)==R(y) and S(u)==S(v)) or (S(x)==S(y) and R(u)==R(v)):
  assert sub(B(y,u),B(x,u))==sub(B(y,v),B(x,v));colors+=1
rng=random.Random(552)
L=[domain[(5*i+3)%12] for i in range(12)]
M=[domain[(i*i+7*i+3)%12] for i in range(12)]
def witness(mask):
 for i,j in itertools.combinations(range(12),2):
  seen={}
  for u in sorted(mask[i]&mask[j]):
   d=sub(B(L[j],M[u]),B(L[i],M[u]))
   if d not in seen:seen[d]=u;continue
   v=seen[d]
   x=(i,(0,0));y=(j,d)
   z=(u,B(L[i],M[u]));w=(v,B(L[i],M[v]))
   adj=lambda a,b:b[0] in mask[a[0]] and sumC(a[1],b[1])==B(L[a[0]],M[b[0]])
   assert x!=y and z!=w and all(adj(a,b) for a in [x,y] for b in [z,w])
   return x,y,z,w
 return None
examples=[witness([set(rng.sample(range(12),8)) for i in range(12)]) for _ in range(128)]
assert all(examples)
print(json.dumps({'domain':'C2 × C2 × C3','fiber':'C2 × C3','table':'B((a,b,c),(d,e,f))=(ae mod 2, cf mod 3)','size':12,'fiber_size':6,'noncommuting_inputs':[[1,0,0],[0,1,0]],'additivity_triples_exhausted':12**3,'all_label_quadruples':12**4,'colored_rectangles_checked':colors,'row_distinct_labels':len(set(L)),'col_distinct_labels':len(set(M)),'directed_degree_eight_masks_witnessed':len(examples),'one_witness':examples[0]},indent=2))
