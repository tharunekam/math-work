from itertools import combinations
E=((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))
def add(a,b):return a[0]+b[0],a[1]+b[1]
def sub(a,b):return a[0]-b[0],a[1]-b[1]
def dist(a,b=(0,0)):
 x,y=sub(a,b);return max(abs(x),abs(y),abs(x+y))
B=[(a,b) for a in range(-2,3) for b in range(-2,3) if dist((a,b))<=2]
R=[v for v in B if dist(v)==2]
def rot(v):a,b=v;return -b,a+b
def canonical(S):
 T=list(S);reps=[]
 for i in range(6):
  for A in (T,[(b,a) for a,b in T]):
   z=min(A);reps.append(tuple(sorted(sub(v,z) for v in A)))
  T=[rot(v) for v in T]
 return min(reps)
def grow(shapes):
 out=set()
 for S in shapes:
  for v in S:
   for r in R:
    z=add(v,r)
    if all(dist(z,w)>=2 for w in S):out.add(canonical((*S,z)))
 return out

def certificate(S):
 F=set(S);V={add(v,b) for v in F for b in B}-F
 faces={tuple(sorted((v,add(v,E[i]),add(v,E[(i+1)%6])))) for v in V for i in range(6) if add(v,E[i]) in V and add(v,E[(i+1)%6]) in V}
 if not faces:return (False,0,0,0)
 edge_faces={}
 for f in faces:
  for e in combinations(f,2):edge_faces.setdefault(e,[]).append(f)
 components=[];todo=set(faces)
 while todo:
  f=todo.pop();stack=[f];comp=[f]
  while stack:
   f=stack.pop()
   for e in combinations(f,2):
    for g in edge_faces[e]:
     if g in todo:todo.remove(g);stack.append(g);comp.append(g)
  components.append(comp)
 best=(False,0,0,0)
 for comp in sorted(components,key=len,reverse=True):
  anchored=set().union(*map(set,comp));layers=0
  while len(anchored)<len(V):
   new=set()
   for v in V-anchored:
    ds=[e for e in E if add(v,e) in anchored]
    if any(a[0]*b[1]!=a[1]*b[0] for a,b in combinations(ds,2)):new.add(v)
   if not new:break
   anchored|=new;layers+=1
  best=max(best,(len(anchored)==len(V),len(anchored),len(comp),layers))
  if best[0]:break
 return best
def has_ring(S):
 F=set(S); offsets=[add(E[i],E[(i+1)%6]) for i in range(6)]
 return any(all(add(sub(v,o),w) in F for w in offsets) for v in F for o in offsets)

if __name__=='__main__':
 shapes={((0,0),)}
 expected=[1,2,8,45,322,2859,26675]
 expected_rings=[0,0,0,0,0,1,4]
 expected_layers=[0,0,1,1,2,2,4]
 for k in range(1,8):
  if k>1:shapes=grow(shapes)
  nring=0;maxlayers=0
  for S in sorted(shapes):
   a=certificate(S); ring=has_ring(S)
   assert a[0] == (not ring), (S,a,ring)
   if ring:nring+=1
   else:maxlayers=max(maxlayers,a[3])
  assert (len(shapes),nring,maxlayers)==(expected[k-1],expected_rings[k-1],expected_layers[k-1])
  print(k,len(shapes),len(shapes)-nring,nring,maxlayers,flush=True)
 print('PASS: k, total, propagated, ring-obstructed, max extra layers')
