import itertools, json, math
A=lambda x:336*x*x+1
B=lambda x:1008*x*x+1
Y=lambda x:504*x*x+1
R=lambda x:252*x*x+1
N=lambda x:452*Y(x)**2+52

def val(x,p):
 e=0
 while x%p==0: e+=1; x//=p
 return e

def exact(f,p,e,r):
 assert f(r)%p==0 and e>=1
 m=p
 for _ in range(1,e):
  r,= [r+t*m for t in range(p) if f(r+t*m)%(p*m)==0]; m*=p
 return next(r+t*m for t in range(p) if f(r+t*m)%(p*m)!=0),m*p

allrows=[(a,b,c,2*(a+1)*(b+1)*(c+2),5**a*11**b*113**c) for a,b,c in itertools.product(range(1,20),range(1,20),range(19)) if 2*(a+1)*(b+1)*(c+2)<=167]
M=max(r[-1] for r in allrows); threshold=math.isqrt((M-1)//336)+1
assert 336*(threshold-1)**2+1<=M<336*threshold**2+1
rows=[r[:4] for r in allrows if 4*r[3]<=167]
assert all(2*r[3]>0 for r in rows)
assert all(A(x)%113 for x in range(113)) and all(B(x)%5 for x in range(5))
assert all((5*x**3)%7!=1 for x in range(7))
assert all((55*x**3)%9!=4 and (11*x**3)%9!=1 for x in range(9))
profiles=[]
for a,b,c,T in rows:
 for side in ['A','B']:
  for branch in [13,15]:
   for extra in ['none','A','B'] if T==16 else ['none']:
    specs=[(2,1,64),(3,1,9),(7,1,7),(13,3,169),(17,1 if branch==13 else 4,17)]
    x,m=exact(A,5,a,2); specs.append((5,x,m))
    x,m=exact(A if side=='A' else B,11,b,3 if side=='A' else 5); specs.append((11,x,m))
    x,m=exact(B,113,c,38) if c else (1,113); specs.append((113,x,m))
    if extra!='none':
     l,root,f=(173,15,A) if extra=='A' else (179,52,B)
     x,m=exact(f,l,1,root); specs.append((l,x,m))
    specs.sort()
    ka=5**a*(11**b if side=='A' else 1)*(173 if extra=='A' else 1)
    kb=113**c*(11**b if side=='B' else 1)*(179 if extra=='B' else 1)
    for l,x,m in specs:
     assert x%l
     assert val(A(x),l)==val(ka,l)<val(m,l)
     assert val(B(x),l)==val(kb,l)<val(m,l)
     assert val(Y(x),l)==int(l==13)<val(m,l)
     assert R(x)%l
     if l in [2,3,5,7,11,13]: assert N(x)%math.gcd(m,360360)==0
     if l==17: assert N(x)%17==branch
    profiles.append([a,b,c,side,branch,extra,T*(4 if extra=='none' else 8),[[l,x,m] for l,x,m in specs]])
# Independent checks of exact size/finite character conditions used in proof.
print(json.dumps({'initial_rows':len(allrows),'max_core':str(M),'threshold':str(threshold),'core_rows':[list(x) for x in rows],'profiles':profiles},separators=(',',':')))
