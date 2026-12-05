import itertools,numpy as np,scipy.optimize as opt, fractions,math, base64,json,zlib,collections
t=list(itertools.combinations(range(7),3)); qs=list(itertools.combinations(range(7),4))
A=np.array([[int(set(e)<=set(s)) for e in t] for s in qs]); K=35
rows=[[-1]+list(map(int,r)) for r in A]
for sign in (1,-1):
 for i in range(K):
  rows.append([0 if sign==1 else 1]+[sign*int(i==j) for j in range(K)])
rows.append([11]+[-1]*K)
out=[];hist=collections.Counter()
def rec(bounds,path,ctx):
 r=opt.linprog(np.ones(K),A_ub=-A,b_ub=-np.ones(K),bounds=bounds,method='highs-ds')
 assert r.success
 if r.fun>11.0001:
  ws=[fractions.Fraction(float(-z)).limit_denominator(20000) for z in r.ineqlin.marginals]
  D=math.lcm(*(z.denominator for z in ws))
  m={};off=len(path)
  def put(idx,k):m[idx]=m.get(idx,0)+k
  for i,w in enumerate(ws):
   if w:put(off+i,int(w*D))
  put(off+105,D)
  for i in range(K):
   a=sum(int(D*w) for j,w in enumerate(ws) if A[j,i]); l,u=bounds[i]
   if a>D:
    idx=path.index((i,0)) if u==0 else off+70+i
    put(idx,a-D)
   if a<D:
    idx=path.index((i,1)) if l==1 else off+35+i
    put(idx,D-a)
  cs=[sum(ctx[i][j]*w for i,w in m.items()) for j in range(K+1)]
  assert all(w>0 for w in m.values()) and cs[0]<0 and not any(cs[1:])
  node=len(out);out.append(['l',sorted(m.items())]);hist['leaf']+=1
  return node
 j=max((min(x,1-x),j) for j,x in enumerate(r.x))[1]
 assert bounds[j][0]!=bounds[j][1]
 kids=[]
 for v in (0,1):
  b=bounds.copy();b[j]=(v,v)
  row=[-v]+[(2*v-1)*int(i==j) for i in range(K)]
  kids.append(rec(b,[(j,v)]+path,[row]+ctx))
 node=len(out);out.append(['s',j,*kids]);hist['split']+=1
 return node
root=rec([(0,1)]*K,[],rows)
print(json.dumps(dict(stats=hist,root=root,data=base64.b64encode(zlib.compress(json.dumps(out,separators=(',',':')).encode())).decode())))
