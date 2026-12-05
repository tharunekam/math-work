import itertools as it,json,math,fractions,collections,scipy.optimize as opt,numpy as np
def generate(data):
 tasks=[]
 for stage in data['stages']:
  n=stage['n']; pair=list(it.combinations(range(n),2)); triple=list(it.combinations(range(n),3)); N=len(pair)
  for b_idx,b in enumerate(stage['bases']):
   root=int(b['mask']); H=[e for i,e in enumerate(triple) if root>>i&1]; links=[a[1] for a in stage['extension_maps'] if a[0]==b_idx]
   C=[[j for j,p in enumerate(pair) if set(p)<=set(e)] for e in H]; lns=[[j for j in range(N) if m>>j&1] for m in links]
   clauses=C+lns; Q=len(clauses);need=stage['on_n_plus_one_edges']-len(H); B=N-need
   rows=[[-1]+[int(i in q) for i in range(N)] for q in clauses]
   for sg in (1,-1):
    for j in range(N):rows.append([0 if sg==1 else 1]+[sg*int(i==j) for i in range(N)])
   rows.append([B]+[-1]*N)
   AA=np.array([r[1:] for r in rows[:Q]]); out=[]
   def rec(bounds,path,ctx):
    r=opt.linprog(np.ones(N),A_ub=-AA,b_ub=-np.ones(Q),bounds=bounds,method='highs-ds')
    if not r.success or r.fun>B+0.001:
     m=collections.Counter();off=len(path)
     if not r.success:
      j=next(j for j,q in enumerate(clauses) if all(bounds[i][1]==0 for i in q))
      m[off+j]=1
      for i in clauses[j]:m[path.index((i,0))]+=1
     else:
      ws=[fractions.Fraction(-float(z)).limit_denominator(20000) for z in r.ineqlin.marginals]
      D=math.lcm(*(z.denominator for z in ws))
      for j,w in enumerate(ws):
       if w:m[off+j]=int(w*D)
      m[off+Q+2*N]=D
      for i in range(N):
       a=sum(int(D*ws[j]) for j in range(Q) if AA[j,i]);l,u=bounds[i]
       if a>D:m[path.index((i,0)) if u==0 else off+Q+N+i]+=a-D
       if a<D:m[path.index((i,1)) if l==1 else off+Q+i]+=D-a
     cs=[sum(ctx[i][j]*k for i,k in m.items()) for j in range(N+1)]
     assert cs[0]<0 and not any(cs[1:]) and m and min(m.values())>0
     v=0
     for i,k in reversed(sorted(m.items())):
      assert 0<=i<256 and 0<k<256
      v=v*65536+k*256+i
     out.append([len(m),str(v)]);return len(out)-1
    _,j=max((min(x,1-x),j) for j,x in enumerate(r.x))
    assert bounds[j][0]!=bounds[j][1]
    kids=[]
    for v in (0,1):
     new=bounds[:];new[j]=v,v
     row=[-v]+[(2*v-1)*int(i==j) for i in range(N)]
     kids.append(rec(new,[(j,v)]+path,[row]+ctx))
    out.append([j,*kids]);return len(out)-1
   rec([(0,1)]*N,[],rows)
   relabel=[{'link':a[1],'target':stage['representatives'][a[2]],'permutation':[int(i) for i in a[3]]} for a in stage['extension_maps'] if a[0]==b_idx]
   tasks.append(dict(n=n,base=str(root),size=N,need=need,budget=B,clauses=C,blockers=lns,maps=relabel,decisions=out))
 return tasks
