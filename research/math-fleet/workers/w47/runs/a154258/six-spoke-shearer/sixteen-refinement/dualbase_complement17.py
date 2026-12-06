"""Six-spoke pair Shearer + higher-cylinder conditional bound, exact int64."""
from rank_triples import V,R,combinations,prod,Fraction,product
import pair20_refine # mutates the same certified R dictionary
import numpy as np
import json

def run():
 states=((np.arange(1<<15,dtype=np.int64)[None,:]>>np.arange(15,dtype=np.int64)[:,None])&1)
 summary=[];rows=[]
 for parity,E in enumerate(((1,0,1,0,1,1,1,0),(1,0,1,0,0,0,1,0))):
  mins=[Fraction(1)]*43;lim=[None]*43;count=0
  for u in combinations(V,6):
   U=frozenset(u);P=[frozenset(t) for t in combinations(u,2)];H=[frozenset(t) for k in range(3,7) for t in combinations(u,k)]
   D2=[(i,j) for i,j in combinations(range(15),2) if not P[i]&P[j]]
   D3=[(i,j,k) for i,j,k in combinations(range(15),3) if len(P[i]|P[j]|P[k])==6]
   assert len(D2)==45 and len(D3)==15
   active=[q for q,e in zip(V,E) if e and q in U]
   r=np.array([R[s][0] for s in P],dtype=np.int64)[:,None];t=np.array([R[s][1] for s in P],dtype=np.int64)[:,None]
   ca=r+t*states;cb=r+t*(1-states)
   flex=[q for q in active if q in ((7,19,23,29) if parity==0 else (7,13,29))]
   for zeros in combinations(flex,(len(flex)+1)//2):
    rest=[q for q in active if q not in zeros]
    for mask in range(1<<len(rest)):
     if (23 if parity==0 else 13) in rest and (mask>>rest.index(23 if parity==0 else 13))&1:continue
     count+=1; A={q:q for q in u};B=A.copy()
     for i,q in enumerate(rest):(A if (mask>>i)&1 else B)[q]-=1
     a={s:prod(A[q] for q in s) for s in R if s<=U};b={s:prod(B[q] for q in s) for s in R if s<=U};N=a[U]+b[U]
     assert N < 1<<50
     assert sum(sum(R[s])*(a[U]//a[s]) for s in P)<a[U]
     assert sum(sum(R[s])*(b[U]//b[s]) for s in P)<b[U]
     assert all(sum(R[s])<=min(a[s],b[s]) for s in P+H)
     base=np.zeros(states.shape[1],dtype=np.int64)
     for i,s in enumerate(P):base+=ca[i]*(a[U]//a[s])+cb[i]*(b[U]//b[s])
     for i,j in D2:base-=ca[i]*ca[j]*(a[U]//a[P[i]]//a[P[j]])+cb[i]*cb[j]*(b[U]//b[P[i]]//b[P[j]])
     for i,j,k in D3:base+=ca[i]*ca[j]*ca[k]+cb[i]*cb[j]*cb[k]
     # Every induced subfamily on <=4 vertices has sum of event probabilities <1.
     # Hence all complement polynomials positive and the full Shearer polynomial
     # is monotone decreasing in added events, even when it becomes negative.
     for c4 in combinations(u,4):
      W=frozenset(c4)
      for grid in (a,b):
       den=grid[W]
       assert sum(sum(R[s])*(den//grid[s]) for s in P+H if s<=W)<den
     high={}
     for s in H:
      x,y=R[s];p=a[U]//a[s];q=b[U]//b[s]
      pa=np.full(base.shape,p,dtype=np.int64);qb=np.full(base.shape,q,dtype=np.int64)
      for i,t in enumerate(P):
       if not s&t:pa-=ca[i]*(p//a[t]);qb-=cb[i]*(q//b[t])
      assert pa.min()>0 and qb.min()>0
      high[s]=(x*pa+(x+y)*qb,(x+y)*pa+x*qb)
     # Complementary triples have a positive product in the independence
     # polynomial. Optimize the two-event block exactly, including all 4
     # possible allocations, and combine disjoint blocks by max-plus DP.
     dp=np.array([base])
     for s in H:
      h=high[s];one=np.maximum(*h)
      if len(s)==3:
       t=U-s
       if tuple(sorted(s))>tuple(sorted(t)):continue
       k=high[t];one=np.maximum(one,np.maximum(*k))
       x,y=R[s];z,w=R[t]
       both=np.maximum.reduce([h[i]+k[j]-((x+(y if i else 0))*(z+(w if j else 0))+(x+(0 if i else y))*(z+(0 if j else w))) for i,j in product(range(2),repeat=2)])
       n=len(dp);v=np.full((n+2,len(base)),-(1<<60),dtype=np.int64)
       v[:n]=dp;v[1:n+1]=np.maximum(v[1:n+1],dp+one);v[2:]=np.maximum(v[2:],dp+both)
      else:
       n=len(dp);v=np.full((n+1,len(base)),-(1<<60),dtype=np.int64)
       v[:n]=dp;v[1:]=np.maximum(v[1:],dp+one)
      dp=v[:18]
     assert len(dp)==18
     maxes=dp.max(axis=1)
     for k,c in enumerate(maxes):
      v=Fraction(N-int(c),N)
      if v<mins[k]:mins[k]=v;lim[k]=[u,mask]
     rows.append({'parity':parity,'U':u,'zeros':zeros,'mask':mask,'N':N,'maximum_costs':list(map(int,maxes))})
   print('done',parity,u,flush=True)
  summary.append({'parity':parity,'allocations':count,'min_k':max(k for k,v in enumerate(mins) if v>0),'minima':[str(v) for v in mins],'lim':lim})
 return {'summary':summary,'rows':rows}
if __name__=='__main__':
 j=run(); print(json.dumps(j['summary'],indent=2));open('dualbase_complement17_receipt.json','w').write(json.dumps(j,sort_keys=True,separators=(',',':'))+'\n')
