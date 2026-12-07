"""Find an exact nonnegative lottery of physical half policies across all vertices."""
import os
os.environ['OPENBLAS_NUM_THREADS']='1'
os.environ['OMP_NUM_THREADS']='1'
import json,sys,time
from pathlib import Path
import numpy as np
from scipy.optimize import linprog

def policies(A,v):
    num=np.array(v['num'],int)
    I=np.flatnonzero(num)
    n=len(I)
    S=np.arange(2**n,dtype=np.int32)
    bits=((S[:,None]>>np.arange(n))&1).astype(np.int8)
    full=bits*(2*num[I])
    residual=v['den']-full.sum(1)
    out=[]
    def extend(f):
        y=np.zeros((len(f),len(num)),np.int16);y[:,I]=f;out.append(y)
    extend(full[residual==0])
    for j in range(n):
        good=(bits[:,j]==0)&(residual>0)&(residual<2*num[I[j]])
        f=full[good].copy();f[:,j]=residual[good];extend(f)
    z=np.concatenate(out);norm=z.astype(float)/(2*v['den'])
    e=np.sum(norm*(norm@A),axis=1)*.5
    assert np.all(z.sum(1)==v['den']) and np.all(z>=0) and np.all(z<=2*num)
    return z,norm,e


def solve(source,limit=200):
    h=json.loads(source.read_text());V=h['vertices'];n=len(V);A=np.array(h['A'])
    candidates=[policies(A,v)for v in V];d=np.array([2*v['den'] for v in V])
    ai,aj=np.tril_indices(n);m=len(ai);target=1/50; rng=np.random.default_rng(620213)
    pay=[];cols=[];seen=set(); best=1
    file=source.with_name(source.stem+'-lottery.json')
    def add(col):
        key=tuple(col)
        if key in seen:return
        seen.add(key)
        X=np.stack([candidates[i][1][k] for i,k in enumerate(col)])
        z=(X@A@X.T)*.5
        cols.append(np.array(col,int));pay.append(z[ai,aj])
    def optimize(Q,col,rounds=8):
        col=col.copy()
        X=np.stack([candidates[i][1][k]for i,k in enumerate(col)])
        for step in range(rounds):
            changes=0
            for i in rng.permutation(n):
                y=X[i].copy()
                g=Q[i]@X-Q[i,i]*y
                A0,X0,E0=candidates[i]
                score=X0@(A@g)+Q[i,i]*E0
                k=int(np.argmin(score))
                if score[k]<score[col[i]]-1e-13:
                    col[i]=k;X[i]=X0[k];changes+=1
            if not changes:break
        return col
    def seed():
        # A shared slightly random site price generates a coordinated extreme half.
        price=rng.normal(size=len(A))
        return np.array([np.argmin(x@price + e*rng.uniform(0,100)) for _,x,e in candidates])
    def register(bound,w):
        nonzero=np.flatnonzero(w>1.e-10); scale=10**8
        a=np.rint(w[nonzero]*scale).astype('int64');a[np.argmax(a)]+=scale-a.sum()
        pick=np.flatnonzero(a>0); nonzero=nonzero[pick];a=a[pick]
        num=np.zeros((n,n),dtype='int64')
        items=[]
        for j,mass in zip(nonzero,a):
            Z=np.stack([candidates[k][0][v]for k,v in enumerate(cols[j])]).astype('int64')
            num+=mass*(Z@A@Z.T);items.append(dict(weight=int(mass),twice_physical_units=Z.tolist()))
        # Symmetric ordered numerator Z A Z' represents twice the edge cost in normalized units.
        D=2*scale*d[:,None]*d[None,:]
        good=bool(np.all(50*num<=D))
        p,q=np.unravel_index(np.argmax(num/D),num.shape)
        result=dict(i=h['i'],c=h['c'],p=h['p'],vertices=n,columns=len(pay),target='1/50',weight_sum=scale,certified=good,worst_pair=[int(p),int(q)],upper_num=int(num[p,q]),upper_den=int(D[p,q]),lottery=items)
        file.with_suffix('.tmp').write_text(json.dumps(result,separators=(',',':'))+'\n');file.with_suffix('.tmp').replace(file)
        return good
    init=np.array([np.argmin(e) for _,x,e in candidates]);add(init)
    for _ in range(12):add(seed())
    for it in range(limit):
        P=np.array(pay)
        lp=linprog([0]*len(P)+[1],A_ub=np.column_stack((P.T,-np.ones(m))),b_ub=np.zeros(m),A_eq=[([1]*len(P)+[0])],b_eq=[1],bounds=(0,None),method='highs',options={'dual_feasibility_tolerance':1e-9,'primal_feasibility_tolerance':1e-9})
        assert lp.success
        bound=lp.fun;w=lp.x[:-1]
        if bound<best-1e-7:
            best=bound
            if (it%8==0 or bound<=target or it==limit-1):
                ans=register(bound,w);print(source.stem,it,len(P),bound,ans,flush=True)
                if ans:return True
        mu=-lp.ineqlin.marginals
        Q=np.zeros((n,n));Q[ai,aj]=mu;Q[aj,ai]=mu
        # Off-diagonal mixed cost has factor 1/2, diagonal self cost E.
        Q[ai[ai!=aj],aj[ai!=aj]]*=.5;Q[aj[ai!=aj],ai[ai!=aj]]*=.5
        ind=np.argsort(P@mu)
        old=len(cols)
        starts=[cols[ind[0]],cols[ind[min(len(ind)-1,1)]],seed(),seed()]
        for col in starts:
            add(optimize(Q,col))
        # Smooth a sparse dual slightly to avoid arbitrary choices at uncovered generators.
        Q2=Q+(.03/(n*n))
        for col in [cols[ind[0]],seed()]:add(optimize(Q2,col))
        if len(cols)==old:
            for _ in range(8):add(optimize(Q,seed()))
    register(bound,w);return False

if __name__=='__main__':
    fn=Path(sys.argv[1]);solve(fn,int(sys.argv[2])if len(sys.argv)>2 else 200)
