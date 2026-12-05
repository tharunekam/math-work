"""Repair a nearly fitting rectangle floorplan by an exact mixed-integer neighborhood model."""
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import coo_matrix


def repair(side, initial, radius, seconds, mobile=()):
    k=[t[0] for t in initial];n=len(k);area=[v*(v+1) for v in k]
    if sum(area)!=side*side: raise ValueError('Inventory area differs from target')
    width=max(x+w for _,x,y,w,h in initial);height=max(y+h for _,x,y,w,h in initial)
    low=[];high=[];integer=[]
    for axis in (1,2):
        size=width if axis==1 else height
        for row in initial:
            v=row[0];mid=round(row[axis]*side/size)
            low.append(0 if v in mobile else max(0,mid-radius))
            high.append(side-v if v in mobile else min(side-v,mid+radius));integer.append(0)
    for _ in k:low.append(0);high.append(1);integer.append(1)
    constraints=[];lbs=[];ubs=[]
    def row(c,a,b):constraints.append(c);lbs.append(a);ubs.append(b)
    for i,v in enumerate(k):
        row({i:1,2*n+i:1},-np.inf,side-v)
        row({n+i:1,2*n+i:-1},-np.inf,side-v-1)
    # Area is constant under all ninety-degree rotations. The exact first
    # moments of a full square are linear in the positions and rotations.
    for axis in (0,1):
        c={}
        for i,v in enumerate(k):
            c[axis*n+i]=2*area[i];c[2*n+i]=area[i]*(1 if axis==0 else -1)
        rhs=side**3-sum(area[i]*(k[i]+axis) for i in range(n))
        row(c,rhs,rhs)
    for i in range(n):
        for j in range(i):
            valid=[];safe=False
            for a in (0,1):
                for u,v in ((i,j),(j,i)):
                    f=a*n+u;t=a*n+v;rot=2*n+u;sgn=1 if a==0 else -1
                    base=k[u]+a
                    if high[f]+k[u]+1<=low[t]:
                        safe=True;break
                    if low[f]+k[u]<=high[t]:
                        relax=max(0,high[f]+k[u]+1-low[t])
                        valid.append(({f:1,t:-1,rot:sgn},-base,relax))
                if safe:break
            if safe:continue
            if not valid:return dict(status='INFEASIBLE_BOUNDS')
            if len(valid)==1:
                c,rhs,_=valid[0];row(c,-np.inf,rhs);continue
            choose={}
            for c,rhs,M in valid:
                col=len(low);low.append(0);high.append(1);integer.append(1)
                choose[col]=1;c[col]=M;row(c,-np.inf,rhs+M)
            row(choose,1,1)
    I=[];J=[];D=[]
    for r,c in enumerate(constraints):
        for j,v in c.items():I.append(r);J.append(j);D.append(v)
    A=coo_matrix((D,(I,J)),shape=(len(lbs),len(low))).tocsc()
    ans=milp(np.zeros(len(low)),integrality=np.array(integer),bounds=Bounds(low,high),
             constraints=LinearConstraint(A,lbs,ubs),options={'time_limit':seconds,'presolve':True})
    out=dict(status=int(ans.status),message=ans.message,variables=len(low),constraints=len(lbs))
    if ans.x is not None:
        g=[]
        for i,v in enumerate(k):
            b=int(round(ans.x[2*n+i]))
            g.append([v,int(np.floor(ans.x[i]+1e-5)),int(np.floor(ans.x[n+i]+1e-5)),v+b,v+1-b])
        from atlas_residual_pairings import interior_check
        if interior_check(side,k,g):out['tiles']=g
        else:out['unchecked_numeric_candidate']=True
    return out
