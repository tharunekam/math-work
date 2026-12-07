import json
import os
import warnings
warnings.filterwarnings('ignore',message='Unrecognized options detected:.*threads')
import random
import sys
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import coo_matrix


def precedence(tiles, seed):
    n = len(tiles)
    rng = random.Random(seed)
    orders = [sorted(range(n), key=lambda i: (2*tiles[i][d+1]+tiles[i][d+3],i)) for d in range(2)]
    ranks = [{v:j for j,v in enumerate(o)} for o in orders]
    edges = [[set() for _ in tiles] for _ in range(2)]
    for i,a in enumerate(tiles):
        for j,b in enumerate(tiles[:i]):
            gaps = [min(a[d+1]+a[d+3]-b[d+1],b[d+1]+b[d+3]-a[d+1]) for d in range(2)]
            d = int(gaps[0]>gaps[1])
            if max(gaps)<=0 and seed and rng.random()<0.27: d=1-d
            if gaps[d]>0: raise ValueError('overlapping seed')
            lo,hi=sorted((i,j),key=ranks[d].__getitem__)
            edges[d][lo].add(hi)
    preds = [[[] for _ in tiles] for _ in range(2)]
    for d in range(2):
        reachable=[0]*n
        for i in reversed(orders[d]):
            for j in sorted(edges[d][i],key=ranks[d].__getitem__):
                if (reachable[i]>>j)&1: continue
                preds[d][j].append(i)
                reachable[i] |= 1<<j | reachable[j]
    return orders,preds


def solve(row, dims, radius, seconds, seed, elastic):
    ts=row['tiles']; labels=[t[0] for t in ts]; n=len(ts)
    orders,pred=precedence(ts,seed)
    pairs=[(i,j) for i in range(n) for j in range(n) if abs(labels[i]-labels[j])<=radius]
    nvar=4*n+len(pairs)+1;extra=nvar-1
    cost=np.zeros(nvar);cost[extra]=1
    lo=np.zeros(nvar);hi=np.ones(nvar);hi[:2*n]=max(dims)+20;hi[2*n:3*n]=max(labels)
    hi[extra]=20 if elastic else 0
    integer=np.zeros(nvar,dtype=np.uint8);integer[3*n:extra]=1
    if not elastic: integer[3*n:4*n]=0
    ri=[];ci=[];coef=[];lower=[];upper=[]
    def add(terms,a=-np.inf,b=np.inf):
        r=len(lower);lower.append(a);upper.append(b)
        for k,v in terms:ri.append(r);ci.append(k);coef.append(v)
    slots=[[] for _ in ts]; column=[[] for _ in ts]
    for z,(i,j) in enumerate(pairs):
        h=4*n+z;slots[i].append((h,j));column[j].append(h)
    for i in range(n):
        add([(h,1) for h,j in slots[i]],1,1)
        add([(h,1) for h in column[i]],1,1)
        add([(2*n+i,1)]+[(h,-labels[j]) for h,j in slots[i]],0,0)
        for d in range(2):
            sign=1 if d==0 else -1
            add([(d*n+i,1),(2*n+i,1),(3*n+i,sign),(extra,-1)],b=dims[d]-d)
            for u in pred[d][i]:
                add([(d*n+u,1),(2*n+u,1),(3*n+u,sign),(d*n+i,-1)],b=-d)
    mat=coo_matrix((coef,(ri,ci)),shape=(len(lower),nvar)).tocsc()
    opt=milp(cost,integrality=integer,bounds=Bounds(lo,hi),constraints=LinearConstraint(mat,lower,upper),
             options={'time_limit':seconds,'mip_rel_gap':0,'presolve':True,'threads':1})
    out={'status':int(opt.status),'message':opt.message,'seed':seed,'radius':radius,'elastic':elastic,
         'nodes':getattr(opt,'mip_node_count',None),'bound':getattr(opt,'mip_dual_bound',None),
         'rows':len(lower),'variables':nvar}
    if opt.x is None:return out
    new=[round(k) for k in opt.x[2*n:3*n]];rot=[round(q) for q in opt.x[3*n:4*n]]
    if sorted(new)!=sorted(labels):raise ValueError('inventory mismatch')
    ends=[[0]*n for _ in range(2)];orig=[[0]*n for _ in range(2)]
    for d in range(2):
        for i in orders[d]:
            orig[d][i]=max((ends[d][j] for j in pred[d][i]),default=0)
            ends[d][i]=orig[d][i]+new[i]+(rot[i] if d==0 else 1-rot[i])
    wh=[max(v) for v in ends]
    board=[[k,orig[0][i],orig[1][i],k+rot[i],k+1-rot[i]] for i,k in enumerate(new)]
    for i,(k,x,y,w,h) in enumerate(board):
        for _,a,b,c,e in board[:i]:
            if x<a+c and a<x+w and y<b+e and b<y+h:raise ValueError('overlap')
    out.update(extents=wh,tiles=board,objective=opt.fun)
    return out


if __name__=='__main__':
    data=json.load(open(sys.argv[1]));target=data['dimensions']
    for s in data['cases']:
        i,radius,seconds,seed,elastic=s
        out=solve(data['boards'][i],target,radius,seconds,seed,elastic)
        print(json.dumps({'owner':i,**out}),flush=True)
