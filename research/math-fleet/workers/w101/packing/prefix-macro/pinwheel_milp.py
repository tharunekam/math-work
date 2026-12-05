"""Feasibility model for the 176 complement of a confirmed 126-square.

Rotations and relative disjunctions encode non-overlap. Every feasible incumbent
is reconstructed and checked as a cell tiling outside the optimizer.
"""
import itertools, json
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import coo_array

def solve(side, labels, seconds):
    lo, hi, integers, costs = [], [], [], []
    rows, cols, values, lower, upper = [], [], [], [], []
    def var(low, high, integral, cost=0):
        idx = len(lo)
        lo.append(low); hi.append(high); integers.append(integral); costs.append(cost)
        return idx
    def row(pairs, low, high):
        idx = len(lower)
        for v,c in pairs:
            rows.append(idx); cols.append(v); values.append(c)
        lower.append(low); upper.append(high)
    def gated_eq(binary,terms,constant):
        # The two expressions being compared are board coordinates/edges.
        row([*terms,(binary,side)], -np.inf,side+constant)
        row([*terms,(binary,-side)], constant-side,np.inf)
    n=len(labels)
    x=[var(0,side-k,True) for k in labels]
    y=[var(0,side-k,True) for k in labels]
    rot=[var(0,1,True) for k in labels]
    for i,k in enumerate(labels):
        row([(x[i],1),(rot[i],1)],-np.inf,side-k)
        row([(y[i],1),(rot[i],-1)],-np.inf,side-k-1)
    for i,j in itertools.combinations(range(n),2):
        d=[var(0,1,True) for _ in range(4)]
        row([(v,1) for v in d],1,1)
        for a,b,v in ((i,j,d[0]),(j,i,d[1])):
            row([(x[a],1),(rot[a],1),(x[b],-1),(v,side)],-np.inf,side-labels[a])
        for a,b,v in ((i,j,d[2]),(j,i,d[3])):
            row([(y[a],1),(rot[a],-1),(y[b],-1),(v,side)],-np.inf,side-labels[a]-1)
    # Transpose and reflect the board so the isolated smallest has this orientation
    # and its center is in the lower-left quadrant. Both cyclic orders remain.
    assert labels[1]>labels[0]+1
    hi[rot[0]]=0
    lo[x[0]]=lo[y[0]]=labels[1]
    hi[x[0]]=(side-labels[0])//2
    hi[y[0]]=(side-labels[0]-1)//2
    orient=var(0,1,True)
    by_label=[[] for _ in labels]
    for direction in (0,1):
        for face in range(4):
            selectors=[]
            for j,k in enumerate(labels[1:],1):
                b=var(0,1,True)
                selectors.append(b);by_label[j].append(b)
                # Equality of board-edge coordinates determined by the pinwheel.
                dx=[(x[j],1),(x[0],-1)]
                dy=[(y[j],1),(y[0],-1)]
                dx0=dy0=0
                if face==0:                 # below
                    dy.append((rot[j],-1));dy0=-k-1
                    if direction: dx.append((rot[j],1));dx0=labels[0]-k
                elif face==1:               # right
                    dx0=labels[0]
                    if direction:dy.append((rot[j],-1));dy0=labels[0]-k
                elif face==2:               # above
                    dy0=labels[0]+1
                    if not direction:dx.append((rot[j],1));dx0=labels[0]-k
                else:                       # left
                    dx.append((rot[j],1));dx0=-k
                    if not direction:dy.append((rot[j],-1));dy0=labels[0]-k
                gated_eq(b,dx,dx0);gated_eq(b,dy,dy0)
            rhs = direction==0
            row([(b,1) for b in selectors]+[(orient,1 if rhs else -1)],int(rhs),int(rhs))
    for group in by_label[1:]:
        row([(b,1) for b in group],-np.inf,1)
    A=coo_array((values,(rows,cols)),shape=(len(lower),len(lo))).tocsc()
    result=milp(np.asarray(costs,dtype=float),integrality=np.asarray(integers,dtype=np.int32),
        bounds=Bounds(lo,hi),constraints=LinearConstraint(A,lower,upper),
        options={'time_limit':seconds,'mip_rel_gap':0.0})
    witness=None
    if result.x is not None:
        coords=np.rint(result.x).astype(int)
        witness=[]
        occupied=set()
        for i,k in enumerate(labels):
            px,py=coords[x[i]],coords[y[i]]
            w,h=k+coords[rot[i]],k+1-coords[rot[i]]
            assert 0<=px and px+w<=side and 0<=py and py+h<=side
            for a in range(px,px+w):
                for b in range(py,py+h):
                    assert (a,b) not in occupied
                    occupied.add((a,b))
            witness.append(list(map(int,(k,px,py,w,h))))
        assert len(occupied)==side*side
    return {'status':int(result.status),'message':str(result.message),'witness':witness,
            'variables':len(lo),'constraints':len(lower)}
if __name__=='__main__':
    labels=[k for k in range(1,52) if not (0x485830303ebfb >> (k-1)) & 1]
    print(json.dumps(solve(176,labels,150)))
