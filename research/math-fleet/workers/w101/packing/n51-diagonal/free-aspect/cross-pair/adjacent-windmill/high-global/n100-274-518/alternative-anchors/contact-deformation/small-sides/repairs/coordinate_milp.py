"""Feasibility of a square packing in a coordinate neighborhood of an actual layout."""
import argparse,json,math,pathlib,time
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import csc_matrix

def solve(rows,side,radius,seconds):
    n=len(rows)
    lower=[];upper=[];integrality=[]
    starts=[((r[1],r[2]),r[0]) for r in rows]
    for axis in range(2):
        for center,k in starts:
            lo=max(0,min(side-k,center[axis])-radius)
            hi=min(side-k,center[axis]+radius)
            lower.append(lo);upper.append(hi);integrality.append(0)
    for _ in rows:
        lower.append(0);upper.append(1);integrality.append(1)
    expressions=[];rhs=[]
    def constraint(coeff,b):
        expressions.append(coeff);rhs.append(b)
    for i,(k,*_) in enumerate(rows):
        constraint({i:1,2*n+i:1},side-k)
        constraint({n+i:1,2*n+i:-1},side-k-1)
    forced=choices=0
    for i in range(n):
        for j in range(i):
            modes=[]
            for axis in range(2):
                for left,right in [(i,j),(j,i)]:
                    k=rows[left][0]
                    if lower[axis*n+left]+k>upper[axis*n+right]:
                        continue
                    a={axis*n+left:1,axis*n+right:-1,2*n+left:1 if axis==0 else -1}
                    modes.append((a,-k-axis))
            if any(sum((upper[z] if c>0 else lower[z])*c for z,c in a.items())<=b for a,b in modes):
                continue
            if not modes:
                return {'status':'infeasible from bounds','witness':None}
            if len(modes)==1:
                forced+=1;constraint(*modes[0]);continue
            flags=[]
            for a,b in modes:
                t=len(lower);lower.append(0);upper.append(1);integrality.append(1);flags.append(t)
                big_m=sum((upper[z] if c>0 else lower[z])*c for z,c in a.items())-b
                a[t]=big_m;constraint(a,b+big_m)
            choices+=len(modes);constraint({t:-1 for t in flags},-1)
    rr=[];cc=[];vv=[]
    for i,row in enumerate(expressions):
        for j,value in row.items():
            rr.append(i);cc.append(j);vv.append(value)
    A=csc_matrix((vv,(rr,cc)),shape=(len(rhs),len(lower)))
    start=time.monotonic()
    ans=milp(np.zeros(len(lower)),integrality=np.array(integrality),bounds=Bounds(lower,upper),constraints=LinearConstraint(A,-np.inf,np.array(rhs)),options={'time_limit':seconds,'mip_rel_gap':0})
    res={'status':ans.message,'statusCode':int(ans.status),'seconds':time.monotonic()-start,'forcedPairs':forced,'choiceVariables':choices,'constraints':len(rhs),'witness':None}
    if ans.x is None:return res
    flags=ans.x;rot=np.rint(flags[n*2:n*3]).astype(int)
    # Independent exact cell validation rejects any rounding error.
    poses=[]
    for i,(k,*_) in enumerate(rows):
        x=round(flags[i]);y=round(flags[n+i]);w=int(k+rot[i]);h=int(k+1-rot[i]);poses.append([k,x,y,w,h])
    validate(poses,side)
    res['witness']=poses;return res

def validate(tiles,side):
    labels=set();cells=bytearray(side*side)
    for k,x,y,w,h in tiles:
        assert k not in labels and min(w,h)==k and max(w,h)==k+1 and x>=0 and y>=0 and x+w<=side and y+h<=side
        labels.add(k)
        for j in range(y,y+h):
            start=j*side+x
            assert not any(cells[start:start+w]);cells[start:start+w]=bytes([1])*w
    return len(labels),sum(cells)

if __name__=='__main__':
    arg=argparse.ArgumentParser();arg.add_argument('seed',type=pathlib.Path);arg.add_argument('--side',type=int,default=470);arg.add_argument('--radius',type=int,required=True);arg.add_argument('--time',type=float,default=30);arg.add_argument('--output',type=pathlib.Path,required=True)
    a=arg.parse_args();doc=json.loads(a.seed.read_bytes());r=solve(doc['tiles'],a.side,a.radius,a.time);r['sourceFile']=str(a.seed);r['radius']=a.radius;a.output.write_text(json.dumps(r,separators=(',',':'))+'\n');print(r['status'],r.get('forcedPairs'),r.get('choiceVariables'),len(r['witness'] or []),flush=True)
