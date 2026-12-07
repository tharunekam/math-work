from balance import *
def residual_model(patches,n,cap,excluded,seconds):
    keys=list(patches)
    # Build a fixed prefix and leave one square inventory to the geometric checker.
    total=n*(n+1)*(n+2)//3
    sides=list(range(16,min(256,isqrt(total-256))+1,2))
    recipe_end=len(keys)
    choice_start=recipe_end+n
    total_vars=choice_start+len(sides)
    rr=[];cc=[];vv=[]
    for col,(parent,side,labs) in enumerate(keys):
        tally=Counter(labs)
        if parent:tally[parent]-=1
        for k,x in tally.items():
            rr.append(k-1);cc.append(col);vv.append(x)
        if not parent:rr.append(cap);cc.append(col);vv.append(1)
    for i in range(n):
        col=recipe_end+i;k=i+1
        rr.extend((i,cap+2,cap+3+i));cc.extend((col,col,col));vv.extend((1,k*(k+1),1))
    for j,side in enumerate(sides):
        col=choice_start+j
        rr.extend((cap+1,cap+2));cc.extend((col,col));vv.extend((1,-side*side))
        for k in range(1,min(n+1,side)):
            rr.append(cap+2+k);cc.append(col);vv.append(-1)
    lb=np.r_[np.ones(n),np.zeros(cap-n),1,1,0,np.full(n,-np.inf)]
    ub=np.r_[np.ones(n),np.zeros(cap-n),np.inf,1,0,np.zeros(n)]
    for previous in excluded:
        # Disallow precisely this complement. The side is already fixed by its area.
        row=len(lb)
        negative=0
        for k in range(1,n+1):
            value=-1 if k in previous else 1
            rr.append(row);cc.append(recipe_end+k-1);vv.append(value)
            negative+=int(k in previous)
        lb=np.r_[lb,1-negative];ub=np.r_[ub,np.inf]
    A=coo_matrix((vv,(rr,cc)),shape=(len(lb),total_vars)).tocsc()
    max_use=np.r_[[total//(s*(s+bool(parent))) for parent,s,_ in keys],np.ones(n+len(sides))]
    cost=np.r_[np.zeros(recipe_end),np.ones(n),np.zeros(len(sides))]
    result=milp(cost,integrality=np.ones(total_vars),bounds=Bounds(np.zeros(total_vars),max_use),
                constraints=LinearConstraint(A,lb,ub),options={'time_limit':seconds,'mip_rel_gap':0.20})
    out={'n':n,'status':int(result.status),'solver':str(result.message)}
    if result.x is None:return out
    x=np.rint(result.x).astype(int);d=A@x
    if not (np.all(x>=0) and np.all(d>=lb) and np.all(d<=ub)):return out
    leftover=[k for k in range(1,n+1) if x[recipe_end+k-1]]
    side=sides[np.flatnonzero(x[choice_start:])[0]]
    # Integer-safe correspondence: add a virtual square containing exactly the
    # residual labels only after the geometric solver confirms it is tileable.
    out.update(leftover=leftover,side=side,recipes=[(j,int(q)) for j,q in enumerate(x[:recipe_end]) if q])
    return out

def hunt(patches,solver,n,cap,count,seconds):
    excluded=[]
    for trial in range(count):
        result=residual_model(patches,n,cap,excluded,seconds)
        if 'leftover' not in result:
            print(json.dumps(result),flush=True);break
        residual=result['leftover'];side=result['side']
        if len(residual)>63:
            result['packing']='UNSUPPORTED'
        else:
            log=subprocess.check_output([solver,str(side),'1500000',*map(str,residual)],text=True).splitlines()
            result['packing']=log[0]
            if log[0].startswith('WITNESS'):
                g=[tuple(map(int,row.split())) for row in log[1:]]
                check_box(side,side,g)
                key=(0,side,tuple(residual))
                keys=list(patches)
                counts=[0]*len(keys)
                for i,q in result['recipes']:counts[i]=q
                if key in patches:counts[keys.index(key)]+=1
                else:keys.append(key);counts.append(1)
                sources=dict(patches);sources[key]=g
                result['witness']=expand(keys,sources,counts,n)
        print(json.dumps(result),flush=True)
        if 'witness' in result:break
        excluded.append(set(residual))

if __name__=='__main__':
    args=argparse.ArgumentParser()
    args.add_argument('solver');args.add_argument('n',type=int);args.add_argument('--cap',type=int,default=96)
    args.add_argument('--count',type=int,default=2);args.add_argument('--seconds',type=int,default=12)
    opt=args.parse_args()
    if not 1<=opt.n<=opt.cap:raise ValueError('Prefix exceeds template bound')
    hunt(build_pool(opt.solver,opt.cap,load_catalog()),opt.solver,opt.n,opt.cap,opt.count,opt.seconds)
