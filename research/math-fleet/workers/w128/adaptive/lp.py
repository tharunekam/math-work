from bench import prepare, bounds
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
import numpy as np
import argparse, json, time, warnings
warnings.filterwarnings('ignore',message='Unrecognized options',category=Warning)

class Search:
    def __init__(self,n,b,bank):
        self.n=n;self.b=b;self.rows=prepare(n,bank)
        self.A=csr_matrix([[int(bool(mask>>j&1)) for j in range(n)] for mask,*_ in self.rows],dtype=float)
        self.caps=np.asarray([w-q for _,w,q,_,_ in self.rows],dtype=float)
        self.goal=-np.ones(n);self.nodes=0;self.leaves=0;self.minmax=[0,n]
    def scan(self,yes,no):
        box=[(1,1) if yes>>i&1 else (0,0) if no>>i&1 else (0,1) for i in range(self.n)]
        r=linprog(self.goal,A_ub=self.A,b_ub=self.caps,bounds=box,method='highs',options={'threads':1})
        if r.status==2:
            for i,(m,w,q,a,d) in enumerate(self.rows):
                if (m&yes).bit_count()>w-q:return ('c',i),None
            raise ValueError('LP should be feasible with only fixed selections')
        if not r.success: raise ValueError(r.message)
        if -r.fun<self.b+1-1e-7:
            for denom in [1,2,3,4,5,6,8,12,16,24,60,120,1024,10000,1000000]:
                nums=np.rint(-r.ineqlin.marginals*denom).astype(np.int64)
                c=(self.A.T@nums).astype(np.int64)
                rhs=int(nums@self.caps)+sum(max(0,denom-c[j]) for j in range(self.n) if not (no>>j&1))-sum(max(0,c[j]-denom) for j in range(self.n) if yes>>j&1)
                if rhs<(self.b+1)*denom:
                    return ('l',denom,[(i,int(t)) for i,t in enumerate(nums) if t]),None
            raise ValueError(f'rounding failed {-r.fun}')
        return None,r.x
    def visit(self,yes,no,limit):
        self.nodes+=1
        if self.nodes>limit:raise TimeoutError
        ans,x=self.scan(yes,no)
        if ans is not None:self.leaves+=1;return ans
        frac=[i for i in range(self.n) if x[i]>1e-7 and x[i]<1-1e-7]
        if not frac:raise ValueError('integer counterexample')
        i=min(frac,key=lambda i:abs(x[i]-.5))
        return ('s',i,self.visit(yes|1<<i,no,limit),self.visit(yes,no|1<<i,limit))

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('n',type=int);p.add_argument('b',type=int);p.add_argument('--bank',default='prior');p.add_argument('--limit',type=int,default=300);args=p.parse_args()
    start=time.monotonic(); s=Search(args.n,args.b,args.bank)
    if args.limit==0:
        t,x=s.scan(0,0);print('root',args.n,(sum(x) if x is not None else t),flush=True);quit()
    try: t=s.visit(0,0,args.limit);done=True
    except TimeoutError:done=False
    print(json.dumps({'n':args.n,'b':args.b,'bank':args.bank,'complete':done,'nodes':s.nodes,'leaves':s.leaves,'seconds':time.monotonic()-start}),flush=True)
    if done:
        from pathlib import Path
        (Path(__file__).parent/f'lp-{args.n}-{args.bank}.json').write_text(json.dumps(t,separators=(',',':')))
