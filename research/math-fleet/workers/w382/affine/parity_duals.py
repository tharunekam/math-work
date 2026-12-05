"""Find exact rational affine-window certificates on 45 unfixed coordinates."""
from collections import Counter
from functools import lru_cache
from pathlib import Path
import argparse
import json
import warnings

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

warnings.filterwarnings("ignore",message="Unrecognized options")
BANK={4:3,12:8,18:11,24:14}
FULL=(1<<45)-1

@lru_cache(None)
def rows(parity):
    fixed=list(range(0,90,2)) if parity else list(range(45))
    moving=list(range(1,90,2)) if parity else list(range(45,90))
    fm={a:i for i,a in enumerate(fixed)};vm={a:i for i,a in enumerate(moving)}
    bank=[]
    for w,cap in BANK.items():
        for d in range(1,89//(w-1)+1):
            for a in range(90-(w-1)*d):
                pts=range(a,a+w*d,d)
                f=sum(1<<fm[j] for j in pts if j in fm)
                v=sum(1<<vm[j] for j in pts if j in vm)
                bank.append((a,d,w,cap,f,v))
    return bank,moving

def solve(m,parity,goal,node_limit):
    bank,moving=rows(parity);best={}
    for a,d,w,c,f,v in bank:
        cap=c-(f&m).bit_count()
        if cap<v.bit_count() and (v not in best or cap<best[v][0]):
            best[v]=(cap,(a,d,w,c))
    verts=sorted(best);rhs=np.array([best[v][0] for v in verts])
    A=csr_matrix([[v>>i&1 for i in range(45)] for v in verts],dtype=float)
    fixed=m.bit_count();stats=Counter();threshold=goal+1-fixed
    def visit(yes,no):
        stats['nodes']+=1
        if stats['nodes']>node_limit:raise TimeoutError
        for v in verts:
            if (v&yes).bit_count()>best[v][0]:
                stats['conflicts']+=1
                return ['l',0,[(*best[v][1],1)]]
        box=[(1,1) if yes>>i&1 else (0,0) if no>>i&1 else (0,1) for i in range(45)]
        res=linprog(-np.ones(45),A_ub=A,b_ub=rhs,bounds=box,method='highs',options={'threads':1})
        assert res.success,res.message
        if -res.fun<threshold-1e-7:
            for den in (1,2,3,4,5,6,8,12,16,24,60,120,1024,10000,1000000):
                weight=np.rint(-res.ineqlin.marginals*den).astype(np.int64)
                a=(A.T@weight).astype(np.int64)
                val=int(weight@rhs)+sum(max(0,den-a[i]) for i in range(45) if not no>>i&1)-sum(max(0,a[i]-den) for i in range(45) if yes>>i&1)
                if val<threshold*den:
                    stats['leaves']+=1
                    return ['l',den,[(*best[verts[j]][1],int(weight[j])) for j in np.flatnonzero(weight)]]
            raise ArithmeticError('dual rounding failed')
        choices=[i for i,x in enumerate(res.x) if 1e-7<x<1-1e-7]
        if not choices:raise ArithmeticError(('integer counterexample',m,res.x))
        i=min(choices,key=lambda j:abs(res.x[j]-.5));b=1<<i
        return ['s',moving[i],visit(yes|b,no),visit(yes,no|b)]
    return visit(0,0),stats

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('dest',type=Path);ap.add_argument('--adjacent',action='store_true')
    ap.add_argument('--limit',type=int,default=1000);ap.add_argument('--goal',type=int,default=40)
    ap.add_argument('masks',nargs='+',type=int);args=ap.parse_args()
    with args.dest.open('w') as out:
        for m in args.masks:
            try:
                tree,stats=solve(m,not args.adjacent,args.goal,args.limit)
            except TimeoutError:
                print(m,'limit',flush=True);continue
            print(m,dict(stats),flush=True);out.write(json.dumps([m,tree],separators=(',',':'))+'\n');out.flush()
