"""Produce exact rational bounds for every dense 39-site prefix of a physical 78-site interval."""
import gzip
import hashlib
import json
from pathlib import Path
import sys
from collections import Counter
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'affine'))
import parity_duals as dual
from functools import lru_cache

@lru_cache(None)
def windows(parity):
    assert not parity
    bank=[]
    for w,c in dual.BANK.items():
        for d in range(1,77//(w-1)+1):
            for a in range(78-(w-1)*d):
                indices=range(a,a+w*d,d)
                left=sum(1<<i for i in indices if i<39)
                right=sum(1<<(i-39) for i in indices if i>=39)
                bank.append((a,d,w,c,left,right))
    return bank,list(range(39,78))

def solve39(m):
    import numpy as np
    from scipy.sparse import csr_matrix
    from scipy.optimize import linprog
    bank,moving=windows(False)
    best={}
    for a,d,w,c,f,v in bank:
        cap=c-(f&m).bit_count()
        if cap<v.bit_count() and (v not in best or cap<best[v][0]):
            best[v]=(cap,(a,d,w,c))
    verts=sorted(best);rhs=np.array([best[v][0] for v in verts])
    A=csr_matrix([[v>>i&1 for i in range(39)] for v in verts],dtype=float)
    def visit(yes,no):
        for v in verts:
            if (v&yes).bit_count()>best[v][0]:return ['l',0,[(*best[v][1],1)]]
        box=[(1,1) if yes>>i&1 else (0,0) if no>>i&1 else (0,1) for i in range(39)]
        res=linprog(-np.ones(39),A_ub=A,b_ub=rhs,bounds=box,method='highs',options={'threads':1})
        assert res.success
        if -res.fun<20-1e-7:
            for den in (1,2,3,4,5,6,8,12,16,24,60,120,1024,1000000):
                w=np.rint(-res.ineqlin.marginals*den).astype(np.int64)
                c=(A.T@w).astype(np.int64)
                val=int(w@rhs)+sum(max(0,den-int(c[i])) for i in range(39) if not no>>i&1)-sum(max(0,int(c[i])-den) for i in range(39) if yes>>i&1)
                if val<20*den:return ['l',den,[(*best[verts[j]][1],int(w[j])) for j in np.flatnonzero(w)]]
            raise ArithmeticError('no integral dual')
        candidates=[i for i,x in enumerate(res.x) if 1e-7<x<1-1e-7]
        assert candidates
        j=min(candidates,key=lambda i:abs(res.x[i]-.5))
        return ['s',39+j,visit(yes|(1<<j),no),visit(yes,no|(1<<j))]
    return visit(0,0)

def replay(m,tree):
    def check(t,y,n):
        if t[0]=='s':
            _,j,on,off=t
            assert 39<=j<78 and not (y|n)>>j&1
            return check(on,y|(1<<j),n)+check(off,y,n|(1<<j))
        _,d,entries=t
        c=[0]*78;cost=0
        for a,step,w,cap,v in entries:
            assert dual.BANK[w]==cap and v>0 and a>=0 and step>0 and a+(w-1)*step<78
            for i in range(a,a+w*step,step):c[i]+=v
            cost+=v*cap
        assert cost+sum(max(0,d-v) for i,v in enumerate(c) if not n>>i&1)<41*d+sum(max(0,v-d) for i,v in enumerate(c) if y>>i&1)
        return 1
    return check(tree,m,((1<<39)-1)^m)

if __name__=='__main__':
    masks=json.loads((HERE/'words39.json').read_bytes())
    p=HERE/'physical39.jsonl.gz';leaves=0
    with p.open('wb') as raw,gzip.GzipFile(filename='',fileobj=raw,mode='wb',mtime=0) as target:
        for m in masks:
            t=solve39(m);leaves+=replay(m,t)
            target.write((json.dumps([m,t],separators=(',',':'))+'\n').encode())
    with gzip.open(p,'rt') as check:
        seen=[]
        for line in check:
            m,t=json.loads(line);replay(m,t);seen.append(m)
        assert seen==masks
    print(len(masks),leaves,hashlib.sha256(p.read_bytes()).hexdigest(),p.stat().st_size)
