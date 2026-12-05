"""Exact branching duals for hard suffixes with a completely specified prefix."""
from collections import Counter
import gzip,json,time
from pathlib import Path
import numpy as np
from half_search import Halves, DENOMS
from scipy.optimize._highspy import _core as H
HERE=Path(__file__).resolve().parent

class Conditional:
    def __init__(self):
        self.s=Halves(0,0)
    def run(self,mask,bound,limit=20000):
        s=self.s; ids=s.right_state(mask); r=s.right
        self.nodes=0;self.k=bound+1
        def go(yes,no):
            self.nodes+=1
            if self.nodes>limit:raise TimeoutError
            result=r.solve()
            if result is None:
                for j in range(len(r.masks)):
                    if (r.masks[j]&yes).bit_count()>r.caps[j]:return ['c',int(ids[j])]
                raise ValueError('infeasibility without a violated conditional row')
            v,x,p=result
            if v<self.k-1.e-8:
                for d in DENOMS:
                    coeff=np.rint(p*d).astype(np.int64)
                    col=np.asarray(r.matrix.T@coeff).astype(np.int64)
                    cost=int(r.caps@coeff)
                    cost+=sum(max(0,d-int(c)) for i,c in enumerate(col) if not no>>i&1)
                    cost-=sum(max(0,int(c)-d) for i,c in enumerate(col) if yes>>i&1)
                    if cost<self.k*d:
                        return ['l',d,[[int(ids[j]),int(coeff[j])] for j in np.flatnonzero(coeff)]]
                raise ValueError('unresolved rounding')
            fractional=[(abs(z-.5),i) for i,z in enumerate(x) if 1.e-7<z<1-1.e-7]
            if not fractional:raise ValueError(('extendible',mask,bound,v))
            _,i=min(fractional);bit=1<<i;base=r.h.getBasis()
            r.h.changeColBounds(i,1,1)
            try:on=go(yes|bit,no)
            finally:r.h.changeColBounds(i,0,1)
            r.h.changeColBounds(i,0,0);r.h.setBasis(base)
            try:off=go(yes,no|bit)
            finally:r.h.changeColBounds(i,0,1)
            return ['s',i,on,off]
        return go(0,0)

def verify(node,mask,bound,rows,yes=0,no=0):
    if node[0]=='s':
        _,i,on,off=node;assert 0<=i<45 and not (yes|no)>>i&1
        a=verify(on,mask,bound,rows,yes|1<<i,no)
        a.update(verify(off,mask,bound,rows,yes,no|1<<i));a['splits']+=1
        return a
    d,weights=(0,[[node[1],1]]) if node[0]=='c' else (node[1],node[2])
    assert isinstance(d,int) and d>=0
    coeff=[0]*45;price=0
    for ix,c in weights:
        assert isinstance(ix,int) and 0<=ix<len(rows) and isinstance(c,int) and c>0
        m,w,q,a,step=rows[ix];assert (w,w-q) in [(4,3),(12,8),(18,11),(24,14),(30,18),(32,18),(45,24)]
        price+=c*(w-q-(m&mask).bit_count())
        for i in range(45):
            if (m>>(45+i))&1:coeff[i]+=c
    price+=sum(max(0,d-c) for i,c in enumerate(coeff) if not (no>>i)&1)
    price-=sum(max(0,c-d) for i,c in enumerate(coeff) if (yes>>i)&1)
    assert price<(bound+1)*d
    return Counter(leaves=1,rows=len(weights))

if __name__=='__main__':
    engine=Conditional();total=Counter();n=0;hard=[]
    with gzip.open(HERE/'size23-costs.jsonl.gz','rt') as src, gzip.open(HERE/'size23-refined.jsonl.gz','wt',compresslevel=3) as dst:
        for line in src:
            item=json.loads(line)
            if item['suffix_cap']<=17:continue
            mask=item['mask']
            try:t=engine.run(mask,17)
            except (TimeoutError,ValueError) as e:
                hard.append([mask,str(e)]);continue
            a=verify(t,mask,17,engine.s.rows);total.update(a);n+=1
            dst.write(json.dumps([mask,t],separators=(',',':'))+'\n')
            if n%50==0:dst.flush();print(n,dict(total),flush=True)
    (HERE/'size23-refined.json').write_text(json.dumps({'completed':n,'unresolved':hard,'integer_replay':total},indent=2)+'\n')
    print(n,len(hard),dict(total),flush=True)
