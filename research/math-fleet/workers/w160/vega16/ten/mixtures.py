"""Discover rational mixtures and replay each accepted ten-vertex interpolation inequality over integers."""
from fractions import Fraction
from itertools import combinations
from math import lcm
import errno,json,sys,time
import numpy as np
from scipy.optimize import linprog
from endpoint import P,H,D,cost
CELLS=json.loads((P/'triangulation.json').read_text())['simplices']
PAIRS=list(combinations(range(10),2))
def mix(cell_id,budget=50,seed=0):
    ids=CELLS[cell_id];rng=np.random.default_rng(seed)
    arrays={(i,j):cost(ids[i],ids[j]) for i,j in PAIRS}
    arrays.update({(j,i):v.T for (i,j),v in list(arrays.items())})
    prices=np.full(len(PAIRS),1/len(PAIRS));columns={};warm=None
    for it in range(budget):
        trial=prices if it%5 else .9*prices+.1*rng.dirichlet(np.full(len(PAIRS),.25))
        val=np.zeros((10,10))
        for z,(i,j) in zip(trial,PAIRS):val[i,j]=val[j,i]=z
        for run in range(4):
            p=warm.copy() if run==0 and warm is not None else [rng.integers(len(H[k])) for k in ids]
            for _ in range(12):
                changed=False
                for i in rng.permutation(10):
                    a=sum(val[i,j]*arrays[i,j][:,p[j]] for j in range(10) if j!=i)
                    b=np.flatnonzero(a<=a.min()+1e-8)
                    y=p[i] if p[i] in b else int(rng.choice(b))
                    changed |= p[i]!=y;p[i]=y
                if not changed:break
            v=tuple(int(arrays[i,j][p[i],p[j]]) for i,j in PAIRS)
            columns[v]=list(map(int,p))
            if run==0:warm=p
        A=np.asarray(list(columns)).T;k=A.shape[1]
        lp=linprog(np.r_[np.zeros(k),1.],A_ub=np.c_[A,-np.ones(len(PAIRS))],b_ub=np.zeros(len(PAIRS)),
            A_eq=[np.r_[np.ones(k),0]],b_eq=[1.],bounds=(0,None))
        if not lp.success:raise RuntimeError(lp.message)
        prices=-lp.ineqlin.marginals
        if 25*lp.fun>D*D+1e-6:continue
        active=np.flatnonzero(lp.x[:-1]>1e-9)
        probs=[Fraction(float(p)).limit_denominator(1000000) for p in lp.x[active]]
        def valid():
            return sum(probs)==1 and min(probs)>0 and all(
                25*sum(int(z)*p for z,p in zip(row,probs))<=D*D for row in A[:,active])
        if not valid():continue
        den=lcm(*(p.denominator for p in probs))
        ps=list(columns.values())
        answer=[[int(p*den),ps[k]] for p,k in zip(probs,active)]
        replay(cell_id,answer)
        return answer
    return None
def replay(sid,packet):
    ids=CELLS[sid];total=sum(p for p,sel in packet)
    assert all(type(p) is int and p>0 and len(sel)==len(ids)==10 and
        all(type(k) is int and 0<=k<len(H[v]) for k,v in zip(sel,ids)) for p,sel in packet)
    for i in range(10):
        for j in range(i,10):
            assert 25*sum(p*int(cost(ids[i],ids[j])[sel[i],sel[j]]) for p,sel in packet)<=D*D*total
def run(start,stop,budget):
    out=P/f'mixed-{start}-{stop}.json'
    records=json.loads(out.read_text()) if out.exists() else {}
    for j in range(start,stop):
        if str(j) not in records:
            r=mix(j,budget,397*j+11)
            records[str(j)]=r
            if j % 8 == 0 or j + 1 == stop:
                while True:
                    try:
                        out.with_suffix('.tmp').write_text(json.dumps(records,separators=(',',':'))+'\n')
                        out.with_suffix('.tmp').replace(out)
                        break
                    except OSError as error:
                        if error.errno != errno.ENOSPC:raise
                        if j + 1 != stop:break
                        time.sleep(5)
        if j%25==0:print(j,sum(r is not None for r in records.values()),flush=True)
    print(len(records),sum(r is not None for r in records.values()),flush=True)
if __name__=='__main__':run(*map(int,sys.argv[1:]))
