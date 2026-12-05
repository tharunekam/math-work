"""Branch in the first half of a 90-position interval and price both halves independently.

Under the explicit width-45 cap of 24, a 48-point solution must have at least
24 points in each half. If a dual bounds either half below 24, adding the
opposite 45-window lifts that dual to a certificate for a total below 48.
"""
from collections import Counter, defaultdict
from pathlib import Path
import argparse, json, sys, time
import numpy as np
from scipy.optimize._highspy import _core as H
from scipy.sparse import csc_matrix

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import bench

HALF = 45
LOW = (1 << HALF) - 1
DENOMS = (1, 2, 3, 4, 6, 8, 12, 24, 60, 120, 1024, 10000, 1000000)


def setup_rows():
    original = bench.bounds
    def bank(n, unused):
        return original(n, "verified32") | ({45:24} if n > 45 else {})
    bench.bounds = bank
    try:
        return bench.prepare(90, "45")
    finally:
        bench.bounds = original


class Model:
    def __init__(self, masks, caps):
        self.masks = masks
        self.caps = np.array(caps, dtype=np.int64)
        self.matrix = csc_matrix([[int(m >> i & 1) for i in range(HALF)] for m in masks],dtype=float)
        self.h = H._Highs()
        for k,v in [('output_flag',False),('threads',1),('presolve','off'),('solver','simplex')]:
            self.h.setOptionValue(k,v)
        model = H.HighsLp()
        model.num_col_ = HALF; model.num_row_ = len(masks)
        model.col_cost_ = -np.ones(HALF); model.col_lower_ = np.zeros(HALF)
        model.col_upper_ = np.ones(HALF)
        model.row_lower_ = np.full(len(masks),-H.kHighsInf); model.row_upper_ = self.caps.astype(float)
        a=H.HighsSparseMatrix();a.num_col_=HALF;a.num_row_=len(masks);a.format_=H.MatrixFormat.kColwise
        a.start_,a.index_,a.value_=self.matrix.indptr,self.matrix.indices,self.matrix.data
        model.a_matrix_=a; self.h.passModel(model)

    def update_caps(self, caps):
        caps=np.asarray(caps,dtype=np.int64)
        ix=(caps!=self.caps).nonzero()[0].astype(np.int32)
        if len(ix):
            for j in ix:
                self.h.changeRowBounds(int(j), -H.kHighsInf, float(caps[j]))
            self.caps=caps

    def solve(self):
        self.h.run()
        status=self.h.getModelStatus()
        if status==H.HighsModelStatus.kInfeasible:return None
        assert status==H.HighsModelStatus.kOptimal,status
        z=self.h.getSolution()
        return -self.h.getObjectiveValue(), np.array(z.col_value), -np.array(z.row_dual)


class Halves:
    def __init__(self,limit,timeout):
        self.rows=setup_rows();self.limit=limit;self.end=time.monotonic()+timeout
        self.stats=Counter();self.witnesses=[]
        self.left_full=next(ix for ix,(m,*_) in enumerate(self.rows) if m==LOW)
        self.right_full=next(ix for ix,(m,*_) in enumerate(self.rows) if m==LOW<<HALF)
        self.left_ids=[ix for ix,(m,*_) in enumerate(self.rows) if m&~LOW==0 and ix!=self.left_full]
        self.left=Model([self.rows[ix][0] for ix in self.left_ids],
                        [self.rows[ix][1]-self.rows[ix][2] for ix in self.left_ids])
        pools=defaultdict(list)
        for ix,(m,w,q,_,_) in enumerate(self.rows):
            if m>>HALF and ix!=self.right_full:pools[m>>HALF].append((w-q,m&LOW,ix))
        self.pools=list(pools.values())
        self.right=Model(list(pools),[min(cap for cap,_,_ in group) for group in self.pools])
        self.upper=np.array([w-q for _,w,q,_,_ in self.rows],dtype=np.int64)
        self.best=(0,0)
        self.outcome={}

    def price_leaf(self,model,dual,ids,full,yes,no):
        for den in DENOMS:
            ints=np.rint(dual*den).astype(np.int64)
            active=ints.nonzero()[0]
            priced=Counter({ids[j]:int(ints[j]) for j in active})
            priced[full]+=den
            coeff=[0]*90
            cost=0
            for ix,price in priced.items():
                mask,w,q,a,d=self.rows[ix];cost+=price*(w-q)
                for x in range(a,a+w*d,d):coeff[x]+=price
            cost+=sum(max(0,den-v) for i,v in enumerate(coeff) if not no>>i&1)
            cost-=sum(max(0,v-den) for i,v in enumerate(coeff) if yes>>i&1)
            if cost < 48*den:return ('l',den,sorted(priced.items()))
        raise ValueError('Unable to certify a strict LP leaf')

    def right_state(self,yes):
        winners=[min((cap-(yes&left).bit_count(),ix) for cap,left,ix in group) for group in self.pools]
        caps,ids=zip(*winners);self.right.update_caps(caps)
        return ids

    def visit(self,yes,no):
        self.stats['nodes']+=1
        if self.stats['nodes']>self.limit or time.monotonic()>self.end:raise TimeoutError
        xx=self.left.solve()
        if xx is None:
            for ix in self.left_ids:
                if (yes&self.rows[ix][0]).bit_count()>self.upper[ix]:return ('c',ix)
            raise ValueError('infeasible left LP without direct conflict')
        lv,lx,lp=xx
        if lv<24-1.e-7:
            self.stats['left-leaves']+=1
            return self.price_leaf(self.left,lp,self.left_ids,self.right_full,yes,no)
        ids=self.right_state(yes)
        yy=self.right.solve()
        if yy is None:
            for ix in ids:
                if (yes&self.rows[ix][0]).bit_count()>self.upper[ix]:return ('c',ix)
            raise ValueError('infeasible right LP without direct conflict')
        rv,rx,rp=yy
        if rv<24-1.e-7:
            self.stats['right-leaves']+=1
            return self.price_leaf(self.right,rp,ids,self.left_full,yes,no)
        if yes|no==LOW:
            self.stats['residual-right']+=1;self.witnesses.append((yes,float(rv)))
            # This is an unfinished branch that requires a right-side split.
            return ('open',yes)
        lc=np.asarray(self.left.matrix.T@lp)
        gains=np.zeros(HALF)
        for j in np.flatnonzero(rp>1.e-8):
            mask=self.rows[ids[j]][0]&LOW
            while mask:
                bit=mask&-mask;gains[bit.bit_length()-1]+=rp[j];mask-=bit
        available=[i for i in range(HALF) if not (yes|no)>>i&1]
        # One direction tightens the local packing LP. The other direction
        # tightens crossing windows whose left-hand terms become selected.
        def score(i):
            off=max(0.,1-lc[i]);on=max(0.,lc[i]-1)+gains[i]
            forced=(off>lv-24+1.e-7) or (on>max(rv-24,lv-24)+1.e-7)
            frac=min(lx[i],1-lx[i])
            return (forced, min(off+.07,on+.07)+.1*(off+on)+.25*frac+.0006*i)
        i=max(available,key=score);bit=1<<i
        basis=self.left.h.getBasis()
        self.left.h.changeColBounds(i,1.,1.)
        ax=self.visit(yes|bit,no)
        self.left.h.changeColBounds(i,0.,0.);self.left.h.setBasis(basis)
        bx=self.visit(yes,no|bit)
        self.left.h.changeColBounds(i,0.,1.)
        return ('s',i,ax,bx)


if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--limit',type=int,default=10000);p.add_argument('--seconds',type=float,default=180)
    a=p.parse_args(); start=time.monotonic();solver=Halves(a.limit,a.seconds)
    try:tree=solver.visit(0,0);finished=True
    except TimeoutError:tree=None;finished=False
    complete=finished and not solver.witnesses
    info={'scope':'Conditional on width 45 having upper bound 24, and the approved shorter bank.',
          'complete':complete,'traversed':finished,'stats':dict(solver.stats),'unresolved_full_left_patterns':solver.witnesses,
          'elapsed':round(time.monotonic()-start,3)}
    print(json.dumps(info)[:1200],flush=True);here=Path(__file__).parent
    (here/'half-report.json').write_text(json.dumps(info,indent=2)+'\n')
    if tree is not None:(here/'half-tree.json').write_text(json.dumps(tree,separators=(',',':')))
