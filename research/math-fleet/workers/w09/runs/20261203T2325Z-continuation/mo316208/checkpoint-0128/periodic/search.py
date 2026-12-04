"""Find a single-orbit periodic rationally cancelling directed path.

Each tile is an exact reciprocal identity at a fixed midpoint. This is a
candidate search, not a nonexistence proof: floating MILP statuses are scoped.
Every successful candidate is independently checked with Fraction arithmetic.
"""
from __future__ import annotations
import argparse, collections, fractions, hashlib, json, math, pathlib, sys, time
import numpy as np
from scipy.optimize import milp, Bounds, LinearConstraint
from scipy.sparse import coo_matrix
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1] / 'template'))
from tiles import tile_library

def build(period, gap_limit, size, paired=False, full_radius=0):
    identities=[t for t in tile_library(gap_limit,size) if len({abs(d)%2 for d in t})==1 and (not paired or t[0]%2==0)]
    if full_radius:
        library=json.loads((pathlib.Path(__file__).resolve().parents[1]/'template'/f'full_r{full_radius}.json').read_text())
        full=[tuple(2*d for d in t) for t in library if len(t)<=period]
        identities=full+([t for t in identities if t[0]%2] if not paired else [])
        assert all(sum((fractions.Fraction(1,d) for d in t),fractions.Fraction())==0 for t in identities)
    candidates=[]
    for twice_center in range(2*period):
        for t in identities:
            if abs(t[0])%2 != twice_center%2:continue
            for orientation in (-1,1):
                es=[((twice_center-orientation*d)//2,(twice_center+orientation*d)//2) for d in t]
                slots=[a%period for a,b in es]+[period+b%period for a,b in es]
                if len(slots)!=len(set(slots)) or any(a%period==b%period for a,b in es):continue
                candidates.append({'edges':es,'slots':slots,'shift':sum(b-a for a,b in es)})
    return identities,candidates

def search(period,gap_limit,size,seconds,seed,out,paired=False,full_radius=0):
    start=time.monotonic(); identities,ts=build(period,gap_limit,size,paired,full_radius)
    def log(**k):
        k.update(period=period,gap_limit=gap_limit,size=size,paired=paired,full_radius=full_radius,seconds=round(time.monotonic()-start,3))
        line=json.dumps(k);print(line,flush=True)
        with open(out/'search.jsonl','a') as f:f.write(line+'\n')
    log(status='built',identities=len(identities),tiles=len(ts))
    if not ts:return
    rows=[]; cols=[]; vals=[]
    for i,t in enumerate(ts):
        for s in t['slots']:rows.append(s);cols.append(i);vals.append(1)
        rows.append(2*period);cols.append(i);vals.append(t['shift'])
    lo=[1.]*(2*period)+[0. if paired else float(period)]; hi=lo.copy(); extra=set()
    # One orbit needs an odd jump. Use order variables to forbid every subtour
    # not containing residue zero, rather than waiting for separate MILP calls.
    oddrow=len(lo);lo.append(float(-period) if paired else 1.);hi.append(float(-period) if paired else math.inf)
    for i,t in enumerate(ts):
        if paired:
            value=sum(b-a for a,b in t['edges'] if a%2==0)
            if value:rows.append(oddrow);cols.append(i);vals.append(value)
        elif any((b-a)%2 for a,b in t['edges']):rows.append(oddrow);cols.append(i);vals.append(1)
    roots={0,1} if paired else {0}
    arc_tiles=collections.defaultdict(list)
    for i,t in enumerate(ts):
        for a,b in t['edges']:
            a%=period;b%=period
            if a not in roots and b not in roots:arc_tiles[a,b].append(i)
    for (a,b),indices in arc_tiles.items():
        j=len(lo);lo.append(1-period);hi.append(math.inf)
        rows.extend([j,j]);cols.extend([len(ts)+b,len(ts)+a]);vals.extend([1,-1])
        for i in indices:rows.append(j);cols.append(i);vals.append(-period)
    objective=np.zeros(len(ts)+period)
    lower=np.zeros(len(ts)+period);upper=np.array([1.]*len(ts)+[float(period-1)]*period)
    for root in roots:upper[len(ts)+root]=0
    for attempt in range(100):
        remain=seconds-(time.monotonic()-start)
        if remain<=0:log(status='timeout');return
        matrix=coo_matrix((vals,(rows,cols)),shape=(len(lo),len(ts)+period)).tocsc()
        result=milp(objective,integrality=np.array([1]*len(ts)+[0]*period),bounds=Bounds(lower,upper),
                    constraints=LinearConstraint(matrix,np.array(lo),np.array(hi)),
                    options={'time_limit':remain,'mip_rel_gap':0.0,'threads':1})
        if result.x is None:
            log(status='no_incumbent',solver_status=int(result.status),message=str(result.message),cuts=len(extra));return
        chosen=[i for i,x in enumerate(result.x[:len(ts)]) if x>0.5]
        nxt={};lift={};coeff=collections.defaultdict(fractions.Fraction)
        for i in chosen:
            for a,b in ts[i]['edges']:
                assert a%period not in nxt
                nxt[a%period]=b%period;lift[a%period]=b-a
                coeff[a+b]+=fractions.Fraction(1,a-b)
        assert len(nxt)==period and set(nxt.values())==set(range(period))
        assert not any(coeff.values()) and sum(lift.values())==(0 if paired else period)
        if paired:assert sum(lift[a] for a in range(0,period,2))==-period
        unseen=set(range(period));cycles=[]
        while unseen:
            first=min(unseen);cy=[first];x=nxt[first]
            while x!=first:assert x not in cy;cy.append(x);x=nxt[x]
            unseen-=set(cy);cycles.append(cy)
        windings=[sum(lift[a] for a in cy)//period for cy in cycles]
        assert all(sum(lift[a] for a in cy)%period==0 for cy in cycles)
        log(status='incumbent',cycles=cycles,windings=windings,tiles_selected=len(chosen))
        if len(cycles)==(2 if paired else 1):
            data={'period':period,'gap_limit':gap_limit,'identities_size_limit':size,'full_radius':full_radius,
                  'jumps':[lift[a] for a in range(period)],'tiles':[ts[i]['edges'] for i in chosen],
                  'cycles':cycles,'windings':windings,'paired':paired,'exact_rational_checked':True,'finite_interval_proof':False}
            name=out/f'{"paired" if paired else "single"}-period-{period}-gap-{gap_limit}.json'
            name.write_text(json.dumps(data,indent=2)+'\n')
            log(status='candidate',path=str(name),sha256=hashlib.sha256(name.read_bytes()).hexdigest());return
        for cy in cycles:
            c=frozenset(cy)
            if c in extra:continue
            extra.add(c);j=len(lo);lo.append(1.);hi.append(math.inf)
            for i,t in enumerate(ts):
                if any(a%period in c and b%period not in c for a,b in t['edges']):
                    rows.append(j);cols.append(i);vals.append(1)
    log(status='round_limit')

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('periods',nargs='+',type=int)
    p.add_argument('--gap',type=int,default=70);p.add_argument('--size',type=int,default=4)
    p.add_argument('--seconds',type=float,default=20);p.add_argument('--seed',type=int,default=1)
    p.add_argument('--paired',action='store_true')
    p.add_argument('--full-radius',type=int,default=0)
    a=p.parse_args();out=pathlib.Path(__file__).resolve().parent
    for period in a.periods:search(period,a.gap,a.size,a.seconds,a.seed,out,a.paired,a.full_radius)
