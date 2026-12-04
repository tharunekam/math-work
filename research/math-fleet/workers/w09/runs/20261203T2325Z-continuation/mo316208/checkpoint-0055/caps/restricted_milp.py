"""Finite high-cap exact-cover attempt; no infeasibility claim beyond its library."""
import argparse, collections, fractions, json, pathlib, sys, time
import numpy as np
from scipy.optimize import milp,Bounds,LinearConstraint
from scipy.sparse import coo_matrix
from boundary import cap

ROOT=pathlib.Path(__file__).resolve().parent
BASE=[(-4,6,20,30),(6,-12,-18,-36),(3,-5,-9,-45)]

def search(C,seconds,full,transfer_only=False,free_sink=False):
    start=time.monotonic();state=cap(C);hi=state['last_unfilled']
    outs=state['required_out']+([0] if free_sink else [])
    slots=[(v,0) for v in outs]+[(v,1) for v in state['required_in']]
    if free_sink:slots.append(('terminal',0))
    index={slot:i for i,slot in enumerate(slots)}
    patterns=BASE
    if full:
        sys.path.insert(0,str(ROOT.parent/'template'))
        from tiles import tile_library
        patterns=[t for t in tile_library(min(hi,70),5) if len({abs(d)%2 for d in t})==1]
    if transfer_only:
        patterns=[t for t in patterns if t[0]%2==0]+[(3,-5,-9,-45)]
    ts=[]
    for S in range(2*hi+1):
        for ds in patterns:
            if abs(ds[0])%2 != S%2:continue
            for sign in [-1,1]:
                es=[((S+sign*d)//2,(S-sign*d)//2) for d in ds]
                if transfer_only and ds[0]%2 and any(a%2==C%2 for a,b in es):continue
                used=[(a,0) for a,b in es]+[(b,1) for a,b in es]
                if len(set(used))!=len(used) or any(v not in index for v in used):continue
                ts.append((es,[index[v] for v in used]))
    dummy_sinks={}
    if free_sink:
        for sink in outs:
            if sink%2!=C%2:continue
            dummy_sinks[len(ts)]=sink
            ts.append(([],[index[sink,0],index['terminal',0]]))
    def log(**d):
        d.update(C=C,full_library=full,transfer_only=transfer_only,free_sink=free_sink,seconds=round(time.monotonic()-start,3))
        line=json.dumps(d);print(line,flush=True)
        with open(ROOT/'restricted.jsonl','a') as f:f.write(line+'\n')
    log(status='built',slots=len(slots),tiles=len(ts))
    if not ts:return
    rows=[];cols=[];vals=[]
    for i,(_,used) in enumerate(ts):
        for j in used:rows.append(j);cols.append(i);vals.append(1.)
    lo=[1.]*len(slots);up=lo.copy()
    for attempt in range(100):
        remaining=seconds-(time.monotonic()-start)
        if remaining<=0:log(status='timeout');return
        mat=coo_matrix((vals,(rows,cols)),shape=(len(lo),len(ts))).tocsc()
        r=milp(np.zeros(len(ts)),integrality=np.ones(len(ts)),bounds=Bounds(0,1),
            constraints=LinearConstraint(mat,np.array(lo),np.array(up)),
            options={'time_limit':remaining,'threads':1})
        if r.x is None:log(status='no_incumbent',solver_status=int(r.status),message=str(r.message));return
        selected=[i for i,x in enumerate(r.x) if x>.5]
        es=[e for i in selected for e in ts[i][0]]
        sink=0
        if free_sink:
            terminal=[dummy_sinks[i] for i in selected if i in dummy_sinks]
            assert len(terminal)==1;sink=terminal[0]
        occupied=[(a,0) for a,b in es]+[(b,1) for a,b in es]
        if free_sink:occupied.extend([(sink,0),('terminal',0)])
        assert len(set(occupied))==len(occupied) and set(occupied)==set(slots)
        residue=collections.defaultdict(fractions.Fraction)
        for a,b in es:residue[a+b]+=fractions.Fraction(1,a-b)
        assert not any(residue.values())
        nxt=dict(es);unseen=set(nxt);cycles=[]
        while unseen:
            first=next(iter(unseen));seen={};chain=[];x=first
            while x in nxt and x not in seen and x in unseen:
                seen[x]=len(chain);chain.append(x);x=nxt[x]
            unseen-=set(chain)
            if x in seen:cycles.append(chain[seen[x]:])
        if not cycles:
            data={'C':C,'sink':sink,'frozen_packet':'original alias note1020452, reflected and shifted byC',
                'edges':es,'exact_slot_cover':True,'exact_residues_zero':True,
                'cycles_with_frozen_bulk_checked':False,'full_original_theorem':False}
            p=ROOT/f'candidate-{C}-{sink}-{"full" if full else "base"}.json';p.write_text(json.dumps(data,indent=2)+'\n')
            log(status='cap_candidate',path=str(p));return
        for cy in cycles:
            c=set(cy);j=len(lo);lo.append(1.);up.append(np.inf)
            for i,(edges,used) in enumerate(ts):
                if any(a in c and b not in c for a,b in edges):rows.append(j);cols.append(i);vals.append(1.)
        log(status='cut_cycles',cycles=len(cycles))

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('C',type=int);p.add_argument('--seconds',type=float,default=10);p.add_argument('--full',action='store_true');p.add_argument('--transfer-only',action='store_true');p.add_argument('--free-sink',action='store_true')
    a=p.parse_args();search(a.C,a.seconds,a.full,a.transfer_only,a.free_sink)
