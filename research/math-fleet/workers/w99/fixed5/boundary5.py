"""Read every archived fixed5 Strong state; validate a sparse deterministic certificate.
Equal or smaller child sets are retained. A state gets an explicit override only
when its automatic boundary fails or would add children outside the verified tree.
"""
import hashlib,json,sys,time
from pathlib import Path
from run_five_strong import model,WindowModel
from quantized_cutoff_exact import round_cutoff
from collections import Counter
root=Path(__file__).resolve().parent
def rows():
    tape=(root.parent/'w99five/five-strong.cuts').read_bytes();at=0;seen=0
    waiting=[([5,23,137,547],3,True)]
    g=model(WindowModel);result=Counter();overrides=[];trace=hashlib.sha256()
    while waiting:
        X,N,active=waiting.pop()
        delta=0;sh=0
        while True:
            b=tape[at];at+=1;delta+=(b%128)<<sh
            if b<128:break
            sh+=7
        U=N+delta
        if active:
            # The precomputed list is reused by the frozen per-boundary guard.
            pars=g.params(X)
            g.cutoff(X,pars,N)
            H=g.window_bounds[1]//16
            kids=g.live_children(N,U)
            def ok(v):return g.sharp(X,pars,v,16*v)
            low=max(5,N)
            if ok(low): chosen=low
            else:
                cand=g.live_children(low,H)
                chosen=next((y for q in cand for y in (q,q+1) if ok(y)),H)
            inferred=g.live_children(N,chosen)
            reject=not ok(chosen) or len(inferred)>len(kids)
            if reject:
                overrides.append({'X':X,'N':N,'U':U,'auto':chosen})
                chosen=U
                inferred=kids
            assert ok(chosen) and inferred==kids[:len(inferred)]
            result['kept']+=1;result['shortened']+=len(inferred)<len(kids)
            trace.update(json.dumps([X,N,chosen,inferred],separators=(',',':')).encode()+b'\n')
            assert len(inferred)==0 or chosen>N
        else:
            S,Z,O,c=g.params(X)
            kids=[q for q in g.range_candidates(X,O,S,N,U) if not g.skip(q,set(X),S,Z)]
            inferred=[]
        waiting.extend(([q]+X,q+1,active and i<len(inferred)) for i,q in reversed(list(enumerate(kids))))
        seen+=1
        if seen%15000==0:print('states',seen,dict(result),'overrides',len(overrides),flush=True)
    assert at==len(tape) and seen==25525
    out=dict(nodes_scanned=seen,automatic_nodes=result['kept'],branches_shortened=result['shortened'],overrides=overrides,trace_sha256=trace.hexdigest(),kernel_verified=False)
    (root.parent/'w99five/boundary5.json').write_text(json.dumps(out,indent=2)+'\n')
    print(str(out)[:800],flush=True)
if __name__=='__main__':rows()
