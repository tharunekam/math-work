"""Independent geometry, dummy-route and full-cap verifier for paired C181 models."""

import argparse
import hashlib
import json
from collections import Counter
from pathlib import Path

from reciprocal_obstruction import BULK,is_zero_function
from reconstruct_general import residues,verified_cap
from three_gadget import instance


ROOT=Path(__file__).resolve().parents[1]


def group(u,k,f):
    es=[(u,-2*k),(u+3*k,u+k),(u-3*k,u-k)]
    return es if f else [(b,a) for a,b in es]


def context():
    _,full,tail=instance(9);prefix=full[:-3];raw=prefix+tail;A={a for a,b in raw};B={b for a,b in raw}
    high=set(range(187));out=high-A;inc=high-B;low={-2*k for k in range(1,20)}
    full_out=out|(low-A);full_in=inc|(low-B);pred={b:a for a,b in raw};reps={}
    for u in full_out|full_in:
        v=u
        while v in pred:v=pred[v]
        reps[u]=v
    assert len(out)==104 and len(inc)==103
    assert len({reps[v] for v in full_out})==len(full_out)
    assert len({reps[v] for v in full_in})==len(full_in)
    return prefix,tail,out,inc,low,full_out,full_in,reps


def acyclic(es):
    succ=dict(es);seen=set()
    if len(succ)!=len(es) or len({b for a,b in es})!=len(es):return False
    for start in succ:
        v=start;walk=set()
        while v in succ and v not in seen:walk.add(v);seen.add(v);v=succ[v]
        if v in walk:return False
    return True


def eligible(ctx):
    prefix,tail,O,I,_,openO,openI,_=ctx;rows={}
    for f in (False,True):
        for k in range(1,20):
            for u in range(3*k,187-3*k):
                if f and k==1 and u%2==0:continue
                es=group(u,k,f)
                if not all(a in openO and b in openI and a!=131 and b!=143 for a,b in es):continue
                if not acyclic(tail+prefix+es):continue
                assert not residues(es);rows[u,k,f]=es
    return rows


def verify(payload,ctx,rows):
    prefix,tail,O,I,low,openO,openI,reps=ctx
    center=payload['center'];optional=list(map(tuple,payload.get('optional_rows',[])));mandatory=(center,1,True)
    assert mandatory in rows and all(k in rows and k[1:]!=(1,True) for k in optional)
    q=sum(f for u,k,f in optional);assert 0<=q<=4 and len(optional)==2*q and len(set(optional))==2*q
    hh=list(map(tuple,payload['hh_edges']));assert all(a>=0 and b>=0 for a,b in hh) and not residues(hh)
    chosen=hh+[e for k in [mandatory]+optional for e in rows[k]];full=prefix+chosen
    assert acyclic(tail+full) and not residues(full) and is_zero_function(full)
    usedO={a for a,b in chosen};usedI={b for a,b in chosen};assert usedO<=openO and usedI<=openI
    assert 131 not in usedO and 143 not in usedI
    score=len(hh)+5*q;assert 0<=score<=100 and score==payload.get('score',score)
    assert len(usedO&O)==score+3 and len(usedI&I)==score+2
    # Component representative is the first label in the directed fixed path.
    # No real arc may return to its own fixed component, even if the solver
    # API permits nondepot self loops as inactive nodes.
    abstract=[(reps[a],reps[b]) for a,b in chosen]
    assert acyclic(abstract) and all(a!=b for a,b in abstract)
    nodes=set(reps.values());nxt=dict(abstract);previous={b:a for a,b in abstract}
    depot_in=nodes-previous.keys();depot_out=nodes-nxt.keys()
    for v in nodes:
        seen=set()
        while v in nxt:
            assert v not in seen;seen.add(v);v=nxt[v]
        assert v in depot_out
    indeg=Counter(b for a,b in full);outdeg=Counter(a for a,b in full)
    lowI=sorted(-b for a,b in full if b<0);lowO=sorted(-a for a,b in full if a<0)
    assert len(lowI)==7+q and len(lowO)==6+q and len(set(lowI))==len(lowI) and len(set(lowO))==len(lowO)
    if score==100:
        assert O-usedO=={131} and I-usedI=={143} and verified_cap(181,full,143,131)
    return {'score':score,'ordinary_HH':len(hh),'pairs':q,'mandatory_center':center,'optional_rows':optional,
            'low_in':lowI,'low_out':lowO,'unused_low_even_labels':sorted(-v for v in low if not indeg[v] and not outdeg[v]),
            'through_low':sorted(set(lowI)&set(lowO)),'abstract_component_nodes':len(nodes),
            'depot_in':len(depot_in),'depot_out':len(depot_out),
            'two_depot_connectors':len(depot_out&depot_in),'remaining_high_types':[sorted(O-usedO-{131}),sorted(I-usedI-{143})],
            'identity_exact_by_interpolation':True,'infinite_tail_acyclic':True,'complete_cap':score==100}


def main():
    p=argparse.ArgumentParser();p.add_argument('--candidate',type=Path,default=ROOT/'search/C181-paired.incumbent.json');args=p.parse_args()
    ctx=context();rows=eligible(ctx);raw=args.candidate.read_bytes();payload=json.loads(raw)
    if 'hh_edges' not in payload:
        # Recover the ordinary part by removing this exact base and all selected gadgets.
        from collections import Counter
        all_edges=Counter(map(tuple,payload['edges']));prefix=ctx[0]
        known=prefix+[e for key in [(payload['center'],1,True)]+list(map(tuple,payload['optional_rows'])) for e in rows[key]]
        for e in known:all_edges[e]-=1
        assert min(all_edges.values())>=0
        payload['hh_edges']=list(all_edges.elements())
    counts=[len([key for key in rows if key[2] and key[1]==1]),len([key for key in rows if key[2] and key[1]!=1]),len([key for key in rows if not key[2]])]
    assert counts==[40,402,530]
    test={'center':9,'optional_rows':[(91,5,True),(85,10,False)],'hh_edges':[]};qone=verify(test,ctx,rows);assert 20 in qone['through_low']
    cases=[(u,k) for u,k,f in rows if f and k>1 and (u,k,False) in rows and not (set(rows[u,k,f])&set(rows[9,1,True]))]
    digon=None
    for u,k in cases:
        es=ctx[0]+ctx[1]+rows[9,1,True]+rows[u,k,True]+rows[u,k,False]
        if len({a for a,b in es})==len(es)==len({b for a,b in es}):digon=(u,k);assert not acyclic(es);break
    assert digon is not None
    source=ROOT/'search/paired_cap.py'
    independent=verify(payload,ctx,rows)
    print(json.dumps({'model_source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),
         'captured_incumbent_sha256':hashlib.sha256(raw).hexdigest(),'captured_incumbent':payload,
         'high_slots':[len(ctx[2]),len(ctx[3])],'candidate_counts':counts,'actual':independent,
         'q1_through_fixed_low_fixture':qone,'valid_degree_but_cyclic_opposite_pair_rejected':digon,
         'independent_tail_cutoff':482},indent=2))


if __name__=='__main__':main()
