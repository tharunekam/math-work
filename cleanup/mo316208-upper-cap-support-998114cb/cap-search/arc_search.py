"""Compact all-arc modular model for a fixed MO316208 mixed upper motif.

Exact modular support propagation is adapted from the original Q7 cap search
at c1ee66d6fcbc57441cb9c8cfd7f97b27e05177e1, caps/q7_long_search.py.
The MILP is only a candidate finder; every positive result is exactly replayed.
"""
import argparse
from collections import defaultdict
from hashlib import sha256
import json
from math import gcd,lcm,ceil,floor
from pathlib import Path
import sys
from time import monotonic
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'triage-upper'))
sys.path.insert(0,str(ROOT))
from port_filter import fixed,fronts,valid,M
from cap_replay_review import replay
from cap_replay_review import partial_fractions
import numpy as np
from scipy.optimize import Bounds,LinearConstraint,milp
from scipy.sparse import coo_array

DESIRED={('s',2):('e',0),('s',4):('e',1),('s',10):('e',10),
         ('s',11):('e',11),('s',12):('e',4),('s',13):('e',12)}


def moduli(weights,common):
    remaining=common
    result=[];p=2
    while remaining!=1:
        q=1
        while remaining%p==0:
            q*=p;remaining//=p
        if q>1:result.append(q)
        p+=1
    r=2
    # Pairwise coprime factors multiply to common*r, greater than the largest
    # possible absolute integer charge. All these congruences imply zero.
    while r*common<=sum(abs(w) for w in weights) or gcd(r,common)!=1:r+=1
    return result+[r]


def propagate(arcs):
    arcs=set(arcs);iterations=0
    while True:
        iterations+=1
        poles=defaultdict(list)
        for a,b in sorted(arcs):poles[a+b].append((a,b))
        remove=set()
        for S,es in poles.items():
            common=lcm(*(abs(b-a) for a,b in es))
            groups=defaultdict(list)
            for e in es:groups[tuple(sorted(e))].append((common//(e[1]-e[0]),e))
            opts=[[(0,None)]+group for group in groups.values()]
            for md in moduli([common//(b-a) for a,b in es],common):
                ix=[i for i,g in enumerate(opts) if any(w%md for w,e in g)]
                mask=(1<<md)-1
                def rot(x,n):
                    n%=md
                    return ((x<<n)|(x>>(md-n)))&mask
                front=[1]
                for i in ix:
                    v=0
                    for w in {w%md for w,e in opts[i]}:v|=rot(front[-1],w)
                    front.append(v)
                assert front[-1]&1 # the all-empty option always exists
                back=1
                for j in range(len(ix)-1,-1,-1):
                    i=ix[j]
                    opts[i]=[(w,e) for w,e in opts[i] if rot(front[j],w)&back]
                    v=0
                    for w in {w%md for w,e in opts[i]}:v|=rot(back,-w)
                    back=v
            supported={e for g in opts for w,e in g if e is not None}
            remove.update(set(es)-supported)
        if not remove:return sorted(arcs),iterations
        arcs-=remove


def motif_edges(shift,core_id=None):
    if core_id is None:return fixed(shift)
    cores=json.loads((ROOT/'triage-upper/eight-corrections.json').read_bytes())
    assert type(core_id) is int and 0<=core_id<len(cores)
    # Every stored HH endpoint is a HIGH OFFSET, including negative values
    # before translation. The four low bridge endpoints are separate tuples.
    hh=[(a+shift,b+shift) for a,b in cores[core_id]['hh']]
    assert all(a>=0 and b>=0 for a,b in hh)
    return [(('s',4),shift+6),(('s',2),shift+10),
            (shift+9,('e',1)),(shift+14,('e',4))]+hh


def encoded(motif):
    return [(a if isinstance(a,int) else -a[1],
             b if isinstance(b,int) else -b[1]) for a,b in motif]


def build(C,shift,sink,core_id=None):
    slots,front=fronts(C);motif=motif_edges(shift,core_id)
    assert not partial_fractions(encoded(motif))
    assert shift%2==sink%2==C%2
    assert all((not isinstance(a,int) or a in slots[0]) and
               (not isinstance(b,int) or b in slots[1]) for a,b in motif)
    assert sink in slots[0]-set(dict(motif))
    graph=front|dict(motif)|{sink:('e',0)}
    assert len(graph)==len(front)+len(motif)+1
    assert len(set(graph.values()))==len(graph) and valid(graph,DESIRED)
    outs=slots[0]-set(dict(motif))-{sink}
    ins=slots[1]-{b for a,b in motif}
    assert len(outs)==len(ins)
    arcs=[(a,b) for a in sorted(outs) for b in sorted(ins)
          if a!=b and valid(graph|{a:b},DESIRED)]
    initial_count=len(arcs)
    arcs,iterations=propagate(arcs)
    nodes=set(graph)|set(graph.values())|outs|ins
    parent={v:v for v in nodes}
    def find(v):
        while parent[v]!=v:
            parent[v]=parent[parent[v]];v=parent[v]
        return v
    for a,b in graph.items():parent[find(a)]=find(b)
    roots=sorted({find(v) for v in nodes},key=repr)
    ix={r:i for i,r in enumerate(roots)}
    comp={v:ix[find(v)] for v in nodes}
    colors={}
    for col,(a,b) in enumerate(DESIRED.items()):
        for v in [a,b]:
            assert comp[v] not in colors or colors[comp[v]]==col
            colors[comp[v]]=col
    lbs=[];ubs=[];ints=[]
    def variable(lo,hi,integer=False):
        idx=len(lbs);lbs.append(lo);ubs.append(hi);ints.append(int(integer));return idx
    av={e:variable(0,1,True) for e in arcs}
    nc=len(roots)
    cv=[variable(colors.get(i,0),colors.get(i,5)) for i in range(nc)]
    rv=[variable(0,nc-1) for i in range(nc)]
    rr=[];cc=[];vv=[];lo=[];hi=[]
    def constraint(coefs,lower,upper):
        row=len(lo)
        for c,v in coefs.items():
            if v:rr.append(row);cc.append(c);vv.append(v)
        lo.append(lower);hi.append(upper)
    outedges=defaultdict(dict);inedges=defaultdict(dict);poles=defaultdict(list)
    for e,i in av.items():
        a,b=e;ca,cb=comp[a],comp[b]
        assert ca!=cb
        outedges[a][i]=1;inedges[b][i]=1;poles[a+b].append(e)
        constraint({cv[ca]:1,cv[cb]:-1,i:5},-np.inf,5)
        constraint({cv[ca]:-1,cv[cb]:1,i:5},-np.inf,5)
        constraint({rv[ca]:1,rv[cb]:-1,i:nc},-np.inf,nc-1)
        if a<b and (b,a) in av:constraint({i:1,av[(b,a)]:1},0,1)
    for a in sorted(outs):constraint(outedges[a],1,1)
    for b in sorted(ins):constraint(inedges[b],1,1)
    modular_equations=0
    for S,es in poles.items():
        common=lcm(*(abs(b-a) for a,b in es))
        weights={e:common//(e[1]-e[0]) for e in es}
        for md in moduli(weights.values(),common):
            co={av[e]:((w+md//2)%md)-md//2 for e,w in weights.items()}
            co={i:v for i,v in co.items() if v}
            if not co:continue
            qlo=ceil(sum(v for v in co.values() if v<0)/md)
            qhi=floor(sum(v for v in co.values() if v>0)/md)
            k=variable(qlo,qhi,True);co[k]=-md
            constraint(co,0,0);modular_equations+=1
    mat=coo_array((np.array(vv,dtype=float),(np.array(rr,dtype=np.int32),np.array(cc,dtype=np.int32))),
                  shape=(len(lo),len(lbs))).tocsc()
    mat.indices=mat.indices.astype(np.int32);mat.indptr=mat.indptr.astype(np.int32)
    return (np.zeros(len(lbs)),np.array(ints,dtype=np.int32),Bounds(lbs,ubs),
            LinearConstraint(mat,lo,hi),arcs,
            {'C':C,'shift':shift,'sink':sink,'core_id':core_id,'initial_arcs':initial_count,'arcs':len(arcs),
             'propagation_rounds':iterations,'free_slots':len(outs),'chain_components':nc,
             'modular_equations':modular_equations,'constraints':len(lo),'variables':len(lbs)})


def solve(C,shift,sink,seconds,output,core_id=None):
    start=monotonic()
    obj,ints,bounds,cons,arcs,info=build(C,shift,sink,core_id)
    info.update({'build_seconds':monotonic()-start,
                 'source_sha256':sha256(Path(__file__).read_bytes()).hexdigest()})
    if core_id is not None:
        info['correction_input_sha256']=sha256((ROOT/'triage-upper/eight-corrections.json').read_bytes()).hexdigest()
    output.parent.mkdir(parents=True,exist_ok=True)
    output.with_suffix('.model.json').write_text(json.dumps(info,indent=2)+'\n')
    print(json.dumps({'event':'model',**info}),flush=True)
    result=milp(obj,integrality=ints,bounds=bounds,constraints=cons,
                options={'time_limit':seconds,'mip_rel_gap':0,'presolve':True})
    info.update({'status':int(result.status),'message':str(result.message),
                 'total_seconds':monotonic()-start,'candidate_found':result.x is not None,
                 'formal_exclusion':False,'full_problem_solved':False})
    if result.x is not None:
        try:
            vals=result.x[:len(arcs)]
            assert np.max(np.abs(vals-np.round(vals)))<1e-5, 'nonintegral returned arc values'
            motif=encoded(motif_edges(shift,core_id))
            candidate={'C':C,'shift':shift,'sink':sink,'core_id':core_id,
                       'edges':motif+[e for i,e in enumerate(arcs) if vals[i]>.5]}
            text=json.dumps(candidate,sort_keys=True,indent=2)+'\n'
            info['candidate_sha256']=sha256(text.encode()).hexdigest()
            output.with_suffix('.candidate.json').write_text(text)
            checked=replay(candidate,ROOT/'cap_replay_review_input.json')
            output.with_suffix('.replay.json').write_text(json.dumps(checked,sort_keys=True,indent=2)+'\n')
            info.update({'exact_replay_passed':True,'finite_paths':len(checked['finite_orbits'])})
        except Exception as error:
            info.update({'exact_replay_passed':False,'candidate_error':type(error).__name__+': '+str(error)})
    output.with_suffix('.receipt.json').write_text(json.dumps(info,sort_keys=True,indent=2)+'\n')
    print(json.dumps({'event':'result',**info}),flush=True)
    return info


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('C',type=int);p.add_argument('shift',type=int);p.add_argument('sink',type=int)
    p.add_argument('--seconds',type=float,default=60)
    p.add_argument('--output',type=Path,required=True)
    p.add_argument('--core-id',type=int)
    a=p.parse_args();solve(a.C,a.shift,a.sink,a.seconds,a.output,a.core_id)
