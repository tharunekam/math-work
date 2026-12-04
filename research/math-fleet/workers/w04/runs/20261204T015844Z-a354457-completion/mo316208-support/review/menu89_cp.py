"""Full-cap search on the existing lower-menu interface at a fixed mandatory center."""
import argparse,hashlib,json,sys
from collections import defaultdict
from math import lcm
from pathlib import Path
from paired_audit import acyclic,context,group
from direct_geometry import doubled_terms
from direct_triangle_automata import per_pole
from reconstruct_general import verified_cap,residues
from reciprocal_obstruction import is_zero_function
H=Path(__file__).parent
sys.path.insert(0,str(H.parent/'search/solver-deps'))
from ortools.sat.python import cp_model
def main():
    ap=argparse.ArgumentParser();ap.add_argument('output',type=Path);ap.add_argument('--center',type=int,default=9);ap.add_argument('--seconds',type=int,default=65);ap.add_argument('--seed',type=int,default=957);ap.add_argument('--pins',type=float,default=None);a=ap.parse_args()
    pre,tail,_,_,out0,o,i,_=context();prim=group(a.center,1,True);base=pre+tail+prim
    srcs={x for x,y in base};dsts={y for x,y in base};OO=set(range(187))-srcs;II=set(range(187))-dsts
    Lout={-2,-6,-28};Lin={-10,-16,-38};S=sorted(OO|Lout);T=sorted((II-{143})|Lin)
    es=[tuple(e) for e in json.loads((H/'C181-menu89-direct-pool.json').read_bytes()) if e[0] in S and e[1] in T and acyclic(base+[tuple(e)])]
    orig=json.loads((H.parent/'search/C181-direct-long.incumbent.json').read_bytes());hint=set(map(tuple,orig['direct_edges']));LP=json.loads((H/'C181-menu89-LP.json').read_bytes())[0]
    pinned={tuple(k) for w,k in LP['positive'] if a.pins is not None and isinstance(k,list) and w>=a.pins and tuple(k) in hint}
    model=cp_model.CpModel();flags={e:model.new_bool_var('') for e in es};by=defaultdict(list);P=defaultdict(dict);route=defaultdict(list)
    for e in pinned:
        if e not in flags:raise ValueError(('incompatible primary',e))
        model.add(flags[e]==1)
    pred={y:x for x,y in base}
    def root(x):
        while x in pred:x=pred[x]
        return x
    reps={root(v):j+1 for j,v in enumerate(sorted(set(root(x) for x in S+T+[143])))}
    for e,v in flags.items():
        x,y=e;by[0,x].append(v);by[1,y].append(v);route[reps[root(x)],reps[root(y)]].append(v);model.add_hint(v,e in hint)
        for p,w in doubled_terms(e):P[p][e]=w
    # Missing slots in this model: one mobile high sink, fixed high source143,
    # and all retained fixed low endpoints that do not receive a new direction.
    sink={}
    for x in S:
        if x>=0:
            v=model.new_bool_var('');sink[x]=v;by[0,x].append(v);route[reps[root(x)],0].append(v)
        model.add_exactly_one(by[0,x])
    for y in T:model.add_exactly_one(by[1,y])
    model.add_exactly_one(sink.values())
    # All base components with unfilled external incoming or outgoing get a depot arc.
    out_node={reps[root(x)] for x in S};in_node={reps[root(y)] for y in T}
    for c in reps.values():
        if c not in out_node:route[c,0].append(1)
        if c not in in_node:route[0,c].append(1)
    routes=[]
    for (x,y),vv in route.items():
        if len(vv)==1:v=vv[0]
        else:v=model.new_bool_var('');model.add(v==sum(vv))
        routes.append((x,y,v))
    model.add_multiple_circuit(routes)
    ids={e:j for j,e in enumerate(es)};ntrans=0
    for p,W in sorted(P.items()):
        profile=per_pole(p,W,base,ids);sym=[]
        for g in profile['groups']:
            flag=[flags[es[j]]for j in g['edges']];tab=[[(m>>j)&1 for j in range(len(flag))]+[s] for m,s in g['patterns']]
            zz=model.new_int_var(min(z[-1] for z in tab),max(z[-1] for z in tab),'');model.add_allowed_assignments(flag+[zz],tab);sym.append(zz)
        model.add_automaton(sym,profile['start'],[profile['end']],profile['transitions']);ntrans+=len(profile['transitions'])
    assert not model.validate()
    sol=cp_model.CpSolver();sol.parameters.num_search_workers=1;sol.parameters.random_seed=a.seed;sol.parameters.max_time_in_seconds=a.seconds
    print('center',a.center,'pins',len(pinned),'flags',len(es),'poles',len(P),'transitions',ntrans,flush=True)
    st=sol.solve(model);out={'center':a.center,'pins':sorted(pinned),'status':sol.status_name(st),'seconds':sol.wall_time,'flags':len(es),'poles':len(P),'local_transitions':ntrans}
    if st in [cp_model.OPTIMAL,cp_model.FEASIBLE]:
        selected=[e for e,v in flags.items() if sol.value(v)];cap=pre+prim+selected;terminal,=[x for x,v in sink.items() if sol.value(v)]
        assert verified_cap(181,cap,143,terminal) and is_zero_function(cap) and not residues(cap)
        out.update(C=181,source=143,sink=terminal,edges=cap,direct_edges=selected,score=100)
    a.output.write_text(json.dumps(out,indent=2)+'\n');print('status',out['status'],'seconds',out['seconds'],flush=True)
if __name__=='__main__':main()
