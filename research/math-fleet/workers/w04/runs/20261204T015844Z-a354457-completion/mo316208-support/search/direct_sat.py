"""Compile midpoint identities into reduced ternary decision diagrams."""
import argparse
from collections import defaultdict
import json
from pathlib import Path
import threading
from direct_cap import prepare, restrict_group
from midpoint_automata import local_automaton
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType
from three_bridge import pole_table
from translated_sat import cycle_sets
from wide_extension import midpoint_candidates


def run(args):
    width,fixed,bulk,outs,ins=prepare()
    groups,_=midpoint_candidates(outs,ins)
    solver=Solver(name=args.solver)
    top=2
    YES,NO=1,2
    solver.add_clause([YES]);solver.add_clause([-NO])
    def fresh():
        nonlocal top
        top+=1;return top
    def exactly_one(xs):
        nonlocal top
        solver.add_clause(xs)
        if len(xs)>1:
            constraint=CardEnc.atmost(xs,1,top_id=top,encoding=EncType.seqcounter)
            top=max(top,constraint.nv);solver.append_formula(constraint.clauses)
    arcs={};by_out=defaultdict(list);by_in=defaultdict(list)
    for p,raw in sorted(groups.items()):
        ws,l=restrict_group(e for e in raw if outs[e[0]]!=ins[e[1]])
        if not ws:continue
        order,trans=local_automaton(ws)
        signs=defaultdict(dict)
        for a,b in ws:
            flag=fresh();arcs[a,b]=flag;by_out[a].append(flag);by_in[b].append(flag);signs[abs(a-b)][1 if b>a else -1]=flag
        ids={0:YES}
        for i in reversed(range(len(order))):
            local=signs[order[i]]; sg_order=[0,*sorted(local)]
            if len(local)==2:solver.add_clause([-local[1],-local[-1]])
            children=defaultdict(dict)
            for u,sg,v in trans[i]:children[u][sg]=ids[v]
            ids={};signatures={}
            for u,children_u in children.items():
                seq=tuple(children_u.get(sg,NO)for sg in sg_order)
                if len(set(seq))==1:
                    ids[u]=seq[0];continue
                if seq not in signatures:
                    parent=fresh();signatures[seq]=parent
                    for sg,child in zip(sg_order,seq):
                        alt=list(local.values()) if sg==0 else [-local[sg]]
                        if child!=YES:solver.add_clause([*alt,-parent,child])
                        if child!=NO:solver.add_clause([*alt,parent,-child])
                ids[u]=signatures[seq]
        solver.add_clause([ids[0]])
    sources={v:fresh()for v in ins};sinks={v:fresh()for v in outs}
    exactly_one(list(sources.values()));exactly_one(list(sinks.values()))
    for a in outs:exactly_one([*by_out[a],sinks[a]])
    for b in ins:exactly_one([*by_in[b],sources[b]])
    for v in set(ins)&set(outs):solver.add_clause([-sources[v],-sinks[v]])
    odd=fresh()
    for by_vertex in (sources,sinks):
        for v,flag in by_vertex.items():solver.add_clause([-flag,odd if v%2 else -odd])
    if args.source is not None:solver.add_clause([sources[args.source]])
    if args.sink is not None:solver.add_clause([sinks[args.sink]])
    report={'C':width,'u':4,'k':1,'vars':top,'clauses':solver.nof_clauses(),'arcs':len(arcs),'seconds':args.seconds,'solver':args.solver,'source':args.source,'sink':args.sink,'cycle_models':0}
    print(report,flush=True)
    timer=threading.Timer(args.seconds,solver.interrupt);timer.start()
    try:
        while True:
            status=solver.solve_limited(expect_interrupt=True)
            if status is not True:
                report['status']='UNKNOWN' if status is None else 'INFEASIBLE';break
            positive=set(solver.get_model())
            cap=fixed+[e for e,flag in arcs.items()if flag in positive]
            assert not pole_table(cap)
            artifact={'C':width,'edges':cap,'source':next(v for v,f in sources.items()if f in positive),'sink':next(v for v,f in sinks.items()if f in positive)}
            cycles=cycle_sets(bulk+cap)
            if not cycles:
                report['status']='CAP';report['candidate']=artifact
                (args.output.parent/'upper-candidate.json').write_text(json.dumps(artifact)+'\n');break
            report['cycle_models']+=1
            if report['cycle_models']==1:(args.output.with_suffix('.cyclic.json')).write_text(json.dumps({'assignment':artifact,'cycles':cycles})+'\n')
            for cycle in cycles:
                solver.add_clause([-arcs[edge]for edge in cycle if edge in arcs])
    finally:
        timer.cancel()
    report['statistics']=solver.accum_stats()
    args.output.write_text(json.dumps(report,indent=2)+'\n');print(report['status'],flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--output',type=Path,required=True)
    p.add_argument('--seconds',type=int,default=180)
    p.add_argument('--solver',default='glucose42')
    p.add_argument('--source',type=int);p.add_argument('--sink',type=int)
    run(p.parse_args())
