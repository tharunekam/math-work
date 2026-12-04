"""Find a full acyclic translated cap using exact neutral HH tiles and one forward triple."""
import argparse,json,sys,time
from pathlib import Path
from collections import defaultdict
from itertools import product
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT/'solver-deps'))
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType
from wide_extension import input_data
from three_bridge import pole_table


def cycle_sets(edges):
    nxt=dict(edges);assert len(nxt)==len(edges) and len(set(nxt.values()))==len(edges)
    seen=set();result=[]
    for u in nxt:
        if u in seen:continue
        trace={};v=u
        while v in nxt and v not in seen:
            trace[v]=len(trace);seen.add(v);v=nxt[v]
        if v in trace:
            cycle=list(trace)[trace[v]:];result.append([(v,nxt[v]) for v in cycle])
    return result


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--tiles',type=Path,required=True);p.add_argument('--shift',type=int,required=True);p.add_argument('--center',type=int,default=4);p.add_argument('--k',type=int,default=1);p.add_argument('--seconds',type=int,default=90);p.add_argument('--solver',default='cd19');p.add_argument('--output',type=Path,required=True);args=p.parse_args()
    C,base,bulk,O,I=input_data(args.shift);u=args.center;k=args.k
    triple=[(u,-2*k),(u+3*k,u+k),(u-3*k,u-k)];assert not pole_table(triple);fixed=bulk+base+triple
    assert not cycle_sets(fixed)
    O=sorted(set(O)-{a for a,b in triple if a>=0});I=sorted(set(I)-{b for a,b in triple if b>=0});assert len(O)==len(I)
    out_set=set(O);in_set=set(I)
    raw=json.loads(args.tiles.read_text());tiles=[]
    for raw_tile in raw:
        tile=[tuple(edge) for edge in raw_tile]
        if all(a in out_set and b in in_set for a,b in tile):tiles.append(tile)
    by_slot=defaultdict(list);by_arc=defaultdict(list);clauses=[]
    top=len(tiles)
    for v,tile in enumerate(tiles,1):
        for a,b in tile:by_slot[(a,0)].append(v);by_slot[(b,1)].append(v);by_arc[(a,b)].append(v)
    def fresh():
        nonlocal top
        top+=1;return top
    source={u:fresh() for u in I};sink={u:fresh() for u in O}
    def exactly_one(xs):
        nonlocal top
        assert xs
        if len(xs)==1:clauses.append(xs);return
        clauses.append(xs);cnf=CardEnc.atmost(xs,bound=1,top_id=top,encoding=EncType.seqcounter);top=max(top,cnf.nv);clauses.extend(cnf.clauses)
    exactly_one(list(source.values()));exactly_one(list(sink.values()))
    for u in set(I)&set(O):clauses.append([-source[u],-sink[u]])
    for u in O:exactly_one(by_slot[(u,0)]+[sink[u]])
    for u in I:exactly_one(by_slot[(u,1)]+[source[u]])
    # Exclude two-cycles across tiles at their common midpoint before any model search.
    for e,vs in by_arc.items():
        rev=e[::-1]
        if e>=rev or rev not in by_arc:continue
        x=fresh();clauses.extend([-v,x] for v in vs);clauses.extend([-v,-x] for v in by_arc[rev]);
    starting=time.monotonic();attempts=0;models=0;cuts=0;candidate=None
    status='time_limit';print('prepared',len(tiles),'tiles',top,'variables',len(clauses),'clauses',flush=True)
    with Solver(name=args.solver,bootstrap_with=clauses) as solver:
        while time.monotonic()-starting<args.seconds:
            solver.conf_budget(6000);result=solver.solve_limited();attempts+=1
            if result is None:continue
            if not result:status='unsat';break
            models+=1;positive={v for v in solver.get_model() if v>0};take=[(v,t) for v,t in enumerate(tiles,1) if v in positive]
            owner={e:v for v,t in take for e in t};edges=base+triple+list(owner)
            bad=cycle_sets(bulk+edges)
            if not bad:
                st=next(u for u,v in source.items() if v in positive);sk=next(u for u,v in sink.items() if v in positive)
                candidate={'C':C,'source':st,'sink':sk,'edges':edges};assert not pole_table(edges);status='candidate';break
            for cycle in bad:
                avoid={owner[e] for e in cycle if e in owner};assert avoid
                solver.add_clause([-v for v in avoid]);cuts+=1
        stats=solver.accum_stats()
    report={'C':C,'u':args.center,'k':args.k,'tile_file':args.tiles.name,'eligible_tiles':len(tiles),'solver':args.solver,'variables':top,'clauses_initial':len(clauses),'seconds':round(time.monotonic()-starting,3),'status':status,'calls':attempts,'models':models,'cycle_cuts':cuts,'stats':stats,'candidate':candidate}
    args.output.write_text(json.dumps(report,indent=2)+'\n');print({k:v for k,v in report.items() if k!='candidate'},flush=True)
    if candidate:(args.output.parent/'upper-candidate.json').write_text(json.dumps(candidate)+'\n')
if __name__=='__main__':main()
