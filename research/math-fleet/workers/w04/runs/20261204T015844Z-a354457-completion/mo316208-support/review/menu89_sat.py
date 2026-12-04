"""Full fixed-menu cap feasibility via triangle-choice suffix predicates and lazy physical cycle cuts."""
import argparse,json,sys,time
from collections import defaultdict
from pathlib import Path
from threading import Timer
from paired_audit import acyclic,context,group
from direct_geometry import doubled_terms
from direct_triangle_automata import per_pole
from reconstruct_general import residues,verified_cap
from reciprocal_obstruction import is_zero_function
H=Path(__file__).parent
sys.path.insert(0,str(H.parent/'search/solver-deps'))
from pysat.card import CardEnc,EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

def main():
    ap=argparse.ArgumentParser();ap.add_argument('out',type=Path);ap.add_argument('--center',type=int,default=9);ap.add_argument('--seconds',type=int,default=100);ap.add_argument('--solver',default='g4');a=ap.parse_args()
    pre,tail,*_=context();base=pre+tail+group(a.center,1,True);OO=set(range(187))-{x for x,y in base};II=set(range(187))-{y for x,y in base}
    O=OO|{-2,-6,-28};I=(II-{143})|{-10,-16,-38}
    E=[tuple(e) for e in json.loads((H/'C181-menu89-direct-pool.json').read_bytes())if e[0] in O and e[1] in I and acyclic(base+[tuple(e)])]
    ids={e:i for i,e in enumerate(E)};V=IDPool();one=V.id();cnf=[[one]];var={e:V.id() for e in E}
    def amo(vs):
        if len(vs)>1:cnf.extend(CardEnc.atmost(vs,1,vpool=V,encoding=EncType.seqcounter).clauses)
    def exact(vs):cnf.append(vs);amo(vs)
    by=defaultdict(list);poles=defaultdict(dict);holes={v:V.id() for v in OO}
    pred={y:x for x,y in base}
    def root(x):
        while x in pred:x=pred[x]
        return x
    routes=defaultdict(list)
    for e,v in var.items():
        x,y=e;by[0,x].append(v);by[1,y].append(v);routes[root(x),root(y)].append(v)
        for p,w in doubled_terms(e):poles[p][e]=w
    for k,vs in routes.items():
        x,y=k
        if x<y and (y,x) in routes:amo(list(set(vs+routes[y,x])))
    for x in O:exact(by[0,x]+([holes[x]] if x in OO else[]))
    for y in I:exact(by[1,y])
    exact(list(holes.values()))
    for p,W in sorted(poles.items()):
        prof=per_pole(p,W,base,ids);delta=defaultdict(dict)
        for x,u,y in prof['transitions']:delta[x][u]=y
        st=[V.id() for _ in range(prof['states'])];cnf.extend([[st[prof['start']]],[st[prof['end']]]])
        old={prof['start']}
        for g in prof['groups']:
            ff=[var[E[i]] for i in g['edges']];pat=dict(g['patterns']);label={u:V.id() for u in set(pat.values())};amo(list(label.values()))
            for m in range(1<<len(ff)):
                clause=[(-f if (m>>j)&1 else f) for j,f in enumerate(ff)]
                if m in pat:clause.append(label[pat[m]])
                cnf.append(clause)
            nxt=set()
            for x in old:
                for u,z in label.items():
                    y=delta[x].get(u)
                    if y is None:cnf.append([-st[x],-z])
                    else:
                        nxt.add(y);cnf.extend([[-st[x],-z,st[y]],[st[x],-z,-st[y]]])
            old=nxt
        assert old=={prof['end']}
    print('vars',V.top,'clauses',len(cnf),'flags',len(E),flush=True)
    orig=json.loads((H.parent/'search/C181-direct-long.incumbent.json').read_bytes());hint=set(map(tuple,orig['direct_edges']))
    report={'center':a.center,'vars':V.top,'clauses':len(cnf),'flags':len(E),'cut_count':0}
    with Solver(name=a.solver,bootstrap_with=cnf) as sol:
        del cnf;sol.set_phases([v if e in hint else -v for e,v in var.items()]);start=time.monotonic()
        while True:
            rem=a.seconds+start-time.monotonic()
            if rem<=0:report['status']='UNKNOWN';break
            timer=Timer(rem,sol.interrupt);timer.start()
            try:ans=sol.solve_limited(expect_interrupt=True)
            finally:timer.cancel()
            if ans is not True:report['status']='UNSAT' if ans is False else 'UNKNOWN';break
            pos=set(i for i in sol.get_model() if i>0);sel=[e for e,v in var.items() if v in pos];sink,=[u for u,v in holes.items()if v in pos]
            cap=pre+group(a.center,1,True)+sel;assert not residues(cap) and is_zero_function(cap)
            # Virtual sink -> source closes only a path already isolated from every future lower.
            nxt={};witness={}
            for e in sel+[(sink,143)]:
                x,y=e;rr=root(x);assert rr not in nxt;nxt[rr]=root(y);witness[rr]=var[e] if e in var else holes[sink]
            seen=set();cycles=[]
            for rr in nxt:
                v=rr;path=[]
                while v in nxt and v not in seen:seen.add(v);path.append(v);v=nxt[v]
                if v in path:cycles.append([-witness[z] for z in path[path.index(v):]])
            if cycles:
                for cyc in cycles:sol.add_clause(cyc)
                report['cut_count']+=len(cycles);continue
            assert verified_cap(181,cap,143,sink) and acyclic(tail+cap+[(sink,143)])
            report.update(status='SAT',score=100,direct_edges=sel,source=143,sink=sink,edges=cap,C=181);break
        report['seconds']=time.monotonic()-start
    a.out.write_text(json.dumps(report,indent=2)+'\n');print(report['status'],report['cut_count'],flush=True)
if __name__=='__main__':main()
