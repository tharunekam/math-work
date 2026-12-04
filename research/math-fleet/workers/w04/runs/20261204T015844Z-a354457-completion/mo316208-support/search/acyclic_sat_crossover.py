"""Aspirational local SAT search on arbitrary direct-edge pins and exact residual coefficients."""
from collections import defaultdict,Counter
from itertools import combinations
from pathlib import Path
from math import lcm
from threading import Timer
import random,time,json,argparse
from paired_cap import geometry
from direct_long import poles
from translated_sat import cycle_sets
from three_bridge import pole_table
from signed_bdd import add_equations
from pysat.card import CardEnc,EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

def attempt(geometry_data,fullE,pins,center,score,secs,name,hint,excluded=()):
    C,prefix,bulk,O,I,primary=geometry_data;prim=primary[center,1,True];fixed=prim+list(pins)
    parent={}
    def root(v):
        if v not in parent:parent[v]=v
        if parent[v]!=v:parent[v]=root(parent[v])
        return parent[v]
    for a,b in fixed:
        x,y=root(O[a]),root(I[b]);assert x!=y;parent[x]=y
    ao={a:root(x)for a,x in O.items()if a not in {c for c,d in fixed}}
    ai={b:root(x)for b,x in I.items()if b not in {d for c,d in fixed}and b!=143}
    E=sorted(e for e in fullE if e[0]in ao and e[1]in ai and ao[e[0]]!=ai[e[1]])
    want=defaultdict(int);tabs=defaultdict(dict)
    for e in pins:
        for p,f in poles(e):want[p]-=f
    for e in E:
        for p,f in poles(e):tabs[p][e]=f
    if any(v and p not in tabs for p,v in want.items()):return {'status':'UNSAT-EMPTY'},None
    pool=IDPool();one=pool.id();cnf=[[one]];var={e:pool.id()for e in E};out=defaultdict(list);inc=defaultdict(list)
    for (a,b),v in var.items():
        out[a].append(v);inc[b].append(v)
        if a<b and (b,a)in var:cnf.append([-v,-var[b,a]])
    def atmost(vs):
        if len(vs)>1:cnf.extend(CardEnc.atmost(vs,1,vpool=pool,encoding=EncType.seqcounter).clauses)
    holesO={a:pool.id()for a in ao if a>=0};holesI={b:pool.id()for b in ai if b>=0}
    for verts,holes,by in [(ao,holesO,out),(ai,holesI,inc)]:
        for a in verts:
            vs=by[a]+([holes[a]]if a>=0 else[])
            if a>=0:cnf.append(vs)
            atmost(vs)
    for holes,missing in [(holesO,101-score),(holesI,100-score)]:
        if missing>len(holes):return {'status':'UNSAT-DEG'},None
        cnf.extend(CardEnc.equals(list(holes.values()),missing,vpool=pool,encoding=EncType.seqcounter).clauses)
    eqs=[]
    for p,ws in tabs.items():
        rhs=want[p];L=lcm(rhs.denominator,*(fr.denominator for fr in ws.values()))
        eqs.append(({e:int(v*L)for e,v in ws.items()},int(rhs*L)))
    for other in excluded:
        if pins<=other:
            free=other-pins
            if free<=var.keys():
                # Equal degree score can have different numbers of low ports.
                cnf.append([(-v if e in free else v)for e,v in var.items()])
    states=add_equations(cnf,pool,one,var,eqs)
    report={'flags':len(E),'nvars':pool.top,'clauses':len(cnf),'states':states,'pinned':len(pins),'target':score}
    with Solver(name=name,bootstrap_with=cnf)as s:
        s.set_phases([v if e in hint else -v for e,v in var.items()])
        stop=time.monotonic()+secs;blocked=0
        while True:
            remaining=stop-time.monotonic()
            if remaining<=0:report.update(status='UNKNOWN',cycle_cuts=blocked);return report,None
            t=Timer(remaining,s.interrupt);t.start()
            try:ans=s.solve_limited(expect_interrupt=True)
            finally:t.cancel()
            if not ans:report.update(status='UNSAT'if ans is False else'UNKNOWN',cycle_cuts=blocked);return report,None
            pos={v for v in s.get_model()if v>0};es=sorted(pins|{e for e,v in var.items()if v in pos});cap=prefix+prim+es;cycles=cycle_sets(bulk+cap)
            assert not pole_table(cap)
            terminal=None
            if score==100 and not cycles:
                terminal=next(a for a,v in holesO.items()if v in pos)
                cycles=cycle_sets(bulk+cap+[(terminal,143)])
            if cycles:
                if terminal is not None:
                    for cyc in cycles:
                        vs=[-var[e]for e in cyc if e in var]
                        s.add_clause(vs+[-holesO[terminal]])
                        blocked+=1
                    continue
                for cyc in cycles:
                    vs=[-var[e]for e in cyc if e in var];assert vs;s.add_clause(vs);blocked+=1
                continue
            F=sum(b<0 for a,b in es);r=sum(a<0 for a,b in es);assert F==r and len(es)-F==score
            missO=sorted({a for a in O if a>=0}-{a for a,b in prim+es});missI=sorted({b for b in I if b>=0}-{b for a,b in prim+es})
            rep={'score':score,'center':center,'direct_edges':es,'forward':F,'high_high':len(es)-2*F,'missing_out':missO,'missing_in':missI,'cycle_sizes':[]}
            if score==100:
                assert missI==[143]and len(missO)==1 and missO!=missI
                (Path(__file__).parent/'upper-candidate.json').write_text(json.dumps({'C':C,'edges':cap,'source':143,'sink':missO[0]})+'\n')
            report.update(status='SAT',cycle_cuts=blocked);return report,rep

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--out',type=Path,required=True);ap.add_argument('--hint',type=Path,required=True);ap.add_argument('--seconds',type=int,default=250);ap.add_argument('--each',type=float,default=4);ap.add_argument('--seed',type=int,default=993);ap.add_argument('--solver',default='g4');ap.add_argument('--smoke',action='store_true');args=ap.parse_args()
    base=geometry(True,False);allE=set(map(tuple,json.loads((Path(__file__).resolve().parent.parent/'review/C181-direct-triangle-pool.json').read_text())));inc=json.loads(args.hint.read_text());rng=random.Random(args.seed);start=time.monotonic();diag=Counter();step=0;walk=inc;bank=[inc];seen={frozenset(map(tuple,inc["direct_edges"]))}
    with args.out.open('w')as log:
        while time.monotonic()-start<args.seconds:
            step+=1
            if step%4==1:walk=rng.choice(bank)
            hint=set(map(tuple,walk['direct_edges']));groups=defaultdict(list)
            for e in sorted(hint):groups[tuple(p for p,w in poles(e))].append(e)
            pct=rng.choice([.3,.4,.55,.65,.75,.8])
            if step%2:pins={e for edges in groups.values()if rng.random()<pct for e in edges}
            else:pins={e for e in sorted(hint)if rng.random()<pct}
            if len(bank)>1 and step%5==0:
                other=set(map(tuple,rng.choice(bank)['direct_edges']))
                pins={e for e in hint&other if rng.random()<.87}
            if args.smoke:pins=hint.copy()
            s=inc['score']+1 if step%4!=0 else inc['score'];s=inc['score'] if args.smoke else s
            rejected=seen if s==inc['score'] and not args.smoke else ();rec,x=attempt(base,allE,pins,walk['center'],s,args.each,args.solver,hint,rejected);rec['step']=step;print(json.dumps(rec),file=log,flush=True);diag[rec['status']]+=1
            if x:
                walk=x
                literal=frozenset(map(tuple,x['direct_edges']))
                if literal not in seen:
                    bank.append(x);seen.add(literal)
                    with args.out.with_suffix('.pool.jsonl').open('a')as saved:
                        print(json.dumps(x),file=saved)
                if x['score']>inc['score']:inc=x;bank=[x];seen={literal};args.out.with_suffix('.incumbent.json').write_text(json.dumps(x)+'\n');print('new acyclic',x['score'],x['forward'],flush=True)
            if args.smoke:
                assert x is not None and x['score']==89;break
            if inc['score']==100:break
    print('final',inc['score'],step,dict(diag),flush=True)
