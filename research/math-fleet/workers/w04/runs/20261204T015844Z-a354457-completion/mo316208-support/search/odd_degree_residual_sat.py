"""Pure SAT zero-residue BDDs for exact degree restoration around the checked partial 99."""
from pathlib import Path
from math import gcd,lcm
from functools import cache
from collections import defaultdict
from threading import Timer
from itertools import combinations
import argparse,json,random,time
from direct_long import poles,local_bad
from paired_cap import geometry
from translated_sat import cycle_sets
from three_bridge import pole_table
from pysat.card import CardEnc,EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

def compute(kept,rows,secs,solver_name):
    C,prefix,bulk,O,I,_=geometry(True,False)
    fixed=[e for j in kept for e in rows[j]];O=set(O)-{a for a,b in fixed};I=set(I)-{b for a,b in fixed}-{143}
    Oh={a for a in O if a>=0};Ih={b for b in I if b>=0}
    E={(a,b)for a in O for b in I if a!=b and max(a,b)>=0};T=defaultdict(dict)
    for e in sorted(E):
        for p,fr in poles(e):T[p][e]=fr
    while 1:
        bad=set();tabs=[]
        for p,ws in T.items():
            w={e:v for e,v in ws.items()if e in E}
            if not w:continue
            L=lcm(*(v.denominator for v in w.values()));w={e:int(L*v)for e,v in w.items()}
            bad|=local_bad(w,L,True);tabs.append(w)
        if not bad:break
        E-=bad
    pool=IDPool();one=pool.id();cnf=[[one]]
    var={e:pool.id()for e in sorted(E)};out=defaultdict(list);inc=defaultdict(list)
    def amo(vs):
        if len(vs)>1:cnf.extend(CardEnc.atmost(vs,1,vpool=pool,encoding=EncType.seqcounter).clauses)
    def exactly(vs):cnf.append(vs);amo(vs)
    for (a,b),v in var.items():
        out[a].append(v);inc[b].append(v)
        if a<b and (b,a)in var:cnf.append([-v,-var[b,a]])
    catalog=json.loads((Path(__file__).parent/'C181-odd-arms.json').read_text());extra_flags={};center=next(a for a,b in fixed if b==-2)
    for arm in catalog:
        if center not in arm['mandatory_centers']:continue
        es=tuple(map(tuple,arm['edges']))
        if any((a>=0 and a not in Oh)or(b>=0 and b not in Ih)for a,b in es):continue
        v=pool.id();extra_flags[es]=v
        for a,b in es:out[a].append(v);inc[b].append(v)
    if not extra_flags:return {'kept':kept,'status':'NO_ODD_ARM'},None
    cnf.append(list(extra_flags.values()))
    for a in {a for es in extra_flags for a,b in es if a<0}:amo(out[a])
    for b in {b for es in extra_flags for a,b in es if b<0}:amo(inc[b])
    sinks={a:pool.id()for a in Oh};holes={a:pool.id()for a in Oh&Ih};lowholes={a:pool.id()for a in O&I if a<0}
    exactly(list(sinks.values()));amo(list(lowholes.values()))
    for a in sorted(O):
        vs=out[a]+([holes[a]]if a in holes else[])+([sinks[a]] if a in sinks else[])+([lowholes[a]]if a in lowholes else[])
        if a>=0:exactly(vs)
        else:amo(vs)
    for b in sorted(I):
        vs=inc[b]+([holes[b]]if b in holes else[])+([lowholes[b]]if b in lowholes else[])
        if b>=0:exactly(vs)
        else:amo(vs)
    x=-one
    for y in [*holes.values(),*lowholes.values()]:
        z=pool.id();cnf.extend([[-x,-y,-z],[x,y,-z],[x,-y,z],[-x,y,z]]);x=z
    cnf.append([-x])
    total_states=0
    for ws in tabs:
        left=list(ws);ordered=[]
        while len(left)>1:
            g=gcd(*(ws[e]for e in left));candidates=[]
            for prime in (2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131):
                batch=[e for e in left if (ws[e]//g)%prime]
                if 0<len(batch)<len(left):candidates.append(batch)
            if not candidates:break
            batch=min(candidates,key=len);ordered.extend(sorted(batch,key=lambda e:-abs(ws[e])));S=set(batch);left=[e for e in left if e not in S]
        ordered+=sorted(left,key=lambda e:-abs(ws[e]))
        n=len(ordered);lo=[0]*(n+1);hi=lo.copy();G=lo.copy()
        for i in reversed(range(n)):
            d=ws[ordered[i]];lo[i]=lo[i+1]+min(d,0);hi[i]=hi[i+1]+max(d,0);G[i]=gcd(G[i+1],d)
        @cache
        def bdd(i,r):
            if i==n:return one if r==0 else -one
            if not lo[i]<=r<=hi[i] or r%G[i]:return -one
            e=ordered[i];v=var[e];a=bdd(i+1,r);b=bdd(i+1,r-ws[e])
            if a==b:return a
            z=pool.id();cnf.extend([[-z,v,a],[-z,-v,b],[z,v,-a],[z,-v,-b]]);return z
        cnf.append([bdd(0,0)]);total_states+=bdd.cache_info().currsize;bdd.cache_clear()
    stats={'kept':kept,'flags':len(E),'odd_arms':len(extra_flags),'variables':pool.top,'clauses':len(cnf),'bdd_states_evaluated':total_states}
    with Solver(name=solver_name,bootstrap_with=cnf)as solver:
        watch=Timer(secs,solver.interrupt);watch.start()
        try:ans=solver.solve_limited(expect_interrupt=True)
        finally:watch.cancel()
        stats['status']='SAT' if ans else 'UNSAT' if ans is False else 'UNKNOWN';stats.update(solver.accum_stats())
        if ans:
            yes={x for x in solver.get_model()if x>0};chosen=[e for e,v in var.items()if v in yes]+[e for es,v in extra_flags.items()if v in yes for e in es];sink=next(a for a,v in sinks.items()if v in yes);spare=[a for a,v in holes.items()if v in yes];dig=[]
            for a,v in lowholes.items():
                if v in yes:
                    b=spare.pop();dig.extend([(a,b),(b,a)])
            assert len(spare)%2==0
            for a,b in zip(spare[::2],spare[1::2]):dig.extend([(a,b),(b,a)])
            cap=prefix+fixed+chosen+dig
            assert not pole_table(cap)
            assert len({a for a,b in cap})==len({b for a,b in cap})==len(cap)
            assert Oh-{a for a,b in chosen+dig}=={sink} and not Ih-{b for a,b in chosen+dig}
            assert sum(b<0 for a,b in fixed+chosen+dig)==sum(a<0 for a,b in fixed+chosen+dig)+1
            cycles=cycle_sets(bulk+cap)
            return stats,{'C':C,'source':143,'sink':sink,'score':100,'edges':cap,'cycle_sizes':[len(x)for x in cycles],'digons':dig,'residual':chosen,'kept_rows':kept}
    return stats,None

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--folder',type=Path,required=True);ap.add_argument('--out',type=Path,required=True);ap.add_argument('--each',type=int,default=8);ap.add_argument('--total',type=int,default=180);ap.add_argument('--solver',default='g4');ap.add_argument('--seed',default=990,type=int);a=ap.parse_args()
    core=json.loads((a.folder/'verified941.json').read_text())['selected_rows'];rows=[];types=[]
    for line in (a.folder/'rows.txt').read_text().splitlines()[1:]:
        typ,n,*xs=map(int,line.split());rows.append(list(zip(xs[::2],xs[1::2])));types.append(typ)
    start=time.monotonic();rng=random.Random(a.seed)
    with a.out.open('w')as f:
        for count in range(4):
            choices=list(combinations((j for j in core if types[j]!=1),count));rng.shuffle(choices)
            for drop in choices:
                if time.monotonic()-start>a.total:raise SystemExit(0)
                stats,w=compute([i for i in core if i not in drop],rows,a.each,a.solver);print(json.dumps(stats),file=f,flush=True)
                if w:a.out.with_suffix('.full.json').write_text(json.dumps(w)+'\n');print('FULL DEGREE',w['cycle_sizes'],flush=True);raise SystemExit(0)
