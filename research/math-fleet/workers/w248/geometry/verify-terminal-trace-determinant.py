"""Reconstruct sparse terminal markings from two trace tables and determinant one."""
from pathlib import Path
from collections import Counter,defaultdict
import argparse
import json
from runpy import run_path

base = run_path(str(Path(__file__).with_name('verify-terminal-trace.py')))
EXACT_CASES = {39,47,51,865,1051,1107}


def candidates(n, tc, ty):
    by_trace = defaultdict(list)
    for t,y in ty:
        by_trace[t].append(y)
    roots = {}
    possible = set()
    for t,c in tc:
        if t not in roots:
            roots[t] = defaultdict(list)
            for a in range(n):
                roots[t][(a*(t-a)) % n].append(a)
        for y in by_trace[t]:
            b=(y+c) % n
            for a in roots[t][(1+b*c) % n]:
                possible.add((a,b,c,(t-a) % n))
    seen = set()
    orbits=[]
    for a,b,c,d in sorted(possible):
        if (a,b,c,d) in seen:
            continue
        flips=[1] if c==0 and a in (1,n-1) else [1,-1]
        orbit={tuple(e*x % n for x in g) for e in flips for g in
               [(a,b,c,d),(d,-b,-c,a),(a,-b,-c,d),(d,b,c,a)]}
        seen.update(orbit)
        if orbit <= possible:
            orbits.append(orbit)
    counts=dict({(0,t,c):v for (t,c),v in tc.items()} |
                {(1,t,y):v for (t,y),v in ty.items()})
    weights={k:Counter() for k in counts}
    for j,orbit in enumerate(orbits):
        for a,b,c,d in orbit:
            t=(a+d) % n
            weights[0,t,c][j]+=1
            weights[1,t,(b-c)%n][j]+=1
    return orbits, [(weights[k],target) for k,target in counts.items()]


def propagate(state, constraints):
    while True:
        changed=False
        for weights,target in constraints:
            need=target-sum(v for i,v in weights.items() if state[i]==1)
            pending=[(i,v) for i,v in weights.items() if state[i]<0]
            available=sum(v for _,v in pending)
            if not 0<=need<=available:
                return False
            for i,v in pending:
                if v>need:
                    state[i]=0
                elif v>available-need:
                    state[i]=1
                else:
                    continue
                changed=True
        if not changed:
            return True


def verified_bound(n,tc,ty,trace_lower):
    orbits,constraints=candidates(n,tc,ty)
    state=[-1]*len(orbits)
    assert propagate(state,constraints)
    certain=set().union(*(s for s,x in zip(orbits,state) if x==1))
    possible=set().union(*(s for s,x in zip(orbits,state) if x!=0))
    boundary=set()
    for a,b,c,d in certain:
        for v in [(a,b+a,c,d+c),(a,b-a,c,d-c),(b,-a,d,-c),(-b,a,-d,c),
                  (a+c,b+d,c,d),(a-c,b-d,c,d),(-c,-d,a,b),(c,d,-a,-b)]:
            boundary.add(tuple(x%n for x in v))
    lower=max(trace_lower,len(boundary-possible))
    result=dict(n=n,terminal=sum(tc.values()),forced=len(certain),possible=len(possible),certified=lower)
    if n not in EXACT_CASES:
        return result
    sizes=[]
    def visit(values):
        if not propagate(values,constraints):
            return
        if -1 not in values:
            chosen=set().union(*(s for s,x in zip(orbits,values) if x))
            assert base['profiles'](n,chosen)==(tc,ty)
            sizes.append(base['actual_exterior'](n,chosen))
            return
        j=values.index(-1)
        for value in (0,1):
            child=values.copy()
            child[j]=value
            visit(child)
    visit(state.copy())
    assert sizes
    result.update(candidates=len(sizes),min_exterior=min(sizes),max_exterior=max(sizes))
    result['certified']=max(lower,min(sizes))
    return result


def main():
    p=argparse.ArgumentParser()
    p.add_argument('--compact',type=Path)
    p.add_argument('--input-root',type=Path,default=Path(__file__).resolve().parents[1]/'enumeration')
    opts=p.parse_args()
    source=json.loads(opts.compact.read_text()) if opts.compact else base['inputs'](opts.input_root)
    rows=[]
    for n,matrices,pred in source:
        tc,ty=base['profiles'](n,matrices)
        basic=base['trace_certificate'](n,tc,ty)['certified']
        q=verified_bound(n,tc,ty,basic)
        assert q['certified']<=base['actual_exterior'](n,matrices)
        assert q['certified']>=2*q['terminal']
        rows.append(q)
    assert len(rows)==363
    def summarize(group):
        return dict(levels=len(group),unique=sum(r['forced']==r['possible']==r['terminal'] for r in group),
                    double=sum(r['certified']>=2*r['terminal'] for r in group),
                    triple=sum(r['certified']>=3*r['terminal'] for r in group))
    result=dict(archived=summarize(rows[:187]),independent=summarize(rows[187:]),
                exhaustive=[r for r in rows if r['n'] in EXACT_CASES],
                independent_heavy=[r for r in rows if r['n'] in (1115,1135,1151)])
    expected=Path(__file__).with_name('terminal-trace-determinant-results.json')
    if expected.exists():
        assert result==json.loads(expected.read_text())
    print(json.dumps(result,indent=2))


if __name__=='__main__':
    main()
