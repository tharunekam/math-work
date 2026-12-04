"""Exact signed reciprocal tiles up to a specified number of different denominators."""
import collections
import itertools
import json
import math
import pathlib
import subprocess
import tempfile
import time
import argparse

from search import Formula, verify, CADICAL


def tile_library(D,k,odd=False):
    common=math.lcm(*range(1,D+1))
    w={d:common//d for d in range(1,D+1)}
    table=collections.defaultdict(list)
    found=set()
    for sz in range(1,k):
        for ds in itertools.combinations(range(1,D+1,2 if odd else 1),sz):
            value=sum(w[d] for d in ds)
            for other in table.get(value,[]):
                if len(other)+sz>k or not set(other).isdisjoint(ds): continue
                found.add(tuple(sorted((*ds,*(-d for d in other)),key=abs)))
            if sz<=k//2: table[value].append(ds)
    return sorted(found,key=lambda t:(max(map(abs,t)),len(t),t))


def model(L,tiles,reflect,odd_tiles=None,rows_only=False):
    hi_start=L+L%2; hi_finish=L+1-L%2
    if reflect and L%2: raise ValueError("odd-width reflection requires reversing arrows")
    f=Formula(); q=collections.defaultdict(list); data={}
    for twice in range(1,2*L+2):
        if reflect and twice>L+1:break
        odd=twice%2
        if odd and not odd_tiles:continue
        radius=min(twice,2*(L+1)-twice)
        for signs in odd_tiles if odd else tiles:
            scale=1 if odd else 2
            if abs(signs[-1])*scale>radius:break
            for sign in [-1,1]:
                es=[((twice-sign*d*scale)//2,(twice+sign*d*scale)//2) for d in signs]
                if reflect:
                    if twice==L+1:
                        # A center fixed by reflection must cancel with its own reverse.
                        # A self-reflecting selection here would include two-cycles.
                        continue
                    es += [(L+1-a,L+1-b) for a,b in list(es)]
                if any(a in (0,hi_finish) or b in (hi_start,1) for a,b in es): continue
                slots=[(a,0) for a,b in es] + [(b,1) for a,b in es]
                if len(set(slots))<len(slots):continue
                v=f.fresh();data[v]=es
                if not rows_only:
                    for t in slots:q[t].append(v)
    if not rows_only:
        for a in range(L+2):
            if a not in (0,hi_finish):f.exactly_one(q[a,0])
            if a not in (hi_start,1):f.exactly_one(q[a,1])
    return f,data


def go(L,tiles,reflect,seconds,seed,log,k):
    start=time.monotonic()
    def note(**kw):
        kw.update(L=L,seconds=round(time.monotonic()-start,3),seed=seed,reflect=reflect,k=k)
        s=json.dumps(kw);print(s,file=log,flush=True);print(s,flush=True)
    f,data=model(L,tiles,reflect)
    count=0
    note(status='built',tiles=len(data),vars=f.n,clauses=len(f.clauses))
    with tempfile.TemporaryDirectory() as temp:
        cnf=pathlib.Path(temp)/'tile.cnf'
        while True:
            f.save(cnf)
            rem=seconds-(time.monotonic()-start)
            if rem<=0:break
            try:r=subprocess.run([CADICAL,'-q',f'--seed={seed}',str(cnf)],capture_output=True,timeout=rem)
            except subprocess.TimeoutExpired:break
            if r.returncode==20:
                note(status='UNSAT',subtour_rounds=count);return
            if r.returncode!=10:raise RuntimeError(r.stderr)
            sel={int(v) for ln in r.stdout.splitlines() if ln.startswith(b'v ') for v in ln[2:].split() if int(v)>0}
            nxt={a:b for t in data.keys()&sel for a,b in data[t]}
            seen=set();paths=[]
            for top in [L,1]:
                path=[top]
                while path[-1] in nxt:path.append(nxt[path[-1]])
                seen.update(path);paths.append(path)
            leftover=set(range(L+2))-seen
            if not leftover:
                verify(L,paths);note(status='SAT',paths=paths);return
            while leftover:
                v=next(iter(leftover));cy={v};v=nxt[v]
                while v not in cy:cy.add(v);v=nxt[v]
                leftover-=cy
                cut=[t for t,es in data.items() if any(a in cy and b not in cy for a,b in es)]
                f.clauses.append(cut)
            count+=1
    note(status='UNKNOWN',subtour_rounds=count)


if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('sizes',nargs='+',type=int);p.add_argument('--k',default=4,type=int);p.add_argument('--reflect',action='store_true');p.add_argument('--seconds',default=10,type=int);p.add_argument('--seed',default=1,type=int);p.add_argument('--log',required=True)
    args=p.parse_args()
    lib=tile_library(max(args.sizes)//2,args.k)
    print(f'library count {len(lib)}',flush=True)
    with open(args.log,'a') as log:
        for L in args.sizes:go(L,lib,args.reflect,args.seconds,args.seed,log,args.k)
