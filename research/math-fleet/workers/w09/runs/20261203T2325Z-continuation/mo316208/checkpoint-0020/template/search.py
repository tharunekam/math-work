"""Exact two-chain midpoint search. Every UNSAT result is for the full stated model."""
import argparse
import collections
import fractions
import itertools
import json
import math
import os
import pathlib
import subprocess
import tempfile
import time

CADICAL = '/workspace/scratch/993f2fea07fd/lean-env/lean-4.33.1-linux/bin/cadical'


class Formula:
    def __init__(self):
        self.n = 0
        self.clauses = []

    def fresh(self):
        self.n += 1
        return self.n

    def exactly_one(self, items):
        self.clauses.append(items)
        if len(items) <= 6:
            self.clauses.extend([-x, -y] for x, y in itertools.combinations(items, 2))
            return
        last = None
        for x in items[:-1]:
            next_flag = self.fresh()
            self.clauses.append([-x, next_flag])
            if last is not None:
                self.clauses.extend([[-last, next_flag], [-last, -x]])
            last = next_flag
        self.clauses.append([-last, -items[-1]])

    def save(self, filename):
        with open(filename, 'w') as out:
            out.write(f'p cnf {self.n} {len(self.clauses)}\n')
            for clause in self.clauses:
                out.write(' '.join(map(str, clause)) + ' 0\n')


def moduli(weights, common):
    rem = common
    result = []
    p = 2
    while rem != 1:
        q = 1
        while rem % p == 0:
            q *= p
            rem //= p
        if q > 1:
            result.append(q)
        p += 1
    # Congruences modulo common force the reciprocal sum to be an integer.
    # This extra modulus exceeds the harmonic sum and is coprime to common.
    r = 2
    while r * common <= sum(weights.values()) or math.gcd(r, common) != 1:
        r += 1
    return result + [r]


def layers(ds, options, co, mod):
    forward = [{0}]
    for d in ds:
        forward.append({(v+s*co[d]) % mod for v in forward[-1] for s in options[d]})
    back = [None] * (len(ds)+1)
    back[-1] = {0}
    for i in reversed(range(len(ds))):
        d = ds[i]
        back[i] = {(v-s*co[d]) % mod for v in back[i+1] for s in options[d]}
    return [a & b for a,b in zip(forward,back)]


def simplify(options, mods, co):
    while True:
        changed = False
        for m in mods:
            ds = [d for d in options if co[d] % m and len(options[d]) > 1]
            states = layers(ds, options, co, m)
            for i,d in enumerate(ds):
                allowed = {s for s in options[d] if any((v+s*co[d]) % m in states[i+1] for v in states[i])}
                if allowed != options[d]:
                    options[d] = allowed
                    changed = True
        if not changed:
            return


def encode_residue(f, options, edges, co, mod):
    ds = [d for d in options if co[d] % mod and len(options[d]) > 1]
    if not ds:
        return
    states = layers(ds, options, co, mod)
    var = [{v: f.fresh() for v in row} for row in states]
    f.clauses.append([var[0][0]])
    for i,d in enumerate(ds):
        for v, u in var[i].items():
            for s in options[d]:
                if s:
                    cond = [-edges[d,s]]
                else:
                    cond = [edges[d,sign] for sign in options[d] if sign]
                w = (v+s*co[d]) % mod
                after = [var[i+1][w]] if w in var[i+1] else []
                f.clauses.append([-u] + cond + after)


def build(L):
    f = Formula()
    arcs = {}
    incoming = collections.defaultdict(list)
    outgoing = collections.defaultdict(list)
    for c in range(1,L+1):
        D = min(c, L+1-c)
        options = {}
        for d in range(1,D+1):
            options[d] = {0}
            for sign in [1,-1]:
                a,b = c-sign*d,c+sign*d
                if a not in (0,L+1) and b not in (1,L):
                    options[d].add(sign)
        common = math.lcm(*range(1,D+1))
        co = {d:common//d for d in options}
        mods = moduli(co,common)
        simplify(options,mods,co)
        edges = {}
        for d, signs in options.items():
            for s in sorted(signs-{0}):
                a,b = c-s*d,c+s*d
                v = f.fresh()
                arcs[a,b] = edges[d,s] = v
                incoming[b].append(v)
                outgoing[a].append(v)
            if len(signs) == 3:
                f.clauses.append([-edges[d,1], -edges[d,-1]])
        for m in mods:
            encode_residue(f,options,edges,co,m)
    for i in range(L+2):
        if i not in (0,L+1):
            f.exactly_one(outgoing[i])
        if i not in (1,L):
            f.exactly_one(incoming[i])
    return f,arcs


def verify(L, chains):
    assert chains[0][0]==L+(L%2) and chains[0][-1]==0 and chains[1][0]==1 and chains[1][-1]==L+1-(L%2)
    assert sorted(chains[0]+chains[1])==list(range(L+2))
    sums=collections.defaultdict(fractions.Fraction)
    for chain in chains:
        for a,b in zip(chain,chain[1:]):
            sums[a+b] += fractions.Fraction(1,a-b)
    assert all(v==0 for v in sums.values())


def go(L, seconds, seed, log):
    start=time.monotonic()
    def note(**k):
        k.update(L=L,seconds=round(time.monotonic()-start,3),seed=seed)
        line=json.dumps(k)
        print(line, file=log,flush=True)
        print(line,flush=True)
    f,arcs=build(L)
    note(status='built',vars=f.n,clauses=len(f.clauses),arcs=len(arcs))
    count=0
    with tempfile.TemporaryDirectory() as temp:
        cnf=pathlib.Path(temp)/'model.cnf'
        while time.monotonic()-start<seconds:
            f.save(cnf)
            rem=seconds-(time.monotonic()-start)
            if rem<=0:break
            try:
                run=subprocess.run([CADICAL,'-q',f'--seed={seed}',str(cnf)],timeout=rem,capture_output=True)
            except subprocess.TimeoutExpired:break
            if run.returncode==20:
                note(status='UNSAT',subtour_rounds=count)
                return
            if run.returncode!=10:
                raise RuntimeError((run.returncode,run.stderr[-200:]))
            chosen={int(v) for ln in run.stdout.splitlines() if ln.startswith(b'v ') for v in ln[2:].split() if int(v)>0}
            nxt={a:b for (a,b),v in arcs.items() if v in chosen}
            paths=[]
            seen=set()
            for top in [L,1]:
                path=[top]
                while path[-1] in nxt:
                    path.append(nxt[path[-1]])
                    assert path[-1] not in path[:-1]
                seen.update(path);paths.append(path)
            leftover=set(range(L+2))-seen
            if not leftover:
                verify(L,paths)
                note(status='SAT',paths=paths)
                return
            while leftover:
                first=next(iter(leftover));cycle={first};v=nxt[first]
                while v!=first:
                    cycle.add(v);v=nxt[v]
                leftover-=cycle
                f.clauses.append([i for (a,b),i in arcs.items() if a in cycle and b not in cycle])
                f.clauses.append([i for (a,b),i in arcs.items() if a not in cycle and b in cycle])
            count+=1
    note(status='UNKNOWN',subtour_rounds=count)


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('sizes',nargs='+',type=int)
    parser.add_argument('--seconds',type=float,default=15)
    parser.add_argument('--seed',type=int,default=1)
    parser.add_argument('--log',required=True)
    args=parser.parse_args()
    with open(args.log,'a') as log:
        for L in args.sizes:
            assert L%2==0 and L>=2
            go(L,args.seconds,args.seed,log)
