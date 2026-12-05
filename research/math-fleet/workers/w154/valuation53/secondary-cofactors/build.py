"""Select irredundant divisibility exclusions and store their prime certificates."""
import json
from itertools import groupby
from math import prod
from pathlib import Path
from collections import deque, defaultdict
from itertools import combinations
import sympy

root=Path(__file__).resolve().parent
Q = 970157363036161

def candidates(seed):
    # All arcs go to smaller odd primes. Each vertex needs only one path
    # from the seed, but every possible supplier of a square must be retained.
    paths = {seed: [seed]}
    supplies = defaultdict(list)
    todo = deque([seed])
    answers = []
    while todo:
        p = todo.popleft()
        for r, m in sympy.factorint(p+1).items():
            r = int(r)
            if r in (2, 53, Q):
                continue
            if r not in paths:
                paths[r] = paths[p] + [r]
                todo.append(r)
            if m > 1:
                answers.append(([paths[p]],r))
            supplies[r].append(p)
    for r, parents in supplies.items():
        for a,b in combinations(parents, 2):
            answers.append(([paths[a],paths[b]],r))
    def cost(candidate):
        ps, r = candidate
        used = set().union(*ps) - {seed}
        return (sum(p > 2_000_000 for p in used),len(used),len(ps),sum(p.bit_length() for p in used),r)
    return min(answers,key=cost)




def choose(hits):
    result=[]
    for d,group in groupby(sorted(hits),lambda row:row[0]):
        if any(d%row['d']==0 for row in result):continue
        options=[]
        for _,p in group:
            try:paths,r=candidates(p)
            except ValueError:continue
            vals=set().union(*paths)|{r};score=(len(vals),sum(q.bit_length() for q in vals),p)
            options.append((score,{'d':d,'seed':p,'paths':paths,'terminal':r}))
        if options:result.append(min(options,key=lambda pair:pair[0])[1])
    return result


def certificate():
    rows=[];lucas={}
    hits_by_level = defaultdict(set)
    for name in ("hits.jsonl", "pure.jsonl", "pure48-49.jsonl", "pure50-80.jsonl"):
        for line in (root/name).read_text().splitlines():
            item = json.loads(line)
            hits_by_level[item["k"]].update(tuple(row) for row in item["hits"])
    for log in sorted(root.glob("*.log")):
        for line in log.read_text().splitlines():
            k, d, seed = map(int, line.split())
            if sympy.isprime(seed) and pow(Q, (1 << k)*d, seed) == seed-1:
                hits_by_level[k].add((d,seed))
    for k, available in sorted(hits_by_level.items()):
        rows.extend({"k":k, **row} for row in choose(available))
    def prove(p):
        if p<30000 or p in lucas:return
        factors=sorted((int(v),int(e)) for v,e in sympy.factorint(p-1).items());g=int(sympy.primitive_root(p))
        for r,_ in factors:prove(r)
        assert prod(r**a for r,a in factors)==p-1 and pow(g,p-1,p)==1
        lucas[p]={'g':g,'factors':factors}
    for row in rows:
        for p in set().union(*row['paths'])|{row['terminal']}:prove(p)
    return {'base':Q,'exceptional_primes':[53,Q],'rows':rows,'lucas':lucas}


if __name__=='__main__':
    data=certificate();(root/'certificate.json').write_text(json.dumps(data,indent=2)+'\n')
    for k,group in groupby(data['rows'],lambda r:r['k']):print(k,[r['d'] for r in group]);
