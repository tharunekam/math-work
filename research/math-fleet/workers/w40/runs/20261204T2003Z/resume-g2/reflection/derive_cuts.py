"""Learn globally reusable geometric clauses from the unit-refutable reflected cells."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path

p=argparse.ArgumentParser(description=__doc__)
for name in ("cnf","assumptions","chains","reversal","out"):p.add_argument(name,type=Path)
a=p.parse_args();a.out.mkdir(exist_ok=True,parents=True)
rev=[0]+list(map(int,a.reversal.read_text().split()))
def turn(l):return rev[abs(l)]*(1 if l>0 else -1)
def key(xs):return tuple(sorted(xs))
clauses=[tuple(map(int,s.split()[:-1])) for s in a.cnf.read_text().splitlines() if s and s[0] not in 'cp']
idx={key(c):i for i,c in enumerate(clauses)}
assert len(clauses)==len(idx)
rotated=[idx[key(turn(l) for l in c)] for c in clauses]
inp={tuple(s.split()[:2]):list(map(int,s.split()[2:])) for s in a.assumptions.read_text().splitlines()}
cuts={}
def recover(units,chain):
    dep={x:{x} for x in units}
    for j,i in enumerate(chain):
        c=clauses[i]
        assert all(l not in dep for l in c)
        openlit=[l for l in c if -l not in dep]
        needs=set().union(*(dep[-l] for l in c if -l in dep))
        if j==len(chain)-1:
            assert not openlit
            return key(-l for l in needs)
        assert len(openlit)==1
        dep[openlit[0]]=needs
def replay(cut,hints):
    state={-l for l in cut}
    for k,i in enumerate(hints):
        c=clauses[i]
        assert not any(l in state for l in c)
        unforced=[l for l in c if -l not in state]
        if k+1==len(hints):assert not unforced
        else:
            assert len(unforced)==1
            state.add(unforced[0])
for line in a.chains.read_text().splitlines():
    n,m,flag,*steps=line.split()
    if flag!="closed":continue
    hints=list(map(int,steps));cut=recover(inp[n,m],hints)
    for c,h in [(cut,hints),(key(turn(l) for l in cut),[rotated[i] for i in hints])]:
        if c not in cuts or len(h)<len(cuts[c]):
            replay(c,h);cuts[c]=h
ordered=sorted(cuts,key=lambda c:(len(c),len(cuts[c]),c))
minimal=[]
for c in ordered:
    if not any(set(d)<=set(c) for d in minimal):minimal.append(c)
data={"source_cnf_sha256":sha256(a.cnf.read_bytes()).hexdigest(),"original_pair_chains_sha256":sha256(a.chains.read_bytes()).hexdigest(),"distinct":len(cuts),"minimal":len(minimal),
      "width_histogram":dict(Counter(map(len,minimal))),"unit_reason_uses":sum(len(cuts[c]) for c in minimal),
      "clauses_and_zero_based_RUP_hints":[[list(c),cuts[c]] for c in minimal]}
(a.out/"learned-cuts.json").write_text(json.dumps(data,separators=(',',':'))+'\n')
(a.out/"augmented.cnf").write_text("p cnf 1040 "+str(len(clauses)+len(minimal))+"\n"+''.join(' '.join(map(str,c))+' 0\n' for c in [*clauses,*minimal]))
print({k:v for k,v in data.items() if k!='clauses_and_zero_based_RUP_hints'})
