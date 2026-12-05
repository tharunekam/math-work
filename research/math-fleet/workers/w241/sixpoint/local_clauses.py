"""Find minimal six-point sign conditions that distinguish a joined hexagon from admissible counterpatterns."""
from itertools import combinations
from pathlib import Path
import json
import sys
from patterns import patterns


def analyze():
    good,summary=patterns();bad=summary["banned_joined_patterns"];allgood=(1<<len(good))-1
    columns=[[sum(1<<i for i,p in enumerate(good) if (p>>v)&1==s) for s in (0,1)] for v in range(20)]
    minimum={};reduced=[];by_length={}
    for n in range(1,6):
        for vs in combinations(range(20),n):
            for signs in set(sum(((p>>v)&1)<<j for j,v in enumerate(vs)) for p in bad):
                lits=tuple(2*v+((signs>>j)&1) for j,v in enumerate(vs))
                if any(tuple(k for k in lits if k!=x) in minimum for x in lits):continue
                compatible=allgood
                for z in lits:compatible&=columns[z//2][z%2]
                if compatible:continue
                # A smaller forbidding proper subset is sufficient to cover this cylinder.
                if any(set(c)<=set(lits) for c in reduced):continue
                hit=sum(1<<j for j,p in enumerate(bad) if all(((p>>(z//2))&1)==(z%2) for z in lits))
                minimum[lits]=hit;reduced.append(lits)
                by_length[n]=by_length.get(n,0)+1
    # This minimizes first the number of translated rules, then their literal count.
    dp={0:(0,0,())}
    for clause,mask in minimum.items():
        for used,(count,size,selected) in list(dp.items()):
            dest=used|mask;option=(count+1,size+len(clause),selected+(clause,))
            if dest not in dp or option[:2]<dp[dest][:2]:dp[dest]=option
    k,size,chosen=dp[(1<<len(bad))-1]
    return {"summary":summary,"minimal_forbidden_counts_by_size":by_length,"cover_size":k,
            "cover_literal_count":size,"cover":chosen,"minimal_clauses":[[cl,hit] for cl,hit in minimum.items()]}


if __name__=="__main__":
    r=analyze();Path(sys.argv[1]).write_text(json.dumps(r,separators=(",",":"))+"\n")
    print({k:v for k,v in r.items() if k not in {"minimal_clauses","summary"}})
