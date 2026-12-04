"""Count signed-binary residues lacking <=budget digits of either sign.

F(n) is the Pareto frontier of positive/negative counts of exact signed
expansions of n. Carries and cancellation allow digits in {-1,0,1}.
F(2n)=F(n), while F(2n+1) is the frontier of (1,0)+F(n) and
(0,1)+F(n+1). The F(1) self-loop is dominated by its one-positive proof.
Truncating counts above the nonnegative budget is safe under all transitions.
The pair state (F(n),F(n+1)) therefore has an exact binary word automaton.
"""
from collections import defaultdict
from functools import lru_cache
from pathlib import Path
import argparse
import hashlib
import json
import time


def count_words(budget, width, cap):
    @lru_cache(None)
    def children(state):
        A, B = state
        candidates = sorted({(p+1,n) for p,n in A if p<budget}
                          | {(p,n+1) for p,n in B if n<budget})
        C=[]
        min_n=budget+1
        for p,n in candidates:
            if n<min_n:
                C.append((p,n)); min_n=n
        C=tuple(C)
        return (A,C),(C,B)

    state=(((0,0),),((1,0),))
    counts={state:1}
    rows=[]
    start=time.monotonic()
    for l in range(1,width+1):
        nxt=defaultdict(int)
        for st,n in counts.items():
            for child in children(st):nxt[child]+=n
        counts=nxt
        assert sum(counts.values())==1<<l
        bad=sum(n for (A,B),n in counts.items() if not A)
        row={'width':l,'bad':str(bad),'states':len(counts),'elapsed_seconds':time.monotonic()-start}
        rows.append(row)
        print(json.dumps({'budget':budget,**row}),flush=True)
        if len(counts)>cap:
            return rows,False
    return rows,True


def main():
    ap=argparse.ArgumentParser();ap.add_argument('--budget',type=int,required=True)
    ap.add_argument('--width',type=int,default=60);ap.add_argument('--state-cap',type=int,default=1000000)
    args=ap.parse_args();assert args.budget>=1
    rows,done=count_words(args.budget,args.width,args.state_cap)
    out={'scope':'exact signed-residue counts; no corridor or root conclusion',
         'budget_per_sign':args.budget,'requested_width':args.width,'completed':done,
         'exact_through_width':rows[-1]['width'],'rows':rows,
         'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
    dest=Path(__file__).with_name(f'exact-bad-budget-{args.budget}.json')
    dest.write_text(json.dumps(out,indent=2)+'\n')


if __name__=='__main__':main()
