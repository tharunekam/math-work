"""Replay finite low-end cuts and cross-check against a separate bitset search."""
import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
COST = (0,12,8,16,8,12,0,0)

def optimum_bitset(n):
    """Exhaustive search over all admissible subsets, with no deficit pruning."""
    best = 16*(n+1)+1
    def step(i, points, ones, twos, spent):
        nonlocal best
        if i > n:
            best = min(best,spent)
            return
        s = 1 << i
        diagonal = int(i % 2 == 0 and bool(points & (1 << (i//2))))
        old = 2*(int(bool(ones & s)) + 2*int(bool(twos & s))) + diagonal
        if old:
            step(i+1,points,ones,twos,spent+COST[old])
        # Adding i supplies exactly one strict unordered representation at i+a
        # per older a. Two planes record the counts at all sums (including >n).
        fresh = points << i
        if not fresh & ones & twos:
            step(i+1,points|s,ones^fresh,twos^(ones&fresh),spent+COST[old+2])
    step(1,1,0,0,12)
    return best

def validate(binary, n, b):
    r = json.loads(subprocess.check_output([binary,str(n),str(b)],text=True))
    assert r['end']==n and r['budget']==b
    if r['witness']:
        xs=r['points']
        assert xs==sorted(set(xs)) and xs[0]==0 and xs[-1]<=n
        counts=Counter(a+c for a in xs for c in xs)
        assert max(counts.values())<=7 and all(counts[i]>0 for i in range(n+1))
        assert sum(COST[counts[i]] for i in range(n+1))<=b
    return r

def main():
    p=argparse.ArgumentParser();p.add_argument('--full',action='store_true');args=p.parse_args()
    ns=[(8,56),(12,56),(16,56),(18,64),(20,68),(24,76),(28,84),(32,84),(40,100),(48,148),(64,196)]
    with tempfile.TemporaryDirectory() as tmp:
        binary=str(Path(tmp)/'prefix-defect')
        subprocess.run(['c++','-O3','-Wall','-Wextra','-Werror','-std=c++17',
                        str(HERE/'prefix-defect.cpp'),'-o',binary],check=True)
        checks=[]
        for n,opt in ns:
            low=validate(binary,n,opt-4);high=validate(binary,n,opt)
            assert not low['witness'] and high['witness']
            row={'end':n,'minimum':opt,'excluded_budget':low,'attained':high}
            if n<=20:
                assert optimum_bitset(n)==opt
                row['plain_bitset_optimum']=opt
            checks.append(row)
        record={'optima':checks}
        if args.full:
            row=validate(binary,100,288)
            assert not row['witness']
            record['through_100_lower_bound']=292
            record['through_100_search']=row
        print(json.dumps(record,indent=2))

if __name__=='__main__':
    main()
