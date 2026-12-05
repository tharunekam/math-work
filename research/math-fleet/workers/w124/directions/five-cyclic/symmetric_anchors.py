"""All STS anchor placements preserved by a chosen subgroup; all point labels are free."""
from collections import Counter
from itertools import combinations
from functools import lru_cache
from pathlib import Path
import argparse,json
from automorphisms import group_order
from quotients import derive
from anchors import solve

def placements(B,p):
    def move(m):return sum(1<<p[i] for i in range(13) if m>>i&1)
    bi={b:i for i,b in enumerate(B)};assert len(bi)==26
    pairs={t:i+26 for i,t in enumerate(combinations(range(13),2))}
    unassigned={(r,sum(1<<i for i in triple)) for r,b in enumerate(B)
                for triple in combinations((i for i in range(13) if b>>i&1),3)}
    options=[]
    while unassigned:
        v=min(unassigned);orb=[]
        while v in unassigned:
            orb.append(v);unassigned.remove(v)
            r,t=v;v=bi[move(B[r])],move(t)
        assert v==orb[0]
        keys=[x for r,t in orb for x in [r]+[pairs[ij] for ij in combinations((i for i in range(13) if t>>i&1),2)]]
        if len(set(keys))!=len(keys):continue
        options.append((sum(1<<c for c in keys),orb))
    bykey=[[] for _ in range(104)]
    for v,(keys,orb) in enumerate(options):
        while keys:
            k=keys&-keys;keys-=k;bykey[k.bit_length()-1].append(v)
    selected=[0]*26
    def rec(left):
        if not left:yield tuple(selected);return
        rem=left;best=None
        while rem:
            k=rem&-rem;rem-=k
            av=[v for v in bykey[k.bit_length()-1] if left&options[v][0]==options[v][0]]
            if not av:return
            if best is None or len(av)<len(best):best=av
            if len(av)==1:break
        for v in best:
            for r,t in options[v][1]:selected[r]=t
            yield from rec(left^options[v][0])
    yield from rec((1<<104)-1)

def main():
    p=argparse.ArgumentParser();p.add_argument('--index',type=int,default=0);p.add_argument('--length',type=int,default=487);args=p.parse_args()
    mats=[[int(t,16) for t in l.split()] for l in Path(__file__).with_name('had28.txt').read_text().splitlines()]
    groupfile=Path('automorphisms.jsonl')
    groups=[json.loads(line) for line in groupfile.read_text().splitlines()]
    for g in groups[args.index:args.index+args.length]:
        idx=g['matrix'];B=derive(mats[idx],0,1,0)
        seen=set();counts=Counter();statuses=Counter();ranks=Counter();projective=0
        eligible=[p for p in g['prime_generators'] if (group_order(p),sum(i==v for i,v in enumerate(p))) in [(2,1),(2,3),(3,1),(13,0)]]
        for p in eligible:
            for T in placements(B,p):
                counts[group_order(p)]+=1
                if T in seen:continue
                seen.add(T);status,rank,vec,D=solve(B,T);statuses[status]+=1;ranks[rank]+=1;projective+=vec
                if D:Path(f'verified-sym-{idx}-{len(seen)}.json').write_text(json.dumps(D)+'\n')
        print(json.dumps(dict(matrix=idx,order=g['order'],representatives=len(eligible),placements_by_prime=counts,distinct_checked=len(seen),outcomes=statuses,ranks=ranks,projective_vectors=projective),separators=(',',':')),flush=True)
if __name__=='__main__':main()
