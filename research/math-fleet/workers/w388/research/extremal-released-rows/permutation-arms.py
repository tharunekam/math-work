"""Compare tight-family averaged arms with one-point repairs from the same fixed phase."""
import hashlib,itertools,json,math,sys
from collections import Counter
from pathlib import Path
from ancestry import read_table

def tight_families(primes,row,h):
    owners = [tuple(i for i,(p,a) in enumerate(zip(primes,row)) if z%p==a) for z in range(1,h+1)]
    assert all(owners)
    private = {i:[] for i in range(len(primes))}
    for z,hits in enumerate(owners,1):
        if len(hits)==1: private[hits[0]].append(z)
    singles=[i for i in private if len(private[i])==1]
    forbidden=[set(x) for x in owners if len(x)>1 and all(i in singles for i in x)]
    for k in range(2,len(singles)+1):
        for rs in itertools.combinations(singles,k):
            if all(not e.issubset(rs) for e in forbidden):
                yield rs,tuple(private[i][0] for i in rs)
def rook_miss_numerator(t,requests):
    # Number of permutations missing every request. Multiply by t! to use integer arithmetic.
    counts=Counter(requests)
    poly=[1]
    for c in counts.values():
        poly.append(0)
        for h in range(len(poly)-1,0,-1):
            poly[h]+=c*poly[h-1]
    return sum((-1)**h * a * math.factorial(t-h) for h,a in enumerate(poly))
def compare(path):
    rows=[];best=None;total=Counter();tested=0;site_tests=0
    for ps,H,phases in read_table(path):
        gain=Counter();top=0
        for i,row in enumerate(phases,1):
            family=[]
            for rs,sites in tight_families(ps,row,H):
                maps=[{s%ps[j]:n for n,s in enumerate(sites)}for j in rs]
                assert all(len(v)==len(rs) for v in maps)
                family.append((rs,maps,math.factorial(len(rs)),0))
            targets=[1,2,3,5,8]
            fixed={};expected={};miss=0;z=H
            while len(expected)<len(targets):
                z+=1
                oldhits=set(j for j,(p,a) in enumerate(zip(ps,row)) if z%p==a)
                miss+=not oldhits
                min_n,min_d=miss,1
                for j,(rs,maps,den,acc) in enumerate(family):
                    if oldhits.issubset(rs):
                        requests=[mp[z%ps[q]]for q,mp in zip(rs,maps) if z%ps[q] in mp]
                        val=rook_miss_numerator(len(rs),requests)
                        assert 0<=val<=den
                        acc+=val;family[j]=(rs,maps,den,acc);site_tests+=1
                    if acc*min_d<min_n*den:min_n,min_d=acc,den
                for r in targets:
                    if r not in fixed and miss>r:fixed[r]=z-H-1
                    if r not in expected and min_n>=(r+1)*min_d:expected[r]=z-H-1
            for r in targets:
                delta=expected[r]-fixed[r];assert delta>=0
                gain[str(delta)]+=1;total[str(delta)]+=1;tested+=1
                if best is None or delta>best['gain']:
                    best=dict(prime=ps[-1],phase=i,released_budget=r,fixed_extension=fixed[r],guaranteed_extension=expected[r],gain=delta)
                top=max(top,delta)
        rows.append(dict(prime=ps[-1],phases=len(phases),positive_cases=sum(c for k,c in gain.items()if int(k)>0),max_gain=top))
    return dict(table='https://arxiv.org/src/1611.03310v2/anc/remainders.txt',sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
        cases=tested,rook_board_evaluations=site_tests,gain_histogram=dict(sorted(total.items(),key=lambda x:int(x[0]))),best=best,cutoffs=rows)
if __name__=='__main__':print(json.dumps(compare(Path(sys.argv[1])),indent=2))
