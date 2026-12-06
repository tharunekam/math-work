"""Compare constructive separation bounds for interleaved runs of one Sidon ruler."""
from sympy import nextprime
from band_rulers import target, ruler, greedy_seed


def in_band(first, last, p, prior):
    # At most one initial run can use the increasing square residues before their first wrap.
    # All subsequent marks of any block are kept in a single residue class of index modulo step.
    need = (prior + p - 1) // (2*p) + 1 if prior >= p else 1
    while (2 * need - 1) * p + 1 > prior and need > 1 and (2 * need - 3) * p + 1 > prior:
        need -= 1
    if need > 8:
        return None
    for use_initial in [False, True]:
        assigned = []
        start = first
        seedlen = 0
        if use_initial:
            seedlen = target(first)
            if (seedlen-1)**2 >= p or 2*p+1 <= prior or ruler(p,seedlen-1) >= 1 << first:
                continue
            assigned.append((first,0,1,seedlen)); start += 1
        free = [seedlen + t for t in range(need)]
        # Bin pack longest blocks first; then assign ordered index runs within each bin.
        buckets = [[] for _ in free]
        for j in range(last,start-1,-1):
            t=min(range(need),key=free.__getitem__)
            buckets[t].append(j); free[t]+=need*target(j)
        for t,b in enumerate(buckets):
            pos=seedlen + t
            for j in reversed(b):
                assigned.append((j,pos,need,target(j)))
                pos+=need*target(j)
        width=prior
        for j,offset,step,k in sorted(assigned):
            end=offset+step*(k-1)
            span=ruler(p,end)-ruler(p,offset)
            if end>=p or span>=1<<j: break
            width=max(width,span)
        else:
            return width, sorted(assigned)
    return None


def optimize(limit):
    n=[target(j) for j in range(limit+1)]
    cost={}; route={}
    width=0
    for j,b in enumerate(greedy_seed(28)):
        width=max(width,b[-1]-b[0]); cost[j]=width; route[j]=('seed',j)
    for first in range(1,limit+1):
        if first-1 not in cost: continue
        prior=cost[first-1]; total=0
        for last in range(first,limit+1):
            total+=n[last]
            if n[first]>=2 and (2*n[first]-3)*total >= 1<<first: break
            for step in range(1,6):
                # Constrain the workload of the most populous parity/residue classes.
                loads=[0]*step
                for j in range(last,first-1,-1):
                    t=min(range(step),key=loads.__getitem__); loads[t]+=n[j]
                for min_p in {max(total,(prior//(2*step-1))+1,2),
                              max(step*max(loads),prior//(2*step-1)+1,2),
                              max(step*max(loads)+n[first]+step,prior//(2*step-1)+1,2)}:
                    p=int(nextprime(min_p-1 if min_p>3 else 2))
                    res=in_band(first,last,p,prior)
                    if res and (last not in cost or res[0]<cost[last]):
                        cost[last]=res[0]; route[last]=(first,last,p,prior,res[1])
    j=max(cost); selected=[]
    while route[j][0]!='seed':
        selected.append(route[j]); j=route[j][0]-1
    return j,selected[::-1]


if __name__=='__main__':
    import json
    seed,bands=optimize(135)
    print(seed,[(r[:4], sorted(set(x[2] for x in r[4]))) for r in bands])
    from pathlib import Path
    destination = Path(__file__).with_name('staggered-search.json')
    destination.write_text(json.dumps({'seed': seed, 'bands': bands}) + '\n')
