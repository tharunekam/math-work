"""Exhaustive representative counts on small partitions and balanced larger examples."""
import hashlib
import itertools
import json
import math
from pathlib import Path


def partitions(n):
    """Each partition of the labelled vertices, in first-appearance order."""
    blocks=[]
    def rec(v):
        if v==n:
            yield tuple(tuple(B) for B in blocks)
            return
        for b in range(len(blocks)):
            blocks[b].append(v)
            yield from rec(v+1)
            blocks[b].pop()
        blocks.append([v])
        yield from rec(v+1)
        blocks.pop()
    yield from rec(0)


def check(blocks, full_families):
    n=sum(map(len,blocks))
    classes={v:i for i,b in enumerate(blocks) for v in b}
    samples=[frozenset(xs) for xs in itertools.product(*blocks)]
    total=len(samples)
    assert total==math.prod(map(len,blocks))
    m=min(map(len,blocks),default=1)
    quartets=[]; singleton_by_rank={}; collisions=0; distinct=0
    for size in range(min(n,4)+1):
        for T in itertools.combinations(range(n),size):
            t=frozenset(T); labels={classes[v] for v in t}
            cover=sum(1<<j for j,S in enumerate(samples) if t<=S)
            count=cover.bit_count()
            if len(labels)==size:
                assert count*math.prod(len(blocks[i]) for i in labels)==total
                distinct+=1
            else:
                assert count==0
                collisions+=1
            if size==4:
                assert count*m**4<=total
                quartets.append(cover)
            singleton_by_rank[size]=singleton_by_rank.get(size,0)+1
    tested=0;tight=0
    if full_families:
        families=(itertools.compress(quartets,((mask>>j)&1 for j in range(len(quartets))))
                  for mask in range(1<<len(quartets)))
    else:
        families=itertools.chain([(),quartets],((x,) for x in quartets),itertools.combinations(quartets,2))
    for family in families:
        B=tuple(family);bad=0
        for x in B:bad|=x
        assert bad.bit_count()*m**4<=len(B)*total
        tested+=1
        tight+=int(bool(B) and bad.bit_count()*m**4==len(B)*total)
    return (total,distinct,collisions,tested,tight)


def main():
    rows=[]
    for n in range(8):
        stats=[0]*5;parts=0
        for blocks in partitions(n):
            parts+=1
            out=check(blocks,n<=5)
            stats=[x+y for x,y in zip(stats,out)]
        rows.append({'vertices':n,'partitions':parts,'total_choices':stats[0],
                     'distinct_label_set_identities':stats[1],'colliding_sets_cannot_be_hit':stats[2],
                     'tested_bad_families':stats[3],'nonempty_tight_bounds':stats[4]})
    larger=[]
    for sizes in [[2,2,2,2],[2,3,2,4],[3,3,3,3],[2,2,2,2,2],[3,4,3,4,3]]:
        start=0;blocks=[]
        for k in sizes:
            blocks.append(tuple(range(start,start+k)));start+=k
        if start<=12:
            stats=check(blocks,False)
        else:
            # This larger case checks one exact, deliberately unbalanced transversal.
            choices=list(itertools.product(*blocks));total=len(choices)
            fo=tuple(block[0] for block in blocks[:4])
            count=sum(set(fo)<=set(s) for s in choices)
            assert count*math.prod(sizes[:4])==total
            stats=(total,1,0,0,0)
        larger.append({'sizes':sizes,'total_choices':stats[0],
                       'distinct_label_set_identities':stats[1],'impossible_colliding_sets':stats[2],
                       'tested_bad_families':stats[3],'nonempty_tight_bounds':stats[4]})
    data={'scope':'All partitions of labelled vertices through n=7; every prescribed set of size at most four. All bad four-set families through n=5. Up to pairs of forbidden four-sets and the full family for n=6,7 and small larger examples.',
          'through_seven':rows,'larger_unbalanced_and_balanced_partitions':larger,
          'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
    raw=(json.dumps(data,indent=2,sort_keys=True)+'\n').encode();out=Path(__file__).with_suffix('.json');out.write_bytes(raw)
    print(out,hashlib.sha256(raw).hexdigest(),len(raw))
    print({k:sum(row[k] for row in rows) for k in rows[0] if k!='vertices'})

if __name__=='__main__':main()
