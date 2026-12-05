"""Check the local cutoffs, their extremal witnesses, and bounded global profiles."""
from collections import Counter
from itertools import combinations
import json


def pairs(row):return tuple(combinations(sorted(row),2))


def partitions(items):
    if not items:
        yield []
        return
    first,*later=items
    for tail in partitions(later):
        yield [[first],*tail]
        for i in range(len(tail)):
            yield [*tail[:i],[first,*tail[i]],*tail[i+1:]]


def matching_factorization(points):
    # Circle construction for an even number of positions, with a bye for K5.
    data=points[:]
    if len(data)%2:data.append(None)
    fixed=data[-1]
    ring=data[:-1];factors=[]
    for i in range(len(ring)):
        factor=[(fixed,ring[i])]+[(ring[(i-j)%len(ring)],ring[(i+j)%len(ring)]) for j in range(1,(len(ring)+1)//2)]
        factors.append([tuple(p for p in edge if p is not None) for edge in factor])
    return factors


def local(size):
    inside=list(range(1,1+size));outside=list(range(1+size,12));u=len(outside)
    part_count=0
    for partition in partitions(outside):
        used=sum(len(pairs(b)) for b in partition)
        assert u-len(partition)<=used
        part_count+=1
    factors=matching_factorization(outside)
    while len(factors)<size:factors.append([(p,) for p in outside])
    assert len(factors)==size
    rows=[inside]+[[a,*part] for a,partition in zip(inside,factors) for part in partition]
    assert len({p for r in rows for p in pairs(r)})==sum(len(pairs(r)) for r in rows)==55
    counted=sum(map(len,rows))
    floor=size+size*u+(size*u-len(pairs(outside)))
    assert counted==floor
    return dict(distinguished_group_intersection=size,complement_size=u,independent_set_partitions_tested=part_count,
                minimum_group_incidences=counted,minimum_deleted_transversals=counted-22,tight_group_rows=rows)


def histograms(n,k,limit,minimum=0):
    if n==0:
        if k==0:yield ()
    else:
        for v in range(minimum,min(k,limit)+1):
            for rest in histograms(n-1,k-v,limit,v):yield (v,*rest)


def main():
    st=[local(5),local(6)]
    assert [x['minimum_deleted_transversals'] for x in st]==[28,34]
    seven=list(histograms(11,28,7))
    collisions=min(sum(d*(d-1)//2 for d in degrees) for degrees in seven)
    assert collisions==23>21
    types={}
    for parts in histograms(6,6,4):
        parts=tuple(sorted((k for k in parts if k),reverse=True))
        types[parts]=sum(k*(k-1)//2 for k in parts)
    large={a:v for a,v in types.items() if v>=6}
    assert large=={(4,2):7,(4,1,1):6,(3,3):6}
    possibilities=[]
    for d in range(28):
        n=22+d
        for n42 in range(min(36,n)+1):
            for n411 in range(min(36-n42,n-n42)+1):
                for n33 in range(n-n42-n411+1):
                    others=n-n42-n411-n33
                    remaining=330-7*n42-6*n411-6*n33
                    if 0<=remaining<=5*others:
                        possibilities.append(dict(d=d,n42=n42,n411=n411,n33=n33,other=others,other_pairs=remaining))
    assert possibilities==[dict(d=27,n42=36,n411=0,n33=13,other=0,other_pairs=0)]
    group_options=[(two,three) for two in range(56) for three in range(19) if two+3*three==19 and 2*two+3*three==25]
    assert not group_options
    print(json.dumps(dict(local_incidence_cutoffs=st,seven_four_rows_degree_histograms=len(seven),minimum_intersections_for_seven_fours=collisions,
                         partitions_of_six={str(k):v for k,v in types.items()},possible_global_low_edit_profiles=possibilities,
                         possible_equality_group_profiles=group_options,lower_bound_on_deleted_TD_rows=28),indent=2))
if __name__=='__main__':main()
