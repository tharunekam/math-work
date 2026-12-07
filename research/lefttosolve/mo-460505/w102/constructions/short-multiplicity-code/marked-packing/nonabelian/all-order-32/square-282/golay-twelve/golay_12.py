"""Classify the systematic ternary Golay generator and check the pivot exclusion in its projective hyperplane."""
from collections import Counter
from itertools import combinations, permutations, product
import json
from pathlib import Path


def ray(v):
    w = tuple(x % 3 for x in v)
    return min(w, tuple(-x % 3 for x in w))


def sums(columns):
    return {ray([sum(s*v[i] for s, v in zip((1, *sg), columns)) for i in range(6)])
            for sg in product((1, -1), repeat=len(columns)-1)}


def conference_matrices():
    choices = [[tuple(0 if j==i else 1 if j in edge else -1 for j in range(5))
                for edge in combinations([j for j in range(5) if j!=i],2)] for i in range(5)]
    boards = [b for b in product(*choices) if all(sum(x*y for x,y in zip(b[i],b[j]))==-1
                    for i,j in combinations(range(5),2))]
    assert len(boards)==12
    first=boards[0]
    assert set(boards)=={tuple(tuple(first[p[i]][p[j]] for j in range(5)) for i in range(5)) for p in permutations(range(5))}
    assert all(b[i][j]==b[j][i] for b in boards for i in range(5) for j in range(5))
    return [[0,1,1,1,1,1],*[[1,*row] for row in first]]


def main():
    a=conference_matrices()
    marks=[tuple(int(i==j) for i in range(6)) for j in range(6)]+[ray(v) for v in zip(*a)]
    marks=list(map(ray,marks)); assert len(set(marks))==12
    words=Counter(sum(sum(x*y for x,y in zip(u,v))%3!=0 for v in marks) for u in product(range(3),repeat=6))
    assert words=={0:1,6:264,9:440,12:24}
    zero=(0,)*6
    assert all(zero not in sums([marks[i] for i in subset]) for size in range(1,6) for subset in combinations(range(12),size))
    secants={v for s in combinations(marks,2) for v in sums(s)}; assert len(secants)==132
    partitions={}
    for triangle in combinations(range(12),3):
        for p in sums([marks[i] for i in triangle]): partitions.setdefault(p,[]).append(triangle)
    assert len(partitions)==220 and not set(partitions)&(secants|set(marks))
    assert all(len(blocks)==4 and sorted(i for b in blocks for i in b)==list(range(12)) for blocks in partitions.values())
    rays={ray(v) for v in product(range(3),repeat=6)}-{zero};assert rays==set(marks)|secants|set(partitions)
    # The signs of the columns are immaterial. Relative to a triple of maxima, count how the max indices occur across the four blocks.
    def profile(maxima):
        return Counter(tuple(sorted((len(set(t)&set(maxima)) for t in partition),reverse=True)) for partition in partitions.values())
    all_profiles={tuple(sorted(profile(ms).items())) for ms in combinations(range(12),3)};assert len(all_profiles)==1
    # Projecting away any three of the twelve columns leaves nine directions of AG(2,3); unique dependent six-set through every five signed columns.
    hexads=[s for s in combinations(range(12),6) if zero in sums([marks[i] for i in s])];assert len(hexads)==132
    assert all(sum(set(u)<=set(s) for s in hexads)==1 for u in combinations(range(12),5))
    idx=lambda v:sum(x*3**i for i,x in enumerate(v))
    rep=lambda v:min(idx(v),idx(tuple((-x)%3 for x in v)))
    outfile=Path(__file__).resolve().with_name('golay-support.json')
    result={'systematic_conference':a,'projective_ray_numbers':list(map(rep,marks)),'projective_ray_vectors':marks,
            'weight_distribution':dict(sorted(words.items())),'normalized_conference_candidates':6**5,'normalized_survivors':12,
            'projective_points':len(rays),'secant_offendpoints':len(secants),'triple_points':len(partitions),
            'four_triples_at_every_remaining_point':all(len(b)==4 for b in partitions.values()),'hexads':hexads,
            'three_maximum_slot_distributions':{','.join(map(str,k)):v for k,v in profile((0,1,2)).items()},
            'triple_partitions':{str(rep(p)):t for p,t in sorted(partitions.items(),key=lambda x:rep(x[0]))}}
    outfile.write_text(json.dumps(result,separators=(',',':'))+'\n');print('rays',list(map(rep,marks)),'max profiles',profile((0,1,2)))

if __name__=='__main__': main()
