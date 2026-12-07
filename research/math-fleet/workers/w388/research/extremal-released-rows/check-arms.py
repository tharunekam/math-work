"""Independent exhaustive permutation test of the exterior rook formula and sharp phase example."""
from fractions import Fraction
from itertools import permutations,product
from math import factorial
from pathlib import Path
import hashlib,json,runpy,sys
d=Path(__file__).parent
from ancestry import read_table
lib=runpy.run_path(str(d/'permutation-arms.py'))
rook=lib['rook_miss_numerator']
cases=0
for t in range(1,7):
    # All integer partitions of d≤t are enough modulo row/column relabelling.
    def partitions(n,minimum):
        if not n:
            yield ()
        else:
            for first in range(minimum,n+1):
                for rest in partitions(n-first,first):
                    yield (first,)+rest
    perms=list(permutations(range(t)))
    for d0 in range(t+1):
        for multiplicities in partitions(d0,1):
            requests=[i for i,x in enumerate(multiplicities) for _ in range(x)]
            avoid=sum(all(p[j]!=i for j,i in enumerate(requests)) for p in perms)
            assert avoid==rook(t,requests)
            sharp=Fraction(factorial(t)-rook(t,list(range(t))),factorial(t))
            assert 1-Fraction(avoid,factorial(t))>=sharp*Fraction(d0,t)
            cases+=1
path=Path(sys.argv[1]); ps,H,allrows=next(r for r in read_table(path)if r[0][-1]==43)
orig=allrows[1];arms=list(range(H+1,H+59));best=None
for rows,sites in lib['tight_families'](ps,orig,H):
    distribution=[]
    for j in permutations(range(len(rows))):
        phase=list(orig)
        for k,idx in zip(rows,j):phase[k]=sites[idx]%ps[k]
        assert all(any(z%p==a for p,a in zip(ps,phase))for z in range(1,H+1))
        misses=[z for z in arms if all(z%p!=a for p,a in zip(ps,phase))]
        distribution.append((len(misses),j,misses,phase))
    mean=Fraction(sum(v[0]for v in distribution),len(distribution))
    if mean<9 and (best is None or mean<best[0]):best=(mean,rows,sites,distribution)
assert best
mean,rows,sites,distribution=best;minimum,j,misses,new=min(distribution)
fresh=[47,53,59,61,67,71,73,79];ext=tuple(new)+tuple((z if z else 0)%p for z,p in zip(misses+[0]*8,fresh))
assert all(any(z%p==a for p,a in zip(ps+tuple(fresh),ext))for z in range(1,H+59))
print(json.dumps(dict(table_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
    checked_board_types=cases,prime=43,phase_index=2,H=H,right_end=H+58,released_rows=[ps[i]for i in rows],private_sites=sites,
    fresh_rows=fresh,mean_missed=[mean.numerator,mean.denominator],all_permutation_missed=[v[0]for v in distribution],
    best_permutation=j,original_residues=orig,rearranged_residues=new,remaining_sites=misses,
    complete_extended_residue_vector=ext),indent=2))
