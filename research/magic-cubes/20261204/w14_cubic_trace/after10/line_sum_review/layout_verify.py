"""Verify the finite uniqueness theorem using only integer arithmetic and sets."""
from collections import Counter
from itertools import permutations
from pathlib import Path


def reorder(g, h):
    return tuple(g[j] for j in h)


def equations(order):
    # Row 0 = row 1, row 0 = column 0, row 0 = column 1.
    return [[sum(int(order[j]==k) for j in (0,1,2))-
             sum(int(order[j]==k) for j in other) for k in range(8)]
            for other in [(3,4,5),(0,3,6),(1,4,7)]]


def main():
    unit=tuple(range(8))
    # First two rows may switch, first two columns may switch, transpose.
    generators=[(3,4,5,0,1,2,6,7),(1,0,2,4,3,5,7,6),(0,3,6,1,4,7,2,5)]
    H={unit}
    while True:
        new=H|{reorder(h,g) for h in H for g in generators}
        if new==H:
            break
        H=new
    assert len(H)==8
    covered=H.copy()
    census=Counter()
    orbit_sizes=Counter()
    absmax=0
    scales=Counter()
    for line in Path(__file__).with_name('layout_certificates.txt').read_text().splitlines():
        word,*weights=line.split()
        g=tuple(int(i) for i in word)
        assert sorted(g)==list(unit)
        coeff=list(map(int,weights))
        assert len(coeff)==6
        absmax=max(absmax,*map(abs,coeff))
        combined=tuple(sum(c*r[j] for c,r in zip(coeff,equations(unit)+equations(g))) for j in unit)
        nonzero=sorted(z for z in combined if z)
        if len(nonzero)==2:
            assert nonzero[0]==-nonzero[1]
            reason='equality'
            scales[nonzero[1]]+=1
        else:
            assert len(nonzero)==3
            if nonzero[-1]==nonzero[-2]:
                nonzero=sorted(-z for z in nonzero)
            assert nonzero[0]==nonzero[1] and nonzero[2]==-2*nonzero[0]
            reason='progression'
            scales[-nonzero[0]]+=1
        dcoset={reorder(reorder(left,g),right) for left in H for right in H}
        assert dcoset.isdisjoint(covered)
        covered.update(dcoset)
        census[reason]+=1
        orbit_sizes[len(dcoset)]+=1
    assert covered==set(permutations(unit))
    print('permutations',len(covered),'valid stabilizer',len(H),'double cosets',1+sum(census.values()))
    print('nontrivial cosets',dict(census),'orbit sizes',dict(sorted(orbit_sizes.items())))
    print('largest absolute integer coefficient',absmax,'relation scale multiplicities',dict(sorted(scales.items())))


if __name__=='__main__':
    main()
