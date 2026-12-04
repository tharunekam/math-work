"""Exact small controls for the all-order modulo-four support restriction."""
from itertools import combinations, product, permutations
import json
import math


def main():
    letter_images2 = [(1,2,2,3),(2,3,1,4),(1,2,3,2),(1,4,2,3)]
    det = sum((-1)**sum(p[a]>p[b] for a,b in combinations(range(4),2)) *
              math.prod(letter_images2[i][p[i]] for i in range(4)) for p in permutations(range(4)))
    assert det == 10
    align = 0
    for r in range(3,65):
        for skip in range(4):
            assert (4*r+1-skip)//4 >= r-1
            align += 1
        far = [(i,j) for i,j in combinations(range(r+1),2) if j-i>=r-1]
        assert set(far)=={(0,r-1),(0,r),(1,r)}
        disjoint = [set([p,q]) for p,q in combinations(far,2) if not set(p)&set(q)]
        assert disjoint == [{(0,r-1),(1,r)}]
    totals = {'sum_zero':0,'indistinguishability_necessary_condition':0}
    for c in product([*range(-5,0),*range(1,6)],repeat=4):
        if sum(c):continue
        totals['sum_zero']+=1
        subs=[S for d in range(5) for S in combinations(range(4),d) if not sum(c[i] for i in S)]
        inseparable=[(i,j) for i,j in combinations(range(4),2) if all((i in S)==(j in S) for S in subs)]
        if len(inseparable)<=1:
            assert len(set(abs(t) for t in c))==1
            assert sum(t>0 for t in c)==2
            totals['indistinguishability_necessary_condition']+=1
    print(json.dumps({'status':'PASS','depth_two_determinant':det,'alignment_controls':align,
                      'r_range':[3,64],'four_weight_domain':'nonzero integers of magnitude at most 5',
                      'four_weight_controls':totals,'theorem_scope':'all rational kernels on a single class mod4; necessary restriction only'},indent=2))


if __name__=='__main__':
    main()
