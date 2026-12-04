"""One exact split experiment on eight prescribed centers with smooth vertices and edges."""
from itertools import combinations
from pathlib import Path
from math import gcd
import json, sys

P = Path(__file__).resolve().parent
CENTERS = (22792,24948,27972,34188,46102,76923,79772,131868)
PRIMES = (2,3,5,7,11,13,17,19,23,29,31,37,89)


def main():
    limit = 4*max(CENTERS)
    smooth = bytearray(limit+1)
    smooth[1] = 1
    for p in PRIMES:
        for n in range(p,limit+1,p):
            if smooth[n//p]:
                smooth[n] = 1
    assert all(smooth[z] for z in CENTERS)
    assert all(smooth[x+y] for x,y in combinations(CENTERS,2))
    domains = [[(a-d,a+d) for d in range(a) if smooth[a-d] and smooth[a+d]] for a in CENTERS]
    # As a separate bounded test, require all eight center groups to be present.
    # A bitmask enumerates future compatible choices exactly.
    def compatibility(span1,span2):
        x,y = span1
        u,v = span2
        return x!=u and x!=v and y!=u and y!=v and smooth[x+u] and smooth[x+v] and smooth[y+u] and smooth[y+v]
    compatibility_masks = {}
    for i,j in combinations(range(len(CENTERS)),2):
        forward = []
        for a in domains[i]:
            m = 0
            for q,b in enumerate(domains[j]):
                if compatibility(a,b):
                    m |= 1<<q
            forward.append(m)
        compatibility_masks[i,j] = forward
    counts = [0]*9
    examples = {}
    probes = 0
    def dfs(i,domains_left,n,prev):
        nonlocal probes
        if i==8:
            counts[n] += 1
            if str(n) not in examples:
                radii = [domains[j][choice][1]-CENTERS[j] for j,choice in enumerate(prev)]
                A = sorted({x for j,choice in enumerate(prev) for x in domains[j][choice]})
                assert len(A)==8+n and all(smooth[x+y] for x,y in combinations(A,2)) and all(smooth[x] for x in A)
                examples[str(n)] = dict(radii=radii,vertices=A,gcd=gcd(*A))
            return
        choices = domains_left[0]
        while choices:
            bit=choices & -choices
            q=bit.bit_length()-1
            choices^=bit
            left=[m & compatibility_masks[i,j][q] for j,m in enumerate(domains_left[1:],i+1)]
            probes += 1
            if all(left):
                dfs(i+1,left,n+(q!=0),prev+[q])
    dfs(0,[(1<<len(d))-1 for d in domains],0,[])
    row=dict(centers=CENTERS,primes=PRIMES,domain_sizes=[len(d) for d in domains],compatibility_pairs=sum(len(domains[i])*len(domains[j]) for i,j in combinations(range(8),2)),complete_assignments_by_number_split=counts,dfs_assignments_tested=probes,examples=examples)
    (P/'dyadic.json').write_text(json.dumps(row,indent=2)+'\n')
    print(row)


if __name__=='__main__':
    main()
