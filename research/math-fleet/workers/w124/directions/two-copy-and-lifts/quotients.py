"""All cyclic 2-(13,6,5) quotient supports and cyclic anchored transversals."""
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, product
import json
from transversal import PAIRS,orbit,examine

def canonical(row):
    return min(orbit(row))
def canonical_pair(a,b):
    return min(tuple(sorted([canonical([x*m%13 for x in row]) for row in (a,b)])) for m in range(1,13))
def all_quotients():
    starters=sorted({canonical(c) for c in combinations(range(13),6)})
    assert len(starters)==132
    cover=[Counter(pair for row in orbit(B) for pair in combinations(row,2)) for B in starters]
    quotients=defaultdict(int)
    for i,j in combinations_with_replacement(range(132),2):
        if all(cover[i][p]+cover[j][p]==5 for p in PAIRS):
            quotients[canonical_pair(starters[i],starters[j])]+=1
    return quotients
def analyze(A,B):
    blocks=orbit(A)+orbit(B)
    outcomes=Counter();ranks=Counter();solutions=[]
    for a,b in product(combinations(A,3),combinations(B,3)):
        triples=orbit(a)+orbit(b)
        counts=Counter(p for row in triples for p in combinations(row,2))
        if any(counts[p]!=1 for p in PAIRS):continue
        result=examine(blocks,triples)
        ranks[result['rank']]+=1;outcomes[result['status']]+=1
        if result['status']=='verified_design':solutions.append(result)
    return dict(valid_assignments=sum(outcomes.values()),outcomes=outcomes,ranks=ranks,solutions=solutions)
if __name__=='__main__':
    qs=all_quotients()
    for (a,b),n in sorted(qs.items()):
        print(json.dumps(dict(A=a,B=b,multiplier_orbit_size=n,**analyze(a,b))),flush=True)
