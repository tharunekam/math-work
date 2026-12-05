from itertools import combinations
from math import comb
from encoding import table,ar
def numeric_rules(cnf, selected, clauses):
    offsets, masks = [], []
    for i in range(0, len(selected), 32):
        group = selected[i:i+32]
        offsets.append(group[0])
        masks.append(sum(1 << (j-group[0]) for j in group))
    pairs = list(combinations(range(16), 2))
    starts = []
    end = 26936
    for a, b in pairs:
        starts.append(end)
        n = b-a-1
        end += 2+n+2*comb(n,2)+comb(n,3)
    if end != 35744:
        raise ValueError('Unexpected endpoint universe')
    used = sorted({abs(v) for c in clauses for v in c})
    dense = {v:i for i,v in enumerate(used)}
    groups = [sum(dense.get(i+j+1, 0) << (10*j) for j in range(32)) for i in range(0,1040,32)]
    triples = list(combinations(range(16),3))
    units = []
    for line in cnf.decode().splitlines()[-7:]:
        literal, terminator = map(int, line.split())
        if terminator != 0: raise ValueError('Malformed fixed unit')
        a,b,c = triples[abs(literal)-1]
        units.append(a+16*b+256*c+4096*(literal>0))
    return table('baseMask', masks,64) + [
        ar('baseOff',offsets), ar('binomials',[comb(n,k) for n in range(17) for k in range(7)]),
        ar('pairStarts',starts), ar('packedPair',[a+16*b for a,b in pairs]),
        ar('ruleUnits',units), ar('denseGroups',groups)]


