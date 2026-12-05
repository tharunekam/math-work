"""Normalize explicit rooted Steiner planes and certify every legal pair of prescribed lines."""
from collections import Counter
from hashlib import sha256
from itertools import combinations, permutations, product
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
SOURCE = 'https://web.math.pmf.unizg.hr/~krcko/results/steiner/2-13-3-1.des'
PIN = '3c3878855f3715d60b2cc58bc3adf8585ac5015550c312f82fbfe93457541ea2'

def verify(lines):
    assert len(lines) == 26 and len(set(lines)) == 26
    assert Counter(pair for row in lines for pair in combinations(row, 2)) == Counter(combinations(range(13), 2))
    assert all((2*d, 2*d+1, 12) in lines for d in range(6))

def templates(raw):
    assert sha256(raw).hexdigest() == PIN
    result = {}
    for section in re.findall(r'blocks := (.*?)isBinary',raw.decode('ascii'),re.S):
        triples = re.findall(r'\[\s*(\d+),\s*(\d+),\s*(\d+)\s*\]',section)
        original = [frozenset(map(int, row)) for row in triples]
        for center in range(1,14):
            pairs = [tuple(sorted(b-{center})) for b in original if center in b]
            for a in original:
                if center in a:
                    continue
                for b in original:
                    if center in b:
                        continue
                    if {i for i, p in enumerate(pairs) if a.intersection(p)} != {i for i, p in enumerate(pairs) if b.intersection(p)}:
                        continue
                    distance = len(a-b)
                    if distance in result:
                        continue
                    shared = sorted(i for i, p in enumerate(pairs) if (a & b).intersection(p))
                    changed = sorted(i for i, p in enumerate(pairs) if a.intersection(p) and not (a & b).intersection(p))
                    other = sorted(set(range(6))-set(shared)-set(changed))
                    renumber = {center:12}
                    for d, old in enumerate(shared+changed+other):
                        p,q = pairs[old]
                        if q in a:
                            p,q = q,p
                        renumber[p],renumber[q]=2*d,2*d+1
                    lines=tuple(sorted(tuple(sorted(renumber[x] for x in row)) for row in original))
                    verify(lines)
                    assert (0,2,4) in lines and tuple(2*i+int(i>=3-distance) for i in range(3)) in lines
                    result[distance] = lines
    assert set(result) == {0,2,3}
    return result

def realize(seeds, first, second):
    differing = [i for i in range(3) if first[i] != second[i]]
    if len(differing)==1:
        return None
    same = [i for i in range(3) if i not in differing]
    slots = same + differing + [3,4,5]
    def point(p):
        if p==12:
            return 12
        i=slots[p//2]
        return 2*i + ((p%2) ^ (first[i] if i<3 else 0))
    lines=tuple(sorted(tuple(sorted(point(x) for x in row)) for row in seeds[len(differing)]))
    verify(lines)
    assert all(tuple(2*i+s for i,s in enumerate(values)) in lines for values in [first,second])
    return lines

def main():
    data=(ROOT/'rooted-input.des').read_bytes()
    seeds=templates(data)
    counts=Counter()
    for first,second in product(product(range(2),repeat=3), repeat=2):
        d=sum(a!=b for a,b in zip(first,second))
        assert (realize(seeds,first,second) is not None) == (d!=1)
        counts[d]+=1
    result=dict(source=SOURCE,sha256=PIN,ordered_pairs_by_distance=dict(counts),templates=seeds)
    (ROOT/'templates.json').write_text(json.dumps(result,indent=2)+'\n')
    print(dict(counts))

if __name__=='__main__':
    main()
