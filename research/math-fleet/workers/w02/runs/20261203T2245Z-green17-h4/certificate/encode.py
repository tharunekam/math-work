"""CNF for a putative counterexample, with DIMACS variable i+1 for cell i."""
from pathlib import Path
import collections
import hashlib
import json


def make_clauses():
    size = 278
    for length, sign, label in [(3, -1, 'no_red_3'), (17, 1, 'no_blue_17')]:
        for d in range(1, (size-1)//(length-1)+1):
            for a in range(size - (length-1)*d):
                yield label, tuple(sign*(1+a+t*d) for t in range(length))
    for d in range(1, 140):
        yield 'negated_endpoint', (-(1+278-2*d), -(1+278-d))
    for i in (277, 276):
        yield 'blue_tail', (-(i+1),)
    yield 'red_witness', tuple(1+i for i in range(261, 276))


if __name__ == '__main__':
    root = Path(__file__).resolve().parent
    clauses = list(make_clauses())
    # Independent check by ordered pairs of endpoints
    by_label = collections.defaultdict(set)
    for label, clause in clauses:
        assert all(1 <= abs(lit) <= 278 for lit in clause)
        by_label[label].add(clause)
    for length, sign, label in ((3,-1,'no_red_3'),(17,1,'no_blue_17')):
        independent = {
            tuple(sign*(a+1+j*((b-a)//(length-1))) for j in range(length))
            for a in range(278) for b in range(a+1,278) if (b-a)%(length-1)==0
        }
        assert independent == by_label[label]
    pairs = {(-(a+1),-(b+1)) for a in range(278) for b in range(a+1,278) if 278-b==b-a}
    assert pairs == by_label['negated_endpoint']
    assert all(len(by_label[k])==n for k,n in collections.Counter(k for k,_ in clauses).items())
    data = 'p cnf 278 '+str(len(clauses))+'\n'+''.join(' '.join(map(str, c))+' 0\n' for _, c in clauses)
    (root/'h4.cnf').write_text(data)
    print(json.dumps({'clauses':len(clauses), 'parts':{k:len(v) for k,v in by_label.items()},
                      'bytes':len(data), 'sha256':hashlib.sha256(data.encode()).hexdigest()}, indent=2))
