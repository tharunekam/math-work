"""Replay the sharp lower bound for colour rules depending on all five initial trits.

The input proof is ordinary ASCII LRAT. This certificate uses positive, ordered
unit-propagation hints only. The verifier checks every referenced clause.
"""
import argparse
from itertools import combinations, product
from pathlib import Path
import hashlib
import json


def constraints():
    supports = list(combinations(range(7), 5))
    direction = {s: tuple(0 if i not in s else 2 if i == s[1] else 1 for i in range(7))
                 for s in supports}
    lookup = {v:s for s,v in direction.items()}
    power = [1,3,9,27,81]
    def sig(x,s):
        return sum(x[i]*k for i,k in zip(s,power))
    triples = set()
    for s,a in direction.items():
        for t,b in direction.items():
            u=lookup.get(tuple((i+j)%3 for i,j in zip(a,b)))
            if u is None:
                continue
            for x in product(range(3),repeat=7):
                y=tuple((i+j)%3 for i,j in zip(x,a))
                triples.add(tuple(sorted((sig(x,s),sig(y,t),sig(x,u)))))
    for x in product(range(3),repeat=5):
        orbit = [[(a+j*d)%3 for a,d in zip(x,[1,2,1,1,1])] for j in range(3)]
        triples.add(tuple(sorted(sig(v,range(5)) for v in orbit)))
    return sorted(triples)


def formula(faces):
    colours = range(3)
    def variable(signature, colour):
        return 3 * signature + colour + 1
    clauses = []
    for i in range(243):
        clauses.append([variable(i, k) for k in colours])
        clauses.extend([-variable(i, a), -variable(i, b)] for a, b in combinations(colours, 2))
    for face in faces:
        for k in colours:
            clauses.append(sorted({-variable(i, k) for i in face}))
    # A permutation of the three colour names can always give signature zero colour zero.
    clauses.append([variable(0, 0)])
    return clauses


def replay(clauses, proof):
    db = dict(enumerate(clauses, 1))
    latest = len(db)
    additions = 0
    last = None
    for line in proof.splitlines():
        tokens = line.split()
        if not tokens or tokens[0] == 'c':
            continue
        if tokens[1] == 'd':
            ids = [int(x) for x in tokens[2:]]
            if not ids or ids[-1] != 0:
                raise ValueError('unterminated deletion')
            for i in ids[:-1]:
                db.pop(i)
            continue
        row = [int(x) for x in tokens]
        i, cut = row[0], row.index(0)
        if i <= latest or row[-1] != 0:
            raise ValueError('invalid clause number or terminator')
        conclusion, hints = row[1:cut], row[cut + 1:-1]
        if not hints or any(k <= 0 for k in hints):
            raise ValueError('this proof requires positive RUP hints')
        true_literals = {-lit for lit in conclusion}
        if any(-lit in true_literals for lit in true_literals):
            raise ValueError('unexpected tautological conclusion')
        for step, hint in enumerate(hints):
            premise = db[hint]
            if any(lit in true_literals for lit in premise):
                raise ValueError('expected an unsatisfied premise')
            live = {lit for lit in premise if -lit not in true_literals}
            if step == len(hints) - 1:
                if live:
                    raise ValueError('last hint did not prove a conflict')
            elif len(live) == 1:
                true_literals.add(next(iter(live)))
            else:
                raise ValueError('intermediate hint did not force a unit')
        db[i] = conclusion
        latest = i
        additions += 1
        last = conclusion
    if last != []:
        raise ValueError('missing empty clause')
    return additions


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('lrat', type=Path)
    parser.add_argument('--write-cnf', type=Path)
    args = parser.parse_args()
    faces = constraints()
    clauses = formula(faces)
    dimacs = ('p cnf 729 ' + str(len(clauses)) + '\n' +
              ''.join(' '.join(map(str, c)) + ' 0\n' for c in clauses)).encode()
    if args.write_cnf:
        args.write_cnf.write_bytes(dimacs)
    proof = args.lrat.read_bytes()
    count = replay(clauses, proof.decode())
    print(json.dumps({'signatures': 243, 'triangle_constraints': len(faces),
                      'cnf_clauses': len(clauses), 'rup_additions': count,
                      'cnf_sha256': hashlib.sha256(dimacs).hexdigest(),
                      'lrat_sha256': hashlib.sha256(proof).hexdigest(),
                      'verdict': 'no three-colour rule depending on five starting trits'},
                     indent=2))


if __name__ == '__main__':
    main()
