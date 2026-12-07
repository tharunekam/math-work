"""Generate a deterministic clausal RUP refutation by Boolean search and resolution."""
import argparse
from pathlib import Path


def refute(original):
    clauses = [tuple(c) for c in original]
    proof = []

    def learn(clause, hints):
        clauses.append(tuple(clause))
        proof.append((len(clauses), tuple(clause), tuple(hints)))
        return len(clauses)

    def search(decisions):
        assigned = dict((abs(x), x > 0) for x in decisions)
        trail = []
        while True:
            weights = {}
            changed = False
            for i, clause in enumerate(clauses, 1):
                left = []
                for lit in clause:
                    value = assigned.get(abs(lit))
                    if value is None:
                        left.append(lit)
                    elif value == (lit > 0):
                        break
                else:
                    if not left:
                        needed = set(map(abs, clause))
                        hints = [i]
                        for v, h in reversed(trail):
                            if v in needed:
                                needed.remove(v)
                                needed.update(abs(l) for l in clauses[h-1] if abs(l) != v)
                                hints.append(h)
                        return learn([-d for d in decisions if abs(d) in needed], reversed(hints))
                    if len(left) == 1:
                        lit = left[0]
                        assigned[abs(lit)] = lit > 0
                        trail.append((abs(lit), i))
                        changed = True
                    else:
                        for lit in left:
                            weights[lit] = weights.get(lit, 0) + 2.0 ** -len(left)
            if not changed:
                break
        if not weights:
            raise ValueError(f'satisfying assignment found: {assigned}')
        pick = max(weights, key=lambda lit: (weights[lit] + weights.get(-lit, 0), weights[lit], -abs(lit)))
        left = search(decisions + [pick])
        if -pick not in clauses[left-1]:
            return left
        right = search(decisions + [-pick])
        if pick not in clauses[right-1]:
            return right
        used = set(clauses[left-1]) | set(clauses[right-1])
        return learn([-d for d in decisions if -d in used], [left, right])

    final = search([])
    assert not clauses[final-1]
    return proof


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('cnf', type=Path)
    p.add_argument('lrat', type=Path)
    args = p.parse_args()
    f = [list(map(int, line.split()[:-1])) for line in args.cnf.read_text().splitlines() if line and line[0] not in 'pc']
    proof = refute(f)
    args.lrat.write_text(''.join(' '.join(map(str, (i,*c,0,*h,0)))+'\n' for i,c,h in proof))
    print(f'{len(f)} input clauses, {len(proof)} RUP steps')


if __name__ == '__main__':
    main()
