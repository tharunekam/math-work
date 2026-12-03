"""Trim an ASCII LRAT to the dependencies of its first empty clause and emit Lean data.

Original clause identifiers are one-based. The checked Lean database keeps every
input clause in its original order. It then appends only the required learned
clauses. Deletions need no output: retaining previously derived consequences is
sound. If the required dependency graph contains a RAT step, conversion fails.
"""
import argparse
from pathlib import Path


def parse_additions(file, num_vars, num_clauses):
    additions = {}
    last = num_clauses
    for line_no, line in enumerate(file, 1):
        words = line.split()
        if not words or words[0] == 'c':
            continue
        label = int(words[0])
        if len(words) > 1 and words[1] == 'd':
            if words[-1] != '0' or any(int(x) <= 0 for x in words[2:-1]):
                raise ValueError(f'line {line_no}: malformed deletion')
            continue
        fields = list(map(int, words[1:]))
        if fields.count(0) != 2 or fields[-1] != 0 or label <= last:
            raise ValueError(f'line {line_no}: malformed addition or non-increasing identifier')
        split = fields.index(0)
        clause, hints = fields[:split], fields[split + 1:-1]
        if any(abs(x) > num_vars for x in clause):
            raise ValueError(f'line {line_no}: literal out of declared range')
        additions[label] = (clause, hints)
        last = label
        if not clause:
            return additions, label
    raise ValueError('incomplete trace: no empty-clause addition')


def required_steps(num_clauses, additions, empty):
    todo, required = [empty], set()
    while todo:
        label = todo.pop()
        if label <= num_clauses or label in required:
            continue
        if label not in additions:
            raise ValueError(f'unknown clause identifier {label}')
        _, hints = additions[label]
        if any(h <= 0 for h in hints):
            raise ValueError(f'clause {label} needs an unsupported RAT hint')
        if any(h >= label for h in hints):
            raise ValueError(f'clause {label} refers to a non-earlier clause')
        required.add(label)
        todo.extend(hints)
    remap = {}
    for label in sorted(required):
        lits, hints = additions[label]
        yield lits, [h if h <= num_clauses else remap[h] for h in hints]
        remap[label] = num_clauses + len(remap) + 1


def literal(n):
    return f'({abs(n)-1},{"true" if n > 0 else "false"})'


def lean_step(step):
    lits, hints = step
    return '([' + ','.join(map(literal, lits)) + '],[' + ','.join(map(str,hints)) + '])'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('lrat', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--variables', type=int, default=278)
    parser.add_argument('--clauses', type=int, default=21602)
    args = parser.parse_args()
    if args.clauses < 0 or args.variables < 0:
        parser.error('negative declared size')
    try:
        with args.lrat.open(encoding='ascii') as data:
            additions, empty = parse_additions(data, args.variables, args.clauses)
        body = ',\n'.join('    ' + lean_step(s) for s in required_steps(args.clauses, additions, empty))
    except (ValueError, OSError) as err:
        parser.exit(2, f'{err}\n')
    args.output.write_text('private def greenCertificate : List Green17Bridge.RUP.Step :=\n  [\n' + body + '\n  ]\n')


if __name__ == '__main__':
    main()
