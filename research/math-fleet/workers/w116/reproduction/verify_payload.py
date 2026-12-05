"""Compare the actual Lean tables with the supplied certificate and replay the RUP proof."""
from argparse import ArgumentParser
from itertools import combinations
from math import comb
from pathlib import Path
import json
import re

from case_spec import CaseSpec


def unpack_table(source, name):
    literal = re.search(r'private def ' + name + r' : T8 := (.+)', source)[1]
    tokens = iter(re.findall(r'\(|\)|[a-zA-Z]+|0x[0-9a-f]+|[0-9]+', literal))

    def parse(first):
        if first == 'z':
            return None
        assert first == '('
        constructor = next(tokens)
        if constructor == 'l':
            node = [int(next(tokens), 0) for _ in range(8)]
        else:
            assert constructor == 'n'
            node = [parse(next(tokens)) for _ in range(8)]
        assert next(tokens) == ')'
        return node

    root = parse(next(tokens))
    assert next(tokens, None) is None
    initial_shift = int(re.search(name + r'\.get (\d+)', source)[1])

    def lookup(index):
        node, shift = root, initial_shift
        while shift > 0 and node is not None:
            node = node[(index >> shift) & 7]
            shift -= 3
        return 0 if node is None else node[index & 7]

    return lookup


def variable(a, b, c):
    return 1 + comb(c, 3) + comb(b, 2) + a


def decode_original(word, anchors):
    tag = word >> 24
    points = [(word >> i) & 15 for i in (20, 16, 12, 8, 4, 0)]
    a, b, c, d, e, f = points
    if tag < 8:
        quartet = [variable(*t) for t in combinations(points[:4], 3)]
        selected = list(combinations(quartet, 3))[tag // 2]
        signs = (-1, 1, -1) if tag % 2 == 0 else (1, -1, 1)
        return [v * s for v, s in zip(selected, signs)]
    if tag == 8:
        return [-variable(a,b,c), -variable(b,c,d), -variable(c,d,e)]
    if tag == 9:
        return [variable(a,b,c), variable(b,c,d), variable(c,d,e), variable(d,e,f)]
    if tag == 10:
        return [variable(a,e,f), variable(e,f,b), -variable(a,c,d), -variable(c,d,b)]
    if tag == 11:
        return [variable(a,d,e), variable(d,e,f), variable(e,f,b), -variable(a,c,b)]
    anchor = anchors[tag - 12]
    return [variable(*anchor.points) * (1 if anchor.sign else -1)]


def unpack(word, width):
    while word:
        yield word & ((1 << width) - 1)
        word >>= width


def clause_masks(literals):
    positive = negative = 0
    for literal in literals:
        if literal > 0:
            positive |= 1 << (literal - 1)
        else:
            negative |= 1 << (-literal - 1)
    return positive, negative


def check(case, directory, source):
    original, learned, hints = (unpack_table(source, name) for name in ('originalTable', 'learnedTable', 'hintTable'))
    input_rows = [json.loads(line) for line in (directory / 'original_core.jsonl').read_text().splitlines()]
    clauses = []
    indices = {}
    for i, row in enumerate(input_rows):
        literals = decode_original(original(i), case.anchors)
        assert sorted(literals) == sorted(row['lits']), ('original geometry', i)
        indices[row['id']] = i + 1
        clauses.append(clause_masks(literals))

    hint_count = 0
    for i, line in enumerate((directory / 'trim.lrat').read_text().splitlines()):
        row = list(map(int, line.split()))
        sep = row.index(0, 1)
        assert row[-1] == 0
        literals = [(entry >> 1) * (1 if entry & 1 else -1) for entry in unpack(learned(i), 11)]
        assert literals == row[1:sep], ('learned literals', i)
        claimed_hints = list(unpack(hints(i), 14))
        assert claimed_hints == [indices[h] for h in row[sep + 1:-1]], ('hint list', i)
        positive, negative = clause_masks(literals)
        forced_positive, forced_negative = negative, positive
        for step, hint in enumerate(claimed_hints):
            p, n = clauses[hint - 1]
            remaining_p, remaining_n = p & ~forced_negative, n & ~forced_positive
            if remaining_p == remaining_n == 0:
                assert step == len(claimed_hints) - 1
                break
            if remaining_n == 0 and remaining_p.bit_count() == 1:
                forced_positive |= remaining_p
            if remaining_p == 0 and remaining_n.bit_count() == 1:
                forced_negative |= remaining_n
        else:
            raise ValueError(f'Row {i} ended without a conflict')
        assert row[0] not in indices
        indices[row[0]] = len(clauses) + 1
        clauses.append((positive, negative))
        hint_count += len(claimed_hints)
    assert clauses[-1] == (0, 0)
    return dict(original_rules_verified=len(input_rows), learned_rows_verified=len(clauses)-len(input_rows), hints=hint_count, last_clause='empty')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--case', type=Path, required=True)
    parser.add_argument('certificate', type=Path)
    parser.add_argument('proof', type=Path)
    args = parser.parse_args()
    print(json.dumps(check(CaseSpec.load(args.case), args.certificate, args.proof.read_text())))
