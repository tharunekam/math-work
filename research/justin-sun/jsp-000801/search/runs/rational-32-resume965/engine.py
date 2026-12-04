"""Exact counterexample-guided search for low dissociation dimension.

Models are positive increasing integers. Each learned clause requires a
nontrivial signed relation on an actually dissociated (dimension+1)-subset.
A returned model is independently checked from integer subset sums. UNKNOWN
and finite-height UNSAT do not settle the mathematical conjecture.
"""
from __future__ import annotations
import argparse
import itertools
import json
import hashlib
import math
from pathlib import Path
import random
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'deps'))
import z3


def relation_patterns(size):
    """All possible signed zero relations on strictly increasing positives.

    Reverse the sign so the last nonzero coefficient is +1. Writing x_i as a
    sum of positive successive gaps shows a possible zero relation must have
    both positive and negative suffix sums. This removes only impossible rows.
    """
    result = []
    for row in itertools.product((-1, 0, 1), repeat=size):
        support = [i for i, value in enumerate(row) if value]
        if not support or row[support[-1]] != 1:
            continue
        suffix = 0
        low = high = 0
        for value in reversed(row):
            suffix += value
            low, high = min(low, suffix), max(high, suffix)
        if low < 0 < high:
            result.append(row)
    return result


def witnesses(values, size, order=None, limit=None):
    """Yield index sets whose integer subset sums are all distinct.

    Collision pruning is exact: adjoining more numbers cannot remove an
    existing collision. Every chosen tuple is visited once in the given order.
    """
    order = list(range(len(values))) if order is None else order
    emitted = 0

    def visit(start, selected, sums):
        nonlocal emitted
        needed = size - len(selected)
        for position in range(start, len(order) - needed + 1):
            index = order[position]
            shifted = {s + values[index] for s in sums}
            if sums & shifted:
                continue
            chosen = selected + (index,)
            if needed == 1:
                emitted += 1
                yield tuple(sorted(chosen))
                if limit is not None and emitted >= limit:
                    return
            else:
                yield from visit(position + 1, chosen, sums | shifted)
                if limit is not None and emitted >= limit:
                    return

    yield from visit(0, (), {0})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--count', type=int, default=32)
    parser.add_argument('--dimension', type=int, default=5)
    parser.add_argument('--height', type=int)
    parser.add_argument('--minimum', type=int)
    parser.add_argument('--domain', choices=['rational', 'integer'], default='rational')
    parser.add_argument('--batch', type=int, default=256)
    parser.add_argument('--solver-ms', type=int, default=45000)
    parser.add_argument('--seed', type=int, default=963)
    parser.add_argument('--out', type=Path, required=True)
    parser.add_argument('--resume', type=Path)
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    engine = Path(__file__).read_bytes()
    (args.out / 'engine.py').write_bytes(engine)
    (args.out / 'environment.json').write_text(json.dumps({
        'engine_sha256': hashlib.sha256(engine).hexdigest(),
        'z3_version': z3.get_version_string(), 'python': sys.version,
        'arguments': {k: str(v) if isinstance(v, Path) else v for k, v in vars(args).items()}
    }, indent=2) + '\n')
    rng = random.Random(args.seed)
    solver = z3.SolverFor('QF_LRA' if args.domain == 'rational' else 'QF_LIA')
    solver.set(timeout=args.solver_ms, random_seed=args.seed)
    constructor = z3.Real if args.domain == 'rational' else z3.Int
    xs = [constructor(f'x{i}') for i in range(args.count)]
    solver.add(xs[0] >= 1)
    solver.add(*(xs[i+1] > xs[i] for i in range(args.count-1)))
    if args.height is not None:
        solver.add(xs[-1] <= args.height)
    if args.minimum is not None:
        solver.add(xs[0] == args.minimum)
    patterns = relation_patterns(args.dimension + 1)
    learned = set()

    def learn(indices):
        if indices in learned:
            return
        learned.add(indices)
        solver.add(z3.Or(*[
            z3.Sum(*[coefficient * xs[i] for i, coefficient in zip(indices, row)
                     if coefficient]) == 0
            for row in patterns
        ]))

    if args.resume:
        for indices in json.loads(args.resume.read_text())['learned_subsets']:
            learn(tuple(indices))
    start = time.monotonic()
    round_number = 0
    last_values = None
    with (args.out / 'progress.jsonl').open('a') as log:
        while True:
            tick = time.monotonic()
            result = solver.check()
            record = {'round': round_number, 'result': str(result),
                      'solver_seconds': time.monotonic()-tick,
                      'elapsed_seconds': time.monotonic()-start,
                      'learned_count': len(learned)}
            if result == z3.sat:
                model = solver.model()
                terms = [model.eval(x) for x in xs]
                if args.domain == 'rational':
                    denominator = math.lcm(*(v.denominator_as_long() for v in terms))
                    last_values = [v.numerator_as_long() * (denominator // v.denominator_as_long())
                                   for v in terms]
                    divisor = math.gcd(*last_values)
                    last_values = [v // divisor for v in last_values]
                else:
                    last_values = [v.as_long() for v in terms]
                order = list(range(args.count))
                if round_number:
                    rng.shuffle(order)
                found = list(witnesses(last_values, args.dimension+1, order, args.batch))
                record.update(values=last_values, disqualifying_subsets=len(found))
                if not found:
                    # Different iteration order supplies an extra direct check;
                    # this is not a substitute for an independent Lean verifier.
                    assert next(witnesses(last_values, args.dimension+1), None) is None
                    record['candidate'] = True
                for indices in found:
                    learn(indices)
            elif result == z3.unknown:
                record['reason'] = solver.reason_unknown()
            log.write(json.dumps(record) + '\n')
            log.flush()
            print(json.dumps(record), flush=True)
            checkpoint = {'count': args.count, 'dimension': args.dimension,
                          'height': args.height, 'minimum': args.minimum,
                          'domain': args.domain,
                          'seed': args.seed, 'patterns': patterns,
                          'learned_subsets': sorted(learned), 'last_values': last_values,
                          'last_record': record, 'whole_problem_solved': False}
            (args.out / 'checkpoint.json').write_text(json.dumps(checkpoint, indent=2) + '\n')
            if result != z3.sat or record.get('candidate'):
                (args.out / 'problem.smt2').write_text(solver.to_smt2())
                break
            round_number += 1


if __name__ == '__main__':
    main()
