"""Small exact-rational experiment respecting terminal resource collisions.

Not a checker, certificate, or proof. The resource argument is the same
disjointness/valuation principle exposed by accepted SevenFrontier.allocation.
"""
from pathlib import Path
from fractions import Fraction
import hashlib
import json
import math
import time

from durable_sharp_v5_mersenne import Model
from sharp_model_base import valuation3
from window_comparison import load

BASE = Path(__file__).resolve().parent


def bounds(model, X, L, V):
    S, Z, roots, capacity = model.params(X)
    ps = [p for p in model.range_candidates(X, roots, S, L, V)
          if not model.skip(p, {q for q in X if L <= q}, S, Z)]
    first = lambda pred: next((p for p in ps if pred(p)), V)
    no_open = lambda p: all((p + 1) % r for r in roots)
    w3 = first(lambda p: no_open(p) and (p + 1) % 3 == 0)
    t = first(lambda p: no_open(p) and (p + 1) % 3 != 0)
    B = lambda q: Fraction(q + 1, q - 1)
    H = lambda q: Fraction(2 * (q + 1), 2 * q - 1)
    C = lambda q: Fraction(3 * (q + 1), 3 * q - 5)
    pure = [p for p in ps if no_open(p) and (p + 1) % 3 != 0]
    tail = min(C(t), math.prod((B(p) for p in pure), start=Fraction(1)) * C(V))
    ordinary = (math.prod((B(first(lambda p, r=r: (p + 1) % r == 0)) for r in roots),
                          start=Fraction(1)) * H(w3)**capacity * tail)
    bv, hv = B(V), H(V)
    grouped = {}
    for p in ps:
        mask = sum(1 << i for i, r in enumerate(roots) if (p + 1) % r == 0)
        charge = valuation3(p + 1)
        if mask == 0 and charge == 0:
            continue
        assert charge <= capacity
        weight = H(p) if charge else B(p)
        ratio = weight / (bv**mask.bit_count() * hv**charge)
        if ratio > 1:
            old = grouped.get((mask, charge))
            if old is None or ratio > old[0]:
                grouped[mask, charge] = ratio, p
    best = {(0, 0): Fraction(1)}
    transitions = 0
    for used in range(2**len(roots)):
        for spent in range(capacity + 1):
            old = best.get((used, spent))
            if old is None:
                continue
            for (mask, charge), (ratio, _p) in grouped.items():
                if used & mask or spent + charge > capacity:
                    continue
                key = used | mask, spent + charge
                candidate = old * ratio
                transitions += 1
                if candidate > best.get(key, 0):
                    best[key] = candidate
    packed = bv**len(roots) * hv**capacity * max(best.values()) * tail
    core = Fraction((2**256 + 1) * 2188 * S, 2 * 2**256 * 2187 * Z)
    return {
        'roots': roots, 'capacity': capacity, 'candidate_count': len(ps),
        'resource_groups': len(grouped), 'packing_states': len(best),
        'packing_transitions': transitions,
        'multi_endpoint_candidates': sum(mask.bit_count() > 1 for mask, _ in grouped),
        'ordinary_tail_ratio': [ordinary.numerator, ordinary.denominator],
        'packed_tail_ratio': [packed.numerator, packed.denominator],
        'packed_over_ordinary': float(packed / ordinary),
        'ordinary_mass_upper': float(core * ordinary),
        'packed_mass_upper': float(core * packed),
        'ordinary_excludes': core * ordinary < 1,
        'packing_excludes': core * packed < 1,
    }


def main():
    arith = (BASE / 'SevenArith.snapshot.lean').read_text()
    report = {'scope': 'Bounded terminal-resource experiment only', 'lean_verified': False,
              'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              'model_sha256': hashlib.sha256((BASE / 'durable_sharp_v5_mersenne.py').read_bytes()).hexdigest(),
              'cases': []}
    for mode in ('five', 'seventeen', 'fermat257'):
        record, X = load(mode)[0]
        model = Model(mode, arith, 2**21, 7, 16, 8, False, True, False, True, True)
        U, _ = model.cutoff(X, model.params(X), record['N'])
        row = {'mode': mode, 'old_id': record['id'], 'X': X, 'N': record['N'],
               'current_cutoff': U, 'probes': []}
        for L in sorted({record['N'], max(record['N'], U // 2), U}):
            started = time.monotonic()
            result = bounds(model, X, L, 16 * L)
            result.update({'L': L, 'V': 16 * L, 'seconds': time.monotonic() - started})
            row['probes'].append(result)
            print(json.dumps({k: v for k, v in result.items() if not k.endswith('_ratio')}), flush=True)
        report['cases'].append(row)
        (BASE / 'terminal_packing_probe.json').write_text(json.dumps(report, indent=2) + '\n')


if __name__ == '__main__':
    main()
