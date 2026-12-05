"""Generate the Lean residue cases from the integer certificate for cutoff 59."""
import argparse
import json
from itertools import product
from pathlib import Path

LENGTH = 118
PRIMES = tuple(p for p in range(2, 60) if all(p % d for d in range(2, p)))


def literal(pairs):
    return '[' + ', '.join(f'({p},{r})' for p, r in pairs) + ']'


def name(fixed):
    return 'blocked_' + '_'.join(f'p{p}r{r}' for p, r in fixed)


def branch(lines, fixed, prime, public=False):
    prefix = '' if public else 'private '
    lines.extend([
        f'{prefix}theorem {name(fixed)} : Blocked {literal(reversed(fixed))} := by',
        f'  apply blocked_of_all_residues _ {prime} (by decide)',
        '  intro r',
        '  fin_cases r',
    ])
    for r in range(prime):
        lines.append(f'  · exact {name(fixed + [(prime, r)])}')
    lines.append('')


def write_node(lines, node, fixed, reflect):
    if 'prime' in node:
        p = node['prime']
        assert len(node['children']) == p and p in PRIMES
        assert all(q != p for q, _ in fixed)
        for r, child in enumerate(node['children']):
            phase = (LENGTH + 1 - r) % p if reflect else r
            write_node(lines, child, fixed + [(p, phase)], reflect)
        branch(lines, fixed, p)
        return

    assert node['type'] == 'weights'
    weights = sorted((LENGTH + 1 - n if reflect else n, w) for n, w in node['sites'])
    for n, w in weights:
        assert 1 <= n <= LENGTH and w > 0
        assert all(n % p != r for p, r in fixed)
    remaining = sorted(set(PRIMES) - {p for p, _ in fixed})
    caps = []
    for p in remaining:
        mass = [0] * p
        for n, w in weights:
            mass[n % p] += w
        caps.append((p, max(mass)))
    assert sum(bound for _, bound in caps) < sum(w for _, w in weights)
    frozen = literal(reversed(fixed))
    lines.extend([
        f'private theorem {name(fixed)} : Blocked {frozen} :=',
        f'  blocked_of_leaf {frozen}',
        '    ' + literal(weights),
        '    ' + literal(caps) + ' (by decide +kernel)',
        '',
    ])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('certificate', type=Path)
    parser.add_argument('out', type=Path)
    args = parser.parse_args()
    data = json.loads(args.certificate.read_text())
    assert data['length'] == LENGTH and len(data['profiles']) == 15
    inputs = {}
    for record in data['profiles']:
        for reflect in (False, True):
            fixed = [
                (p, (LENGTH + 1 - r) % p if reflect else r)
                for p, r in zip(PRIMES[:3], record['profile'], strict=True)
            ]
            key = tuple(r for _, r in fixed)
            assert key not in inputs
            inputs[key] = record['tree'], fixed, reflect
    assert set(inputs) == set(product(range(2), range(3), range(5)))

    args.out.mkdir(exist_ok=True, parents=True)
    for a, b in product(range(2), range(3)):
        lines = [
            'import WeightedLeaf59',
            'import Mathlib.Tactic.FinCases', '',
            '/-! Generated residue cases. Each numerical bound is rechecked by the kernel. -/', '',
            'namespace Fleet687.Exact59', '',
            'set_option maxRecDepth 100000',
            'set_option maxHeartbeats 200000000', '',
        ]
        for c in range(5):
            tree, fixed, reflect = inputs[a, b, c]
            write_node(lines, tree, fixed, reflect)
        branch(lines, [(2, a), (3, b)], 5, public=True)
        lines += ['end Fleet687.Exact59', '']
        (args.out / f'Cases{a}{b}.lean').write_text('\n'.join(lines))


if __name__ == '__main__':
    main()
