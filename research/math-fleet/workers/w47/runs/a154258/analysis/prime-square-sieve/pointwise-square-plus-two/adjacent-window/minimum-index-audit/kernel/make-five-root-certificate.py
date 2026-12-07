"""Emit a single exact five-root witness census and the Lucas dependencies of its prime rows."""
import gzip
import hashlib
import json
from math import prod
from pathlib import Path

from sympy import factorint

here = Path(__file__).resolve().parent
records = json.loads(gzip.decompress((here.parent / 'deep-complete.json.gz').read_bytes()))
cases = [r for r in records if r['minimum_index'] == 5]
assert len(cases) == 5
numbers = {w[2] for case in cases for w in case['prime_witnesses']}
nodes = {}
leaves = set()

def certify(p):
    if p <= 97:
        assert p >= 2 and all(p % q for q in range(2, p) if q*q <= p)
        leaves.add(p)
        return
    if p in nodes:
        return
    factors = [int(q) for q, e in sorted(factorint(p - 1).items()) for _ in range(e)]
    assert prod(factors) == p - 1
    for q in set(factors):
        certify(q)
    for g in range(2, p):
        if pow(g, p - 1, p) == 1 and all(pow(g, (p - 1)//q, p) != 1 for q in set(factors)):
            nodes[p] = (g, factors)
            return
    raise ArithmeticError(p)

for p in numbers:
    certify(p)

def tuple_proof(terms):
    return terms[0] if len(terms) == 1 else '⟨' + ', '.join(terms) + '⟩'

def wrapped(items, width):
    return ',\n    '.join(', '.join(items[i:i+width]) for i in range(0,len(items),width))

namespace = 'SunA154258.FullWitnessCertificate.FiveRoots'
head = ['import SquareCertificate', '', 'namespace ' + namespace, 'open SunA154258.SquareCertificate', '',
        'set_option maxRecDepth 8000', 'set_option maxHeartbeats 8000000', '']
for p in sorted(leaves):
    head.append(f'theorem p{p} : Nat.Prime {p} := by decide +kernel')
for p, (g, factors) in sorted(nodes.items()):
    evidence = tuple_proof([f'p{q}' for q in factors])
    head += ['', f'theorem p{p} : Nat.Prime {p} :=',
             f'  certified {p} {g} {p.bit_length()} {factors} {evidence} (by decide +kernel)']
head += ['', 'end ' + namespace, '']
(here/'FiveRootPrimes.lean').write_text('\n'.join(head))

out = ['import FullWitnessCertificate', 'import FiveRootPrimes', '', 'namespace ' + namespace, '',
       'set_option maxRecDepth 12000', 'set_option maxHeartbeats 8000000', '',
       'def Exact (r : ℕ × List Triple) : Prop :=',
       '  r.2.Nodup ∧ ∀ p i j : ℕ, Witness (r.1 ^ 2 + 2) (p, i, j) ↔ (p, i, j) ∈ r.2', '']
F = [0,1]
while F[-1] <= max(r['n'] for r in cases):
    F.append(F[-2] + F[-1])
entries = []
for case in cases:
    m, n = case['root'], case['n']
    I = next(i for i,a in enumerate(F) if a > n)
    J = next(j for j,b in enumerate(F) if b*b > n)
    factors = dict(case['distinct_composite_residuals_and_smallest_prime_divisors'])
    triples = sorted((p,i,j) for i,j,p in case['prime_witnesses'])
    assert len(triples) == len(set(triples))
    entries.append((m,len(triples)))
    def divisor(i,j):
        p = n-F[i]-F[j]**2
        return factors.get(p,0)
    out += [f'def list{m} : List Triple :=',
            '  ['+wrapped([f'({p}, {i}, {j})' for p,i,j in triples],3)+']', '',
            f'private def divisors{m} : Array ℕ :=',
            '  #['+wrapped([str(divisor(i,j)) for i in range(I) for j in range(J)],J)+']', '',
            f'private theorem exact{m} : Exact ({m}, list{m}) := by',
            '  refine ⟨by decide +kernel, ?_⟩',
            f'  exact full_witness_iff ({m} ^ 2 + 2) {I} {J} list{m} divisors{m}',
            '    (by decide +kernel) (by decide +kernel) (by decide +kernel)',
            '    '+tuple_proof([f'p{p}' for p,i,j in triples])+' (by decide +kernel)', '']
out += ['def census : List (ℕ × List Triple) :=',
        '  [' + ', '.join(f'({m}, list{m})' for m,k in entries) + ']', '',
        '/-- Exact counts of unrestricted original witnesses for the five roots of minimum index five. -/',
        'theorem five_root_census :',
        '    census.map (fun r => (r.1, r.2.length)) = ['+', '.join(f'({m}, {k})' for m,k in entries)+'] ∧',
        '      census.Forall Exact :=',
        '  ⟨by decide +kernel, '+tuple_proof([f'exact{m}' for m,k in entries])+'⟩', '',
        '#print axioms five_root_census', 'end ' + namespace, '']
(here/'FiveRootCensus.lean').write_text('\n'.join(out))
print(json.dumps({'root_counts':entries, 'distinct_prime_values':len(numbers), 'lucas_nodes':len(nodes),
                  'small_prime_leaves':len(leaves), 'sha256':{p.name:hashlib.sha256(p.read_bytes()).hexdigest()
                    for p in [here/'FiveRootPrimes.lean',here/'FiveRootCensus.lean']}},sort_keys=True))
