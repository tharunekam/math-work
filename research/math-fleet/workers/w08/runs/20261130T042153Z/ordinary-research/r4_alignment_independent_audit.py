from __future__ import annotations

from pathlib import Path
from math import factorial, gcd, isqrt, lcm, prod
import hashlib
import json

ROOT = Path(__file__).resolve().parent

def primes(n):
    return [p for p in range(2, n + 1) if all(p % d for d in range(2, isqrt(p) + 1))]

def factorial_valuation(n, p):
    ans = 0
    while n:
        n //= p
        ans += n
    return ans

def binomial_valuation(n, p):
    return factorial_valuation(2 * n, p) - 2 * factorial_valuation(n, p)

def doubling_carries(n, p):
    carry = 0
    total = 0
    while n or carry:
        digit = n % p
        n //= p
        carry = (2 * digit + carry) // p
        total += carry
    return total

def factor(n):
    ans = {}
    p = 2
    while p * p <= n:
        if n % p == 0:
            ans[p] = 0
            while n % p == 0:
                ans[p] += 1
                n //= p
        p += 1
    if n > 1:
        ans[n] = ans.get(n, 0) + 1
    return ans

def alignment_Q(L):
    return prod(primes(L)) * lcm(*range(1, L + 1))

counts = {key: 0 for key in [
    'admissible_deep_R4_moduli', 'binary_depth_checks', 'odd_prime_depth_checks',
    'normalized_windows', 'normalized_factors', 'small_prime_residues',
    'coprime_factor_pairs', 'factorized_small_normalized_factors',
    'prime_power_block_identities', 'independent_valuation_vs_carry_counts',
    'zero_carry_prime_cases', 'alignment_height_checks']}
moduli_by_width = []
for L in range(19, 101):
    fac = factorial(L)
    v2 = factorial_valuation(L, 2)
    Q = alignment_Q(L)
    admissible_s = []
    for s in range((L + 1).bit_length() - 1, v2 + 2):
        if s - 1 > v2 or 2 ** (v2 - (s - 1)) <= L or fac % (2 ** s - 1):
            continue
        M = fac // 2 ** (s - 1) * prod(p for p in primes(L) if 2 * p > L)
        assert M % Q == 0
        assert 2 ** (v2 - s + 1) > L
        counts['binary_depth_checks'] += 1
        for p in primes(L):
            if p == 2:
                continue
            b = 0
            while p ** (b + 1) <= L:
                b += 1
            assert M % (p ** (b + 1)) == 0
            counts['odd_prime_depth_checks'] += 1
        counts['admissible_deep_R4_moduli'] += 1
        admissible_s.append(s)
    assert admissible_s
    moduli_by_width.append({'L': L, 'admissible_s': admissible_s})

for L in range(3, 41):
    Q = alignment_Q(L)
    if L >= 5:
        assert Q > L ** 3
        counts['alignment_height_checks'] += 1
    for multiplier in (1, 2, 7):
        A = Q * multiplier
        N = A - 1
        assert N >= L
        rs = []
        for c in range(1, L + 1):
            assert A % c == 0
            r = A // c - 1
            assert r > 1 and c * r == N + 1 - c and gcd(c, r) == 1
            assert r % 3 == 2
            if L >= 5:
                assert r >= L * L
            for p in primes(L):
                assert (r + 1) % p == 0 and r % p
                counts['small_prime_residues'] += 1
            assert isqrt(c * r) ** 2 != c * r
            if L <= 10:
                ff = factor(r)
                assert all(p > L for p in ff)
                assert any(p % 3 == 2 and e % 2 for p, e in ff.items())
                counts['factorized_small_normalized_factors'] += 1
            rs.append(r)
            counts['normalized_factors'] += 1
        for i, r in enumerate(rs):
            for t in rs[:i]:
                assert gcd(r, t) == 1
                counts['coprime_factor_pairs'] += 1
        assert prod(N - j for j in range(L)) == factorial(L) * prod(rs)
        counts['normalized_windows'] += 1

for p in primes(101):
    if p < 7:
        continue
    for c in range(1, p):
        for e in range(2, 8):
            N = p ** e * c + c - 1
            actual = binomial_valuation(N, p)
            carry_count = doubling_carries(N, p)
            assert actual == carry_count
            counts['independent_valuation_vs_carry_counts'] += 1
            assert 2 * (c - 1) < p ** e
            assert actual == binomial_valuation(c - 1, p) + binomial_valuation(c, p)
            assert actual <= 2
            if pow(p, e, 3) == 2:
                assert e % 2 == 1 and p % 3 == 2
            counts['prime_power_block_identities'] += 1
        if p > 2 * c:
            N = p * c + c - 1
            assert binomial_valuation(N, p) == doubling_carries(N, p) == 0
            counts['zero_carry_prime_cases'] += 1

edge = {'L': 5, 'N': 984, 'p': 7, 'j': 4, 'e': 2}
assert edge['L'] < edge['p'] <= 2 * (edge['L'] - 1)
assert 0 <= edge['j'] < edge['L']
assert edge['N'] - edge['j'] == edge['p'] ** edge['e'] * 20
assert (edge['N'] - edge['j']) % edge['p'] ** (edge['e'] + 1) != 0
assert binomial_valuation(edge['N'], edge['p']) == doubling_carries(edge['N'], edge['p']) == edge['e']
assert edge['p'] ** (2 * edge['e']) > 2 * edge['N']
window = prod(edge['N'] - j for j in range(edge['L']))
window_valuation = 0
while window % edge['p'] == 0:
    window //= edge['p']
    window_valuation += 1
assert window_valuation == edge['e']
edge.update({'binomial_valuation': 2, 'window_valuation': 2,
    'prime_power_squared': 2401, 'two_N': 1968,
    'purpose': 'Local prime payment can hold despite the squared-size violation when L < p <= 2(L-1). This is not a full-window divisibility witness and is not asserted to satisfy R4 alignment.'})

note = ROOT / 'R4_ALIGNMENT_OBSTRUCTION.md'
result = {'status': 'PASS_ALL_EXACT_INTEGER_ASSERTIONS',
    'reviewed_note_sha256': hashlib.sha256(note.read_bytes()).hexdigest(),
    'audit_script_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    'ranges': {'deep_moduli_L': [19, 100], 'normalized_L': [3, 40],
        'normalized_multipliers': [1, 2, 7], 'factored_normalized_L': [3, 10],
        'prime_block_p': [7, 101], 'prime_block_c': '1 <= c < p', 'prime_block_e': [2, 7]},
    'counts': counts, 'deep_moduli_by_width': moduli_by_width,
    'small_prime_scope_edge': edge,
    'verification_limits': ['Finite independent arithmetic corroboration, not a proof of the universal statements.',
        'No Lean compilation, kernel acceptance, exhaustive full-divisibility search, or R4 existence claim.']}
out = ROOT / 'R4_ALIGNMENT_INDEPENDENT_AUDIT.json'
out.write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps({'counts': counts, 'artifact': str(out), 'sha256': hashlib.sha256(out.read_bytes()).hexdigest()}))
