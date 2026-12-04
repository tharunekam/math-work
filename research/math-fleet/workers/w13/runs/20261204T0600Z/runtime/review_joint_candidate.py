"""Replay the stopped endpoint using independent order and divisor algorithms."""

from bisect import bisect_right
from hashlib import sha256
import json
from math import gcd, prod
from pathlib import Path
import tarfile


ROOT = Path(__file__).resolve().parent.parent
SEARCH = ROOT / 'analysis/search'
N = 1000000000067669741059920
P = (2, 3, 5, 7, 11, 13)
SHIFTS = (1, 2, 3, 4, 6, 8, 12, 24)


def check(condition, reason):
    if not condition:
        raise ArithmeticError(reason)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def modular_power(base, exponent, modulus):
    result = 1
    for bit in bin(exponent)[2:]:
        result = result * result % modulus
        if bit == '1':
            result = result * base % modulus
    return result


def prove_prime_roots(certificate):
    nodes = {int(row['prime']): row for row in certificate['nodes_in_increasing_order']}
    check(len(nodes) == len(certificate['nodes_in_increasing_order']), 'duplicate node')
    roots = {int(k): int(v) for k, v in certificate['roots'].items()}
    check(tuple(sorted(roots)) == SHIFTS, 'target shift set')
    proved = set()
    edges = 0

    def prove(p):
        nonlocal edges
        if p in proved:
            return
        row = nodes[p]
        if p == 2:
            check(set(row) == {'prime'}, 'base node')
        else:
            factors = [(int(q), int(e)) for q, e in row['factorization_of_prime_minus_one']]
            check(p > 2 and len(set(q for q, _ in factors)) == len(factors), 'distinct factors')
            check(all(2 <= q < p and e > 0 for q, e in factors), 'factor decrease')
            check(prod(q**e for q, e in factors) == p - 1, 'factor product')
            for q, _ in factors:
                prove(q)
            a = int(row['generator'])
            check(gcd(a, p) == 1 and modular_power(a, p - 1, p) == 1, 'unit group order bound')
            # Every proper divisor of p-1 divides (p-1)/q for some prime q|p-1.
            # These tests prove order p-1 in the full unit group modulo p.
            for q, _ in factors:
                check(modular_power(a, (p - 1) // q, p) != 1, 'order is a proper divisor')
            edges += len(factors)
        proved.add(p)

    for p in roots.values():
        prove(p)
    check(proved == set(nodes), 'unreachable proof entry')
    return roots, len(proved), edges


def triples(primes, bound):
    rows = [(1, 1, ())]
    for p in primes:
        expanded = []
        for value, tau, exponents in rows:
            e = 0
            while value <= bound:
                expanded.append((value, tau * (e + 1), exponents + (e,)))
                value *= p
                e += 1
        rows = expanded
    return sorted(rows)


def meet_in_middle(bound):
    left = triples(P[:3], bound)
    right = triples(P[3:], bound)
    right_values = [r[0] for r in right]
    # Sorted ascending value makes the first occurrence the smallest tie winner.
    prefix_best = []
    best = right[0]
    for row in right:
        if row[1] > best[1]:
            best = row
        prefix_best.append(best)
    maximum, smallest, attaining = 0, 0, ()
    for value, tau, exponents in left:
        index = bisect_right(right_values, bound // value) - 1
        other, other_tau, other_exponents = prefix_best[index]
        candidate_tau = tau * other_tau
        candidate_value = value * other
        if candidate_tau > maximum or (candidate_tau == maximum and candidate_value < smallest):
            maximum, smallest = candidate_tau, candidate_value
            attaining = exponents + other_exponents
    return maximum, smallest, attaining, (len(left), len(right))


def residue_prefix(n, last):
    counts = [1] * (last + 1)
    for p in P:
        exponents = bytearray(last + 1)
        power = p
        while power < n:
            first = n % power or power
            for k in range(first, last + 1, power):
                exponents[k] += 1
            power *= p
        for k in range(1, last + 1):
            counts[k] *= 1 + exponents[k]
    stream = sha256()
    tight = []
    for k in range(1, last + 1):
        stream.update(counts[k].to_bytes(8, 'big'))
        check(2 * counts[k] <= k + 2, f'budget failed at {k}')
        if 2 * counts[k] == k + 2:
            tight.append(k)
    return stream.hexdigest(), tight


def main():
    files = {name: SEARCH / name for name in (
        'candidate_eight_pratt_certificate.json', 'verify_candidate_eight_pratt.py',
        'candidate_eight_pratt_receipt.json', 'verify_candidate_joint_budgets.py',
        'candidate_joint_budgets_receipt.json', 'candidate_followup_chunk010.json')}
    archive = SEARCH / 'run_10e24_extension_64/chunk_010.tar.gz'
    cert, pratt, joint, follow = [json.loads(files[name].read_bytes()) for name in (
        'candidate_eight_pratt_certificate.json', 'candidate_eight_pratt_receipt.json',
        'candidate_joint_budgets_receipt.json', 'candidate_followup_chunk010.json')]
    check(digest(archive) == cert['archive_sha256'] == pratt['archive_sha256'] == follow['archive_sha256'], 'archive identity')
    check(digest(files['candidate_eight_pratt_certificate.json']) == pratt['certificate_sha256'] == joint['replayed_prime_certificate_sha256'], 'Pratt certificate identity')
    check(digest(files['verify_candidate_eight_pratt.py']) == pratt['verifier_sha256'], 'Pratt source identity')
    check(digest(files['verify_candidate_joint_budgets.py']) == joint['source_sha256'], 'joint source identity')
    check(digest(files['candidate_eight_pratt_receipt.json']) == joint['replayed_eight_prime_receipt_sha256'], 'old receipt identity')
    check(digest(files['candidate_followup_chunk010.json']) == pratt['followup_sha256'], 'follow-up identity')
    with tarfile.open(archive, 'r:gz') as packet:
        historical, = json.load(packet.extractfile('remaining_candidates.json'))
    check(all(int(record[key]) == N for record, key in ((cert,'endpoint'),(pratt,'endpoint'),(joint,'endpoint'),(historical,'n'),(follow,'n'))), 'target endpoint')
    check(int(cert['multiplier']) == int(historical['t']) == int(follow['t']) == N//360360 and N%720720 == 0, 'wheel index/branch')
    roots, nodes, edges = prove_prime_roots(cert)
    exact_tau = []
    for k in SHIFTS:
        prime = roots[k]
        check(k * prime == N - k and gcd(k, prime) == 1, 'coprime shift factorization')
        check(int(historical['exploratory_cofactor_tests'][str(k)]['cofactor']) == prime, 'historical cofactor')
        # Each divisor of k*p is either d or d*p for d dividing k.
        ds = {d * q for d in range(1, k+1) if k%d == 0 for q in (1,prime)}
        exact_tau.append(len(ds))
        check(len(ds) <= k+2 and all((N-k)%d == 0 for d in ds), 'actual certified count')
    check(nodes == pratt['prime_nodes_including_two'] == joint['replayed_prime_node_count'] and edges == pratt['factor_edges'], 'proof graph counts')
    check(exact_tau == joint['replayed_eight_actual_tau'] == [row['tau_n_minus_k'] for row in pratt['shifts']], 'actual counts')
    viol = set(map(int,follow['distinct_positive_divisors']))
    check(follow['shift'] == 5 and all(d>0 and (N-5)%d==0 for d in viol) and len(viol)>7, 'shift five')
    maximum, witness, exponents, half_sizes = meet_in_middle(N-1)
    check(maximum == joint['six_prime_maximum_tau_over_1_through_n_minus_1'], 'six-prime maximum')
    check(witness == int(joint['smallest_attaining_smooth_integer']) and list(exponents)==joint['attaining_exponents_in_alphabet_order'], 'least maximizer')
    check(prod(p**e for p,e in zip(P,exponents)) == witness and prod(e+1 for e in exponents)==maximum,'maximizer value')
    tail = 2 * maximum - 2
    check(tail==joint['uniform_tail_first'] and tail-1==joint['direct_prefix_last'] and tail+2==joint['uniform_tail_left_bound'], 'tail transition')
    stream, tight = residue_prefix(N,tail-1)
    check(stream == joint['direct_tau_sequence_sha256_uint64_big_endian'] and tight == joint['tight_direct_shifts'], 'full prefix replay')
    result = {'status':'PASS_INDEPENDENT_EXACT_INTEGER_REPLAY','endpoint':str(N),'inputs_sha256':{k:digest(v) for k,v in files.items()},'historical_archive_sha256':digest(archive),'independent_reviewer_sha256':digest(Path(__file__)),'proof_nodes':nodes,'factor_edges':edges,'eight_shifts':list(SHIFTS),'eight_true_divisor_counts':exact_tau,'first_true_failure':5,'smooth_primes':list(P),'triple_list_sizes':half_sizes,'maximum_smooth_tau':maximum,'smallest_smooth_maximizer':str(witness),'maximizer_exponents':exponents,'direct_prefix':[1,tail-1],'direct_prefix_stream_sha256':stream,'tight_prefix_shifts':tight,'uniform_tail':[str(tail),str(N-1)],'cofactor_factorization_or_probable_prime_calls':0,'verification_kind':'deterministic external certificate replay'}
    output = ROOT / 'runtime/JOINT_CANDIDATE_REVIEW.json'
    output.write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
    print(json.dumps({k:result[k] for k in ('status','proof_nodes','factor_edges','maximum_smooth_tau','direct_prefix','tight_prefix_shifts')}))


if __name__ == '__main__':
    main()
