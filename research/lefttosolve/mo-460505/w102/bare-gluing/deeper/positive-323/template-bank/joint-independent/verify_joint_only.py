"""Count paired host obstructions from actual defect maps and the canonical insertion oracle."""
import argparse
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import runpy
import sys
import tempfile
from types import FunctionType, SimpleNamespace


def require(value, message):
    if not value:
        raise ValueError(message)


def canonical(obj):
    return json.dumps(obj, sort_keys=True, separators=(',', ':')).encode()


def load(path):
    return json.loads(path.read_bytes())


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    for key in ('canonical', 'geometry', 'first-bank', 'deeper-bank', 'new-bank', 'comparison', 'output'):
        ap.add_argument('--' + key, type=Path, required=True)
    args = ap.parse_args()
    sys.path.insert(0, str(args.geometry.resolve()))
    import advance
    import verify_wide

    # Cache only pure finite-field operations. The original table reconstruction
    # and the original placement-admission predicates are used verbatim.
    verify_wide.add = lru_cache(maxsize=65536)(verify_wide.add)
    verify_wide.sub = lru_cache(maxsize=65536)(verify_wide.sub)
    verify_wide.neg = lru_cache(maxsize=2187)(verify_wide.neg)
    verify_wide.line = lru_cache(maxsize=32768)(verify_wide.line)
    for op in ('add', 'sub', 'neg', 'line'):
        setattr(advance, op, getattr(verify_wide, op))

    inputs = load(args.first_bank)['clauses'] + load(args.deeper_bank)['forbidden_conjunctions'] + load(args.new_bank)['forbidden_conjunctions']
    clauses = [tuple(sorted(tuple(f) for f in c['required_extra_projective_defects'])) for c in inputs]
    require(len(set(clauses)) == len(clauses) == 56 and all(clauses), 'Wrong clause inputs')
    facts = sorted({fact for clause in clauses for fact in clause})
    fact_id = {fact: i for i, fact in enumerate(facts)}
    rule_masks = [sum(1 << fact_id[f] for f in clause) for clause in clauses]
    require(len(rule_masks) == len(set(rule_masks)), 'Duplicate clause')
    target_directions = sorted({d for d, t in facts})
    def build_host(orbit, row, signs):
        return {'orbit': orbit, 'vertex_v': pg[row[3]], 'vertex_a': pg[row[4]], 'signs': signs}
    base = verify_wide.source_table(args.canonical, 323)
    require(all(d not in base and verify_wide.neg(d) not in base for d in target_directions), 'Unexpected base fact among extras')
    driver = runpy.run_path(str(args.canonical / 'screen-one-bose-orbit.py'))
    model = driver['make_base'](323)
    with tempfile.TemporaryDirectory() as td:
        base_path = Path(td) / 'base.json'
        base_path.write_bytes(canonical(model))
        geometry, available = driver['options_after'](base_path, [])
        pg = geometry['PG']
        ordered = [sorted(available[i], key=lambda r: (r[3], r[4])) for i in range(36)]
        positions = [{(r[3],r[4]): k for k,r in enumerate(opts)} for opts in ordered]
        signatures, posted, all_non_single, all_single, unsigned_low = [], [], [], [], []
        sig_frequency = Counter()
        domain_count = 0
        for orb, opts in enumerate(ordered):
            signed = []
            postings = [0] * len(facts)
            exclude = 0
            for index, row in enumerate(opts):
                orientations = []
                for orient in range(4):
                    host = build_host(orb, row, divmod(orient, 2))
                    delta = advance.direct_table({}, model['long_orbit_seeds'][orb], host)
                    require(all(d not in base or val == base[d] for d,val in delta.items()), 'Illegal physical assignment')
                    require(all(delta[verify_wide.neg(d)] == val for d,val in delta.items()), 'Opposite directions swap sums')
                    # Each finite-field direction is unique in a defect map. Reading both
                    # signs and taking an idempotent bitwise OR avoids double counting.
                    bits = 0
                    case_bit = 1 << (4*index+orient)
                    for d, val in delta.items():
                        i = fact_id.get((d, val))
                        if i is not None:
                            bits |= 1 << i
                            postings[i] |= case_bit
                    orientations.append(bits)
                    sig_frequency[bits] += 1
                    if any((bits & mask) == mask for mask in rule_masks):
                        exclude |= case_bit
                signed.append(orientations)
            nsigned = 4*len(opts)
            full = (1 << nsigned) - 1
            signatures.append(signed)
            posted.append(postings)
            all_single.append(exclude)
            all_non_single.append(full ^ exclude)
            unsigned_low.append(full // 15) # ...000100010001
            domain_count += nsigned

        # The comparison file has not been read. The following count is made
        # purely from the three source banks, reconstructed tables and canonical
        # placement predicate. postings[orbit][f] marks every host containing f.
        singles = sum(x.bit_count() for x in all_single)
        print('Loaded', domain_count, 'signed hosts,', len(sig_frequency), 'distinct physical fact sets,', singles, 'single rejections', flush=True)

        @lru_cache(maxsize=None)
        def covers(target, need):
            mask = all_non_single[target]
            for bit in bit_indices(need):
                mask &= posted[target][bit]
                if not mask:
                    break
            return mask

        @lru_cache(maxsize=None)
        def partners(anchor, target):
            if not anchor or any((anchor & mask) == mask for mask in rule_masks):
                return 0
            total = 0
            for mask in rule_masks:
                missing = mask & ~anchor
                if missing != mask: # If the anchor supplies no fact, the right host would be individually excluded.
                    total |= covers(target, missing)
            return total

        # For the canonical options_after call with one fixed left host,
        # filtering target orbit candidates is independent between its entries.
        # Give the original function only the fixed anchor itself and candidates
        # that already complete some sparse clause. This retains all signed
        # matches, while avoiding reassessment of unrelated host choices.
        oracle_inputs = dict(geometry)
        frozen = driver['options_after']
        globals_ = {**frozen.__globals__, 'runpy': SimpleNamespace(run_path=lambda *a, **kw: oracle_inputs)}
        oracle = FunctionType(frozen.__code__, globals_, frozen.__name__, frozen.__defaults__, frozen.__closure__)
        totals = Counter()
        prefilter = Counter()
        oracle_calls = 0
        tested_unsigned_links = 0
        for orb, opts in enumerate(ordered):
            for j, row in enumerate(opts):
                sigs = signatures[orb][j]
                if not any(sigs):
                    continue
                candidates = [[] for ignored in ordered]
                candidates[orb] = [row]
                partner_signs = {}
                for other in range(36):
                    if other == orb:
                        continue
                    right_masks = [partners(s, other) for s in sigs]
                    union = right_masks[0] | right_masks[1] | right_masks[2] | right_masks[3]
                    if not union:
                        continue
                    partner_signs[other] = right_masks
                    prefilter[orb,other] += sum(m.bit_count() for m in right_masks)
                    potential = (union | (union >> 1) | (union >> 2) | (union >> 3)) & unsigned_low[other]
                    candidates[other] = [ordered[other][bit//4] for bit in bit_indices(potential)]
                    tested_unsigned_links += len(candidates[other])
                if not partner_signs:
                    continue
                oracle_inputs['options'] = candidates
                _, allowed = oracle(base_path, [build_host(orb, row, (0,0))])
                oracle_calls += 1
                for other, masks in partner_signs.items():
                    # Host incidence admissibility has no sign test beyond
                    # validating that the two orientation flags are zero or one.
                    admitted = sum(15 << (4*positions[other][(r[3],r[4])]) for r in allowed[other])
                    totals[orb,other] += sum((m & admitted).bit_count() for m in masks)
            print('Completed both-order partner tests for orbit', orb, flush=True)

    pairs = []
    for i, j in combinations(range(36),2):
        require(totals[i,j] == totals[j,i] and prefilter[i,j] == prefilter[j,i],
                'Canonical host acceptance depends on insertion order for ' + str((i,j)))
        pairs.append([i,j, prefilter[i,j], totals[i,j]])
    counts = {tuple(r[:2]): r[3] for r in pairs}
    total = sum(counts.values())
    comparison = load(args.comparison)
    require(comparison['sample'] == 323 and comparison['signed_universe'] == domain_count and
            comparison['total_distinct_clauses'] == len(clauses) and
            clauses == [tuple(sorted(tuple(f) for f in c)) for c in comparison['clause_lookup']], 'Different comparison domain')
    require(singles == len(comparison['single_host_exclusions']), 'Wrong individual exclusion count')
    expected = {tuple(r['orbits']): r['requires_joint_host_assignments'] for r in comparison['per_orbit_pair']}
    for key, value in counts.items():
        require(value == expected.get(key,0), 'Orbit-pair mismatch: ' + str(key))
    require(total == comparison['compatible_matches_requiring_both_hosts'], 'Global mismatch')
    info = {'sample':323,'canonical_source_commit':'b64214ec2bc8459016e98b38bdd3a4be5cb333ce',
            'geometry_source_commit':'43632892ae860022331c6357198d9d4972ce89c4',
            'input_banks_sha256':[sha256(p.read_bytes()).hexdigest() for p in (args.first_bank,args.deeper_bank,args.new_bank)],
            'comparison_sha256':sha256(args.comparison.read_bytes()).hexdigest(),
            'verifier_sha256':sha256(Path(__file__).read_bytes()).hexdigest(),
            'distinct_clauses':len(clauses),'sparse_direction_value_facts':len(facts),
            'physically_rebuilt_signed_hosts':domain_count,'physical_fact_signatures':len(sig_frequency),
            'individually_excluded_signed_hosts':singles,'one_anchor_canonical_oracle_calls':oracle_calls,
            'directed_unsigned_candidates_passed_to_oracle':tested_unsigned_links,
            'unordered_joint_clause_matches_before_feasibility':sum(r[2] for r in pairs),
            'unordered_compatible_pairs_requiring_both_hosts':total,'orbit_pairs_checked_in_both_orders':len(pairs),
            'positive_orbit_pairs':sum(bool(r[3]) for r in pairs),
            'per_orbit_pair_columns':['left_orbit','right_orbit','joint_only_cartesian','joint_only_canonically_admitted'],
            'per_orbit_pair':pairs,'all_36_hosts_or_ambient_completion_proved':False}
    args.output.write_bytes(canonical(info) + b'\n')
    print('All', len(pairs), 'orbit pairs agree in both orders. Verified joint-only count', total, flush=True)


def bit_indices(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length()-1
        mask ^= low


if __name__ == '__main__':
    main()
