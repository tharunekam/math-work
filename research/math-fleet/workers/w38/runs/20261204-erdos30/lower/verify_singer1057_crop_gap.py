#!/usr/bin/env python3
"""Exact q=32 gap between unrestricted and puncture-realizable Singer crops.

Every calculation is over integers.  This is a finite certificate, not an
asymptotic claim or a formal Lean proof.  See singer1057-crop-gap.md for scope.
"""
from collections import defaultdict
from itertools import combinations
from math import comb, gcd
import json

from verify_singer_polarity_exact import singer_binary, difference_lookup
from verify_crop_realization import points_after_cut, split_details


def direct_compression_check(source, deleted, crop_start, crop_size):
    """Check the original compression rules, without the forced-pattern formula."""
    retained = [i for i in range(len(source)) if i not in deleted]
    target = source[crop_start:crop_start+crop_size]
    assert len(retained) == len(target) == crop_size
    for j in range(crop_size-1):
        left, right = retained[j:j+2]
        old_gap = source[right]-source[left]
        new_gap = target[j+1]-target[j]
        assert right-left in (1, 2) and new_gap > 0
        if right-left == 1 and new_gap != old_gap:
            return False
        if right-left == 2 and new_gap > old_gap:
            return False
    return True


def all_nonadjacent_patterns(n, r):
    # If T_i are increasing nonadjacent indices in {1,...,n-2}, then
    # Y_i=T_i-i are strictly increasing in {1,...,n-r-1}, and conversely.
    result = [tuple(y+i for i, y in enumerate(Y))
              for Y in combinations(range(1, n-r), r)]
    assert len(result) == comb(n-r-1, r)
    assert len(set(result)) == len(result)
    assert all(len(T) == r and all(1 <= t <= n-2 for t in T)
               and all(b-a >= 2 for a, b in zip(T, T[1:])) for T in result)
    return result


def main():
    q, polynomial, r = 32, 32771, 15
    v, n = q*q+q+1, q+1
    k = n-r
    D = singer_binary(q, polynomial)
    difference_lookup(D, v)
    units = [u for u in range(1, v) if gcd(u, v) == 1]
    assert len(units) == 900
    groups = defaultdict(list)
    for u in units:
        groups[tuple(sorted(u*d % v for d in D))].append(u)
    assert len(groups) == 60
    assert all(len(group) == 15 for group in groups.values())

    patterns = all_nonadjacent_patterns(n, r)
    assert len(patterns) == 136
    min_crop_18 = v
    min_crop_19 = v
    min_realizable_18 = v
    crop_checks = split_checks = independent_checks = 0
    strict_parents = 0
    low_targets = []
    witnesses_339 = []
    witnesses_342 = []
    witnesses_366 = []
    group_report = []

    for parent, equivalent_units in sorted(groups.items()):
        difference_lookup(parent, v)
        gaps = tuple(b-a for a, b in zip(parent, parent[1:]))+(v-parent[-1]+parent[0],)
        local_crop = local_real = v
        local_19 = v
        for start in range(n):
            crop_checks += 1
            span_19 = sum(gaps[(start+j) % n] for j in range(k))
            local_19 = min(local_19, span_19)
            min_crop_19 = min(min_crop_19, span_19)
            if span_19 == 366:
                witnesses_366.append({'unit':equivalent_units[0], 'crop_start':start})
            details = [split_details(gaps, start, r, p) for p in range(r+1)]
            split_checks += len(details)
            span = sum(gaps[(start+j) % n] for j in range(k-1))
            assert all(d['span'] == span for d in details)
            local_crop = min(local_crop, span)
            min_crop_18 = min(min_crop_18, span)
            good = [d for d in details if d['valid']]
            if good:
                local_real = min(local_real, span)
                min_realizable_18 = min(min_realizable_18, span)
            if span == 339:
                witnesses_339.append({'unit':equivalent_units[0], 'crop_start':start})
            if span == 342:
                for d in good:
                    witnesses_342.append(dict(d, unit=equivalent_units[0], crop_start=start,
                                              normalized_parent=points_after_cut(gaps,d['source_start_index_in_cycle']),
                                              cyclic_gaps=gaps))
            if span < 342:
                assert not good
                direct_legal = []
                for p in range(r+1):
                    source = points_after_cut(gaps, (start-p) % n)
                    for T in patterns:
                        independent_checks += 1
                        if direct_compression_check(source, T, p, k):
                            direct_legal.append({'split_p':p, 'deleted':T})
                assert not direct_legal
                low_targets.append({'unit':equivalent_units[0], 'equivalent_units':equivalent_units,
                                    'crop_start':start, 'span':span,
                                    'first_failed_inequality_per_cut':[
                                        {'split_p':d['split_p'], **d['failures'][0]} for d in details],
                                    'independent_patterns_per_cut':len(patterns),
                                    'independent_legal_cases':direct_legal})
        strict_parents += local_real > local_crop
        group_report.append({'representative_unit':equivalent_units[0], 'equivalent_units':equivalent_units,
                             'minimum_18_crop_span':local_crop,
                             'minimum_18_realizable_crop_span':local_real,
                             'minimum_19_crop_span':local_19})

    assert crop_checks == 60*33 == 1980
    assert split_checks == 60*33*16 == 31680
    assert (min_crop_18, min_realizable_18, min_crop_19) == (339, 342, 366)
    assert strict_parents == 40
    assert independent_checks == len(low_targets)*16*136
    assert witnesses_339 and witnesses_342 and witnesses_366
    witness = min(witnesses_342, key=lambda d:(d['unit'],d['crop_start'],d['split_p']))
    source = witness['normalized_parent']
    assert direct_compression_check(source,witness['forced_deleted_indices'],witness['split_p'],k)
    output = witness['normalized_output']
    positive_differences = [b-a for a,b in combinations(output,2)]
    assert len(positive_differences) == len(set(positive_differences)) == 153
    assert output[0] == 0 and output[-1] == 342
    witness['sorted_positive_differences'] = sorted(positive_differences)

    print(json.dumps({
        'status':'PASS', 'arithmetic':'exact integers only',
        'construction':{'q':q,'v':v,'n':n,'r':r,'k':k,
                        'binary_primitive_polynomial_as_integer':polynomial,
                        'canonical_trace_zero_set':D,
                        'ordered_cyclic_differences_verified_per_parent':v-1},
        'coverage':{'all_units':len(units),'distinct_unit_sets':len(groups),
                    'units_per_identical_set':15,'cyclic_starts_per_set':n,
                    'crop_checks':crop_checks,'complementary_cuts_per_crop':r+1,
                    'split_checks':split_checks,
                    'nonadjacent_patterns_per_cut':len(patterns),
                    'independent_pattern_checks_for_all_targets_below_342':independent_checks},
        'results':{'minimum_unrestricted_18_crop_span':min_crop_18,
                   'minimum_realizable_18_crop_span':min_realizable_18,
                   'minimum_unrestricted_19_crop_span':min_crop_19,
                   'distinct_parents_with_strict_18_crop_obstruction':strict_parents,
                   'targets_with_18_crop_span_below_342':len(low_targets)},
        'unrestricted_18_minimum_witnesses':witnesses_339,
        'unrestricted_19_minimum_witnesses':witnesses_366,
        'realizable_18_minimum_witness':witness,
        'all_rejected_targets_below_342':low_targets,
        'all_unit_groups':group_report,
        'subset_extension':'Any 18-point subset of an affine parent with span below 342 is consecutive: otherwise its hull contains at least 19 parent points, contradicting the verified 19-point minimum 366. Thus no permitted r=15 compression whose output is contained in an integer translate of its own normalized source parent has span below 342.',
        'limitations':'This finite certificate does not exclude compressions leaving their original affine parent, does not use the asymptotic rigidity theorem at q=32,r=15, and proves no uniform Erdos-30 lower bound.'
    }, indent=2))


if __name__ == '__main__':
    main()
