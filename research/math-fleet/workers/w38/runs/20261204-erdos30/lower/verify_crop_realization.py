#!/usr/bin/env python3
"""Exact crop-realization characterization and q=16 finite certificates."""
from itertools import combinations
import json
import math
from verify_singer_polarity_exact import datasets, difference_lookup


def points_after_cut(gaps,start):
    n = len(gaps)
    A = [0]
    for j in range(n-1):
        A.append(A[-1]+gaps[(start+j) % n])
    return tuple(A)


def forced_deletions(n,r,p):
    t = r-p
    assert 0 <= p <= r and 2*r <= n-1
    deleted = set(range(1,2*p,2)) | set(range(n-2,n-2*t-1,-2))
    assert len(deleted) == r
    assert 0 not in deleted and n-1 not in deleted
    assert all(abs(i-j) != 1 for i,j in combinations(deleted,2))
    return tuple(sorted(deleted))


def direct_rules(A,deleted,p,r):
    n = len(A)
    k = n-r
    kept = [i for i in range(n) if i not in deleted]
    target = A[p:p+k]
    assert len(kept) == len(target) == k
    for j in range(k-1):
        source_step = kept[j+1]-kept[j]
        source_gap = A[kept[j+1]]-A[kept[j]]
        target_gap = target[j+1]-target[j]
        assert source_step in (1,2)
        if source_step == 1 and source_gap != target_gap:
            return False
        if source_step == 2 and source_gap < target_gap:
            return False
    return True


def split_details(gaps,crop_start,r,p):
    n = len(gaps)
    k = n-r
    t = r-p
    start = (crop_start-p) % n
    A = points_after_cut(gaps,start)
    c = n-1-2*t
    inequalities = []
    for j in range(p):
        source = (2*j,2*j+2)
        target = (p+j,p+j+1)
        inequalities.append((source,target))
    for j in range(1,t+1):
        source = (c+2*j-2,c+2*j)
        target = (c+j-1,c+j)
        inequalities.append((source,target))
    assert len(inequalities) == r
    failures = []
    for source,target in inequalities:
        capacity = A[source[1]]-A[source[0]]
        required = A[target[1]]-A[target[0]]
        if not required < capacity:
            failures.append({'source_indices':source,'target_indices':target,
                             'available_merged_gap':capacity,'required_target_gap':required})
    deleted = forced_deletions(n,r,p)
    valid = not failures
    assert valid == direct_rules(A,deleted,p,r)
    target = A[p:p+k]
    span = target[-1]-target[0]
    return {'split_p':p,'source_start_index_in_cycle':start,'valid':valid,
            'forced_deleted_indices':deleted,'failures':failures,
            'span':span,'circumference':span+gaps[(start-1) % n],
            'normalized_output':tuple(a-target[0] for a in target)}


def unit_parent(D,v,unit):
    A = sorted(unit*d % v for d in D)
    return tuple(A[i+1]-A[i] for i in range(len(A)-1))+(v-A[-1]+A[0],)


def nonadjacent_deletions(n,r):
    return [T for T in combinations(range(1,n-1),r)
            if all(T[j+1]-T[j]>1 for j in range(r-1))]


def main():
    q = 16
    v = q*q+q+1
    n = q+1
    D,polynomial = datasets()[q]
    difference_lookup(D,v)
    units = [u for u in range(1,v) if math.gcd(u,v)==1]
    assert len(units)==144
    summary = []
    for r in range(1,q//2+1):
        k=n-r
        global_crop = v
        global_real = v
        global_circumference = v
        strict_parents = 0
        split_checks = 0
        for unit in units:
            gaps = unit_parent(D,v,unit)
            local_crop = v
            local_real = v
            for start in range(n):
                details = [split_details(gaps,start,r,p) for p in range(r+1)]
                split_checks += len(details)
                span = details[0]['span']
                assert all(d['span']==span for d in details)
                local_crop=min(local_crop,span)
                global_crop=min(global_crop,span)
                good=[d for d in details if d['valid']]
                if good:
                    local_real=min(local_real,span)
                    global_real=min(global_real,span)
                    global_circumference=min(global_circumference,min(d['circumference'] for d in good))
            strict_parents += local_real>local_crop
        summary.append({'r':r,'k':k,'unit_multipliers_checked':len(units),
                        'crop_starts_per_unit':n,'cut_splits_per_crop':r+1,
                        'exact_split_checks':split_checks,
                        'minimum_unrestricted_crop_span':global_crop,
                        'minimum_realizable_crop_span':global_real,
                        'minimum_realizable_circumference':global_circumference,
                        'unit_choices_with_strict_fixed_parent_obstruction':strict_parents})
    assert [(s['minimum_unrestricted_crop_span'],s['minimum_realizable_crop_span'],s['minimum_realizable_circumference']) for s in summary] == [(181,181,201),(163,163,181),(143,143,148),(128,128,133),(121,121,125),(98,98,104),(89,89,97),(71,71,80)]
    assert [s['unit_choices_with_strict_fixed_parent_obstruction'] for s in summary]==[0,0,0,0,0,0,24,24]

    gaps=unit_parent(D,v,29)
    assert gaps==(12,7,1,23,11,3,2,13,33,22,6,4,17,9,41,25,44)
    normalized_parent=points_after_cut(gaps,0)
    difference_lookup(normalized_parent,v)
    r=7;k=n-r
    all_cases=[(start,[split_details(gaps,start,r,p) for p in range(r+1)]) for start in range(n)]
    minimum_crop=min(cases[0]['span'] for start,cases in all_cases)
    valid_cases=[dict(d,crop_start_index=start) for start,cases in all_cases for d in cases if d['valid']]
    minimum_real=min(d['span'] for d in valid_cases)
    assert (minimum_crop,minimum_real)==(105,109)
    failed_minima=[{'crop_start_index':start,'cuts':cases} for start,cases in all_cases if cases[0]['span']==minimum_crop]
    assert all(not d['valid'] for row in failed_minima for d in row['cuts'])
    successful_witness=next(d for d in valid_cases if d['span']==minimum_real)

    # Independent source-pattern enumeration, without presuming the theorem's pattern.
    deletion_patterns=nonadjacent_deletions(n,r)
    assert len(deletion_patterns)==36
    independent_checks=0
    independent_minimum=v
    legal_pattern_count=0
    for source_start in range(n):
        A=points_after_cut(gaps,source_start)
        for p in range(r+1):
            actual=[]
            for T in deletion_patterns:
                independent_checks+=1
                if direct_rules(A,T,p,r):actual.append(T)
            crop_start=(source_start+p)%n
            expected=split_details(gaps,crop_start,r,p)
            assert actual==([forced_deletions(n,r,p)] if expected['valid'] else [])
            if actual:
                legal_pattern_count+=len(actual)
                independent_minimum=min(independent_minimum,A[p+k-1]-A[p])
    assert independent_checks==4896 and independent_minimum==109
    print(json.dumps({'status':'PASS','arithmetic':'exact integers only',
        'scope':'Consecutive crops of the specified Singer parents; all 144 q=16 unit multipliers, cyclic starts, and complementary outer cuts.',
        'construction':{'q':q,'v':v,'primitive_binary_polynomial_as_integer':polynomial,'canonical_trace_zero_set':D},
        'affine_comparison':summary,
        'fixed_parent_counterexample':{'unit':29,'normalized_D':normalized_parent,'cyclic_gaps':gaps,'r':r,'k':k,
            'minimum_unrestricted_crop_span':minimum_crop,'minimum_realizable_crop_span':minimum_real,
            'rejected_minimum_crops':failed_minima,'successful_minimum_witness':successful_witness,
            'independent_deletion_patterns_per_cut':len(deletion_patterns),'independent_checks':independent_checks,
            'independent_legal_cases':legal_pattern_count,'independent_minimum_realizable_span':independent_minimum},
        'limitation':'No gap after optimizing all affine copies was found at q=16. These tests do not exclude arbitrary nonconsecutive parent subsets or prove an asymptotic obstruction.'},indent=2))


if __name__=='__main__':
    main()
