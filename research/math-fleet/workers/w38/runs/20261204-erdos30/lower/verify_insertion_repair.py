#!/usr/bin/env python3
"""Exact insertion-repair formula: exhaustive finite sanity check.

The mathematical proof is in insertion-repair-matching.md.  This program checks
all Sidon subsets of {0,...,15} and outsiders in {-2,...,17}, plus explicit
repeated-summand, midpoint, parallel-intersection, and cycle examples.
"""
from itertools import combinations, combinations_with_replacement
from functools import lru_cache
from collections import Counter
import json

def is_sidon(D):
    sums = [a+b for a,b in combinations_with_replacement(D,2)]
    return len(sums) == len(set(sums))

def blockers(D,x):
    assert is_sidon(D) and x not in D
    S = set(D)
    rows = []
    for b,c in combinations_with_replacement(D,2):
        a = b+c-x
        if a in S:
            assert a not in (b,c)
            rows.append((a,b,c,frozenset((a,b,c))))
    midpoint = [frozenset((b,c)) for b,c in combinations_with_replacement(D,2) if b+c == 2*x]
    assert len(midpoint) <= 1
    assert all(len(e) == 2 for e in midpoint)
    # The theorem can use an indexed edge family, but over Z these sets are distinct.
    assert len({e for a,b,c,e in rows}) == len(rows)
    output_memberships = Counter(a for a,b,c,e in rows)
    # A diagonal input b=c contributes one membership, not two.
    input_memberships = Counter(z for a,b,c,e in rows for z in set((b,c)))
    edge_memberships = Counter(z for a,b,c,e in rows for z in e)
    assert max(output_memberships.values(),default=0) <= 1
    assert max(input_memberships.values(),default=0) <= 1
    assert max(edge_memberships.values(),default=0) <= 2
    # Retain distinct shared marks as parallel graph edges for this assertion.
    oriented_shared_marks = []
    for z,count in edge_memberships.items():
        if count != 2:
            continue
        out = [i for i,(a,b,c,e) in enumerate(rows) if a == z]
        inp = [i for i,(a,b,c,e) in enumerate(rows) if z in (b,c)]
        assert len(out) == len(inp) == 1 and out[0] != inp[0]
        oriented_shared_marks.append((out[0],inp[0],z))
    outdegrees = Counter(i for i,j,z in oriented_shared_marks)
    assert max(outdegrees.values(),default=0) <= 1
    unseen = set(range(len(rows)))
    while unseen:
        start = min(unseen); component = {start}; frontier = [start]
        while frontier:
            a = frontier.pop()
            for i,j,z in oriented_shared_marks:
                b = j if i == a else i if j == a else None
                if b is not None and b not in component:
                    component.add(b); frontier.append(b)
        edge_count = sum(i in component for i,j,z in oriented_shared_marks)
        assert edge_count <= len(component)
        unseen -= component
    return rows, midpoint[0] if midpoint else None

def matching_number(edges):
    # A simple graph suffices: distinct common marks are alternative witnesses
    # for the same matching edge, not two simultaneously usable matching edges.
    adjacency = [sum(1 << j for j,f in enumerate(edges) if i != j and e & f)
                 for i,e in enumerate(edges)]
    @lru_cache(None)
    def search(mask):
        if not mask:
            return 0
        bit = mask & -mask
        i = bit.bit_length()-1
        rest = mask ^ bit
        best = search(rest)
        partners = adjacency[i] & rest
        while partners:
            other = partners & -partners
            partners ^= other
            best = max(best,1+search(rest ^ other))
        return best
    return search((1 << len(edges))-1)

def ordinary_formula(edges):
    return len(edges)-matching_number(edges)

def full_formula(rows,midpoint):
    edges = [e for a,b,c,e in rows]
    if midpoint is None:
        return ordinary_formula(edges)
    return min(1+ordinary_formula([e for e in edges if y not in e]) for y in midpoint)

def brute_ordinary_cover(D,edges):
    for size in range(len(D)+1):
        for T in combinations(D,size):
            if all(set(T) & e for e in edges):
                return size
    raise AssertionError('nonempty edges must have a cover')

def brute_full_repair(D,x):
    # Independently checks the actual Sidon property, not merely the blocker list.
    for size in range(len(D)+1):
        for T in combinations(D,size):
            A = tuple(sorted((set(D)-set(T)) | {x}))
            if is_sidon(A):
                return size
    raise AssertionError('deleting all old marks leaves a singleton')

N = 15
counts = Counter()
max_set_size = 0
for size in range(N+2):
    # Distinct positive differences of a Sidon set lie in {1,...,N}.
    if size*(size-1)//2 > N:
        break
    for D in combinations(range(N+1),size):
        if not is_sidon(D):
            continue
        counts['sidon_sets'] += 1
        max_set_size = max(max_set_size,size)
        for x in range(-2,N+3):
            if x in D:
                continue
            rows,midpoint = blockers(D,x)
            edges = [e for a,b,c,e in rows]
            assert ordinary_formula(edges) == brute_ordinary_cover(D,edges),(D,x,'ordinary')
            assert full_formula(rows,midpoint) == brute_full_repair(D,x),(D,x,'full')
            counts['outsider_cases'] += 1
            diagonal = any(b == c for a,b,c,e in rows)
            counts['with_repeated_input'] += diagonal
            counts['with_midpoint_pair'] += midpoint is not None
            counts['with_both_special_cases'] += diagonal and midpoint is not None
            counts['with_two_shared_marks_between_blockers'] += any(len(e & f) > 1 for e,f in combinations(edges,2))

expected = {'sidon_sets':1919,'outsider_cases':31180,'with_repeated_input':9452,
            'with_midpoint_pair':4748,'with_both_special_cases':1752,
            'with_two_shared_marks_between_blockers':2166}
assert dict(counts) == expected

examples = []
for D,x in [((0,1,3,7),-1),((-1,1,2),0),((-32,11,21,100,111,132),0)]:
    rows,midpoint = blockers(D,x)
    edges = [e for a,b,c,e in rows]
    ordinary = ordinary_formula(edges)
    repaired = full_formula(rows,midpoint)
    assert ordinary == brute_ordinary_cover(D,edges)
    assert repaired == brute_full_repair(D,x)
    examples.append({'D':D,'x':x,
                     'ordinary_blockers':[{'a':a,'b':b,'c':c,'edge':sorted(e)} for a,b,c,e in rows],
                     'midpoint_pair':None if midpoint is None else sorted(midpoint),
                     'matching_number':matching_number(edges),
                     'minimum_ordinary_cover':ordinary,'minimum_actual_repair':repaired})

print(json.dumps({'scope':{'old_sets':'every Sidon subset of {0,...,15}, including the empty set',
                           'outsiders':'every x in {-2,...,17} outside the old set',
                           'maximum_old_set_size':max_set_size,
                           'extra_examples':len(examples)},
                  'counts':dict(counts),'examples':examples,'status':'PASS',
                  'limitation':'Exact local repair identity only. This supplies no uniform Singer puncture budget or Erdos 30 proof.'},indent=2))
