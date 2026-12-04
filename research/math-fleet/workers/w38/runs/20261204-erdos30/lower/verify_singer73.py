#!/usr/bin/env python3
"""Exact finite q=8 Singer puncture certificate; no nonstandard dependencies.

This checks a finite construction and an exhaustive finite affine-crop bound.
It does not prove the uniform asymptotic Singer-puncture criterion or Erdos 30.
"""
import itertools
import json
import math
from fractions import Fraction

q = 8
v = q*q+q+1
D = (0, 4, 11, 17, 20, 48, 50, 58, 72)
n = len(D)
r = 3
k = n-r
assert (v,n,k) == (73,9,6)
assert tuple(sorted(set(D))) == D

# Each nonzero residue occurs exactly once as an oriented difference.
ordered_modular_differences = sorted((a-b) % v for a in D for b in D if a != b)
assert ordered_modular_differences == list(range(1,v))
D_positive_differences = sorted(b-a for a,b in itertools.combinations(D,2))
assert len(D_positive_differences) == len(set(D_positive_differences)) == 36
assert sorted(D_positive_differences + [v-d for d in D_positive_differences]) == list(range(1,v))

original_gaps = tuple(D[i+1]-D[i] for i in range(n-1))+(v-D[-1]+D[0],)
assert original_gaps == (4,7,6,3,28,2,8,14,1)
deleted_indices = (2,5,7)
assert len(set(deleted_indices)) == r
assert all((i-j) % n not in (1,n-1) for i,j in itertools.combinations(deleted_indices,2))
retained_indices = tuple(i for i in range(n) if i not in deleted_indices)
retained_original_marks = tuple(D[i] for i in retained_indices)
assert retained_original_marks == (0,4,17,20,50,72)

# Each replacement is attached to its precise original merged gap.
merges = (
    {'deleted_index':2, 'deleted_mark':11, 'gap_indices':(1,2), 'original_length':13, 'replacement':2},
    {'deleted_index':5, 'deleted_mark':48, 'gap_indices':(4,5), 'original_length':30, 'replacement':7},
    {'deleted_index':7, 'deleted_mark':58, 'gap_indices':(6,7), 'original_length':22, 'replacement':1},
)
for m in merges:
    assert D[m['deleted_index']] == m['deleted_mark']
    assert m['gap_indices'] == (m['deleted_index']-1,m['deleted_index'])
    assert sum(original_gaps[i] for i in m['gap_indices']) == m['original_length']
    assert 1 <= m['replacement'] <= m['original_length']

# Cut is the untouched original gap from 72 back to 0, of length one.
outer_cut_index = 8
assert outer_cut_index not in {i for m in merges for i in m['gap_indices']}
retained_old_cyclic_gaps = tuple(retained_original_marks[i+1]-retained_original_marks[i] for i in range(k-1))+(original_gaps[outer_cut_index],)
assert retained_old_cyclic_gaps == (4,13,3,30,22,1)
new_cyclic_gaps = (4,2,3,7,1,1)
assert new_cyclic_gaps[0] == original_gaps[0]
assert new_cyclic_gaps[2] == original_gaps[3]
assert new_cyclic_gaps[-1] == original_gaps[outer_cut_index]
assert (new_cyclic_gaps[1],new_cyclic_gaps[3],new_cyclic_gaps[4]) == tuple(m['replacement'] for m in merges)
B = [0]
for gap in new_cyclic_gaps[:-1]:
    B.append(B[-1]+gap)
B = tuple(B)
assert B == (0,4,6,9,16,17)
B_positive_differences = sorted(b-a for a,b in itertools.combinations(B,2))
assert B_positive_differences == list(range(1,14))+[16,17]
assert len(set(B_positive_differences)) == math.comb(k,2)
# Independent integer Sidon definition, allowing repeated summands.
B_unordered_pair_sums = [a+b for a,b in itertools.combinations_with_replacement(B,2)]
assert len(B_unordered_pair_sums) == len(set(B_unordered_pair_sums)) == math.comb(k+1,2)

S = sum(m['original_length'] for m in merges)
replacement_sum = sum(m['replacement'] for m in merges)
W = sum(new_cyclic_gaps)
R = Fraction(replacement_sum-S,1) + Fraction(2*r*v,n)
assert (S,replacement_sum,W) == (65,10,18)
assert W == v-S+replacement_sum
assert R == Fraction(-19,3)
assert B[-1]-B[0] == W-original_gaps[outer_cut_index] == 17

# All unit dilations and all circular starts.  Translation rotates these
# cyclic lists and introduces no additional gap pattern.  An arc containing
# any six marks contains six consecutive marks, so these 72*9 checks certify
# a lower bound for all six-mark subsets of every affine copy.
units = [u for u in range(1,v) if math.gcd(u,v) == 1]
assert len(units) == 72
crop_minima = []
minimum_witness = None
for u in units:
    A = sorted((u*d) % v for d in D)
    doubled = A+[a+v for a in A]
    candidates = [(doubled[i+k-1]-doubled[i],i) for i in range(n)]
    value,index = min(candidates)
    crop_minima.append(value)
    if minimum_witness is None or value < minimum_witness['span']:
        minimum_witness = {'unit':u,'start_index':index,'marks':doubled[index:index+k],'span':value}
assert len(crop_minima)*n == 648
assert min(crop_minima) == 21
expected_crop_minima = [21,21,25,21,26,25,26,21,21,26,23,25,23,26,23,21,26,21,25,26,23,23,25,25,25,23,25,26,23,23,23,21,26,26,25,21,21,25,26,26,21,23,23,23,26,25,23,25,25,25,23,23,26,25,21,26,21,23,26,23,25,23,26,21,21,26,25,26,21,25,21,21]
assert crop_minima == expected_crop_minima

# Independent finite check of the consequence that B is in no affine copy.
affine_copies = {tuple(sorted((u*d+t) % v for d in D)) for u in units for t in range(v)}
assert len(affine_copies) == 584
containing_B = sum(set(B).issubset(A) for A in affine_copies)
assert containing_B == 0
# Also check all 584 distinct affine copies and their arbitrary six-subsets.
min_integer_subset_span = min(C[-1]-C[0] for A in affine_copies for C in itertools.combinations(A,k))
assert min_integer_subset_span == 21

report = {
    'scope':'Finite q=8 compression witness only; uniform asymptotic criterion and Erdos 30 remain unproved.',
    'q':q,'modulus':v,'D':D,'D_size':n,
    'perfect_difference_check':{'ordered_difference_count':len(ordered_modular_differences),'sorted_ordered_residues':'exactly 1,...,72','positive_integer_differences':D_positive_differences},
    'original_cyclic_gaps':original_gaps,'deleted_indices_zero_based':deleted_indices,
    'deleted_marks':[D[i] for i in deleted_indices],
    'retained_indices_zero_based':retained_indices,'retained_original_marks':retained_original_marks,
    'position_map_old_to_new':list(zip(retained_original_marks,B)),
    'merges':merges,'outer_cut_original_gap_index':outer_cut_index,
    'retained_original_cyclic_gaps':retained_old_cyclic_gaps,'new_cyclic_gaps':new_cyclic_gaps,
    'B':B,'B_positive_differences':B_positive_differences,
    'B_unordered_pair_sum_count':len(B_unordered_pair_sums),'B_span':B[-1]-B[0],
    'budget':{'S':S,'replacement_sum':replacement_sum,'original_circumference':v,'new_circumference':W,'averaging_term':str(Fraction(2*r*v,n)),'R':str(R),'r_squared':r*r},
    'affine_crop_check':{'unit_count':len(units),'starts_per_unit':n,'total_circular_intervals':len(units)*n,'marks_per_interval':k,'minima_in_unit_order_1_to_72':crop_minima,'global_minimum_span':min(crop_minima),'minimum_witness':minimum_witness,'distinct_affine_copies':len(affine_copies),'affine_copies_containing_B':containing_B,'arbitrary_six_subsets_checked':len(affine_copies)*math.comb(n,k),'independent_minimum_integer_subset_span':min_integer_subset_span},
    'status':'PASS'
}
print(json.dumps(report,indent=2))
