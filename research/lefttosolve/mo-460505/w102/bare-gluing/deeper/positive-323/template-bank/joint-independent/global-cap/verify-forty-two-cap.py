#!/usr/bin/env python3
"""Verify an absolute cap-extension upper bound using a partition into incompatible classes."""
import itertools
import json
import sys

data = json.load(open(sys.argv[1]))
def vec(x):
    return tuple(x // 3**j % 3 for j in range(7))
def code(v):
    return sum(x * 3**j for j, x in enumerate(v))
def point(v):
    return min(code(v), code((-x)%3 for x in v))
def rest(x,y):
    a,b = vec(x), vec(y)
    return [point(tuple((u+v)%3 for u,v in zip(a,b))),
            point(tuple((u-v)%3 for u,v in zip(a,b)))]
S = set(data['input_short_subset'])
ambient = {point(vec(x)) for x in range(1,2187)}
blocked = {q for a,b in itertools.combinations(S,2) for q in rest(a,b)}
assert len(ambient)==1093 and len(S)==42 and S<=ambient and not S & blocked
remaining = ambient - S - blocked
classes = data['incompatible_classes']
assert set().union(*map(set,classes))==remaining
assert sum(map(len,classes))==len(remaining)==162
for group in classes:
    assert all(S.intersection(rest(x,y)) for x,y in itertools.combinations(group,2))
assert len(S)+len(classes)==data['cap_upper']==110
print('42 fixed projective points, 162 available directions, 68 incompatible classes, maximum cap extension 110')
