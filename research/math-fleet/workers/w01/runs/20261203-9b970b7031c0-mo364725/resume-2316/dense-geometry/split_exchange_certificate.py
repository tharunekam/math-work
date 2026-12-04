"""Exact signed minors after splitting an actual tree across one external double pair."""
from collections import Counter
from itertools import combinations, permutations, product
import json


def det(columns):
    total = 0
    for perm in permutations(range(4)):
        inv = sum(perm[i] > perm[j] for i,j in combinations(range(4),2))
        term = (-1)**inv
        for i,j in enumerate(perm):
            term *= columns[j][i]
        total += term
    return total


def run():
    outcomes=[]
    for y,w,h1,h2 in product((0,1),repeat=4):
        # Sides of the tree cut: x=0, z=1. The old rows are a,p,j.
        cols = [(0,1,2,y), (0,1,-2,-1-w), (1,0,2,1), (1,0,-2,-y-w),
                (0,2,1,h1), (0,-2,1,h2), (1,2,0,0), (1,-2,0,0)]
        for choice in combinations(range(len(cols)),4):
            value=det([cols[k] for k in choice])
            if abs(value)==1:
                outcomes.append(dict(bits=[y,w,h1,h2],basis=choice,determinant=value))
                break
        else:
            raise AssertionError((y,w,h1,h2))
    return dict(signed_columns=['G+','G-','A+','A-','H+','H-','B+','B-'],
                zero_based_bases=True, exact_results=outcomes)


if __name__=='__main__':
    print(json.dumps(run(),indent=2))
