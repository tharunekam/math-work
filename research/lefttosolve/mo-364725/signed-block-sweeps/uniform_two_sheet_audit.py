#!/usr/bin/env python3
"""Check the uniform signed two-sheet construction without computing its very large minors."""
from collections import Counter, defaultdict
from itertools import combinations
import json

PATHS = [[[3,0],[3,2],[3,4],[1,4],[-1,4],[-3,4],[-3,2],[-3,0]],[[6,9],[6,7],[6,5],[6,3],[6,1],[6,-1],[6,-3],[6,-5],[6,-7],[6,-9],[6,-11],[4,-11],[2,-11],[0,-11],[-2,-11],[-4,-11],[-4,-9],[-6,-9]]]

def build(d):
    assert d >= 3 and d % 2
    edges, singular = [], [dict(), dict()]
    v_count, sheet_start = sum(len(p)-1 for p in PATHS), 0
    for path in PATHS:
        gate_count = len(path)-1
        for i in range(gate_count):
            a, b = sheet_start+i, sheet_start+(i+1)%gate_count
            sign = -1 if i+1 == gate_count else 1
            for j in range(2):
                coeff = (path[i][j]-path[i+1][j])//2
                if coeff:
                    singular[j][a] = coeff
            for _ in range((d-1)//2):
                vertices = range(v_count,v_count+d+1)
                v_count += d+1
                left, right = vertices[0], vertices[1]
                edges += [(a,left,1),(right,b,sign)]
                edges += [(x,y,1) for x,y in combinations(vertices,2) if (x,y)!=(left,right)]
        sheet_start += gate_count
    rows = [{a:1,b:-sign} for a,b,sign in edges] + singular
    return v_count,rows

def audit(d):
    size,rows=build(d)
    degrees=Counter(column for row in rows for column in row)
    assert set(degrees)==set(range(size)) and set(degrees.values())=={d}
    counts=Counter(tuple(sorted(pair)) for row in rows for pair in combinations(row,2))
    assert max(counts.values())==1
    pivots={}
    for row in rows:
        x=sum(1<<column for column in row)
        while x and x.bit_length() in pivots:
            x ^= pivots[x.bit_length()]
        if x: pivots[x.bit_length()]=x
    assert len(pivots)==size
    return dict(column_size=d,shape=[len(rows),size],maximum_column_intersection=1,
                binary_column_rank=len(pivots),singular_row_cardinalities=[len(r) for r in rows[-2:]])

if __name__=="__main__":
    print(json.dumps([audit(d) for d in (3,5,7,9)],indent=2))
