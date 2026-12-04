#!/usr/bin/env python3
"""Prove saturation of the line incidence matrix using only unimodular operations."""
import hashlib
import json
from pathlib import Path

def smith_units(matrix):
    h=len(matrix);w=len(matrix[0]);r=0
    while r<h:
        pivot=next(((i,j) for i in range(r,h) for j in range(r,w)
                    if abs(matrix[i][j])==1),None)
        if pivot is None:
            assert not any(x for row in matrix[r:] for x in row[r:])
            return r
        i,j=pivot
        matrix[r],matrix[i]=matrix[i],matrix[r]
        for row in matrix:
            row[r],row[j]=row[j],row[r]
        if matrix[r][r]<0:matrix[r]=[-x for x in matrix[r]]
        for i in range(r+1,h):
            z=matrix[i][r]
            if z:matrix[i]=[v-z*u for v,u in zip(matrix[i],matrix[r])]
        for j in range(r+1,w):
            matrix[r][j]=0  # subtract matrix[r][j] times pivot column, zero elsewhere
        r+=1
    return r

def main():
    grid=[(x,y) for x in range(-2,3) for y in range(-2,3)]
    source=Path(__file__);data=source.with_name('grid-lines.json')
    cases={}
    for ratio,info in json.loads(data.read_text())['cases'].items():
        matrix=[[int(x==a) for x,y in grid] for a in range(-2,3)]
        for line in info['complete_nonvertical_lines']:
            mult={(x,y):m for x,y,m in line['nodes']}
            matrix.append([mult.get(c,0) for c in grid])
        r=smith_units(matrix)
        assert r==len(matrix)-1
        cases[ratio]=dict(lines=len(matrix),smith_unit_factors=r,nullity=1)
    print(json.dumps(dict(source_sha256=hashlib.sha256(source.read_bytes()).hexdigest(),
                          grid_lines_sha256=hashlib.sha256(data.read_bytes()).hexdigest(),
                          cases=cases),indent=2))

if __name__=='__main__':main()
