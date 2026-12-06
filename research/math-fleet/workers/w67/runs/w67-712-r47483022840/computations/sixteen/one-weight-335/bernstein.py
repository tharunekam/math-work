"""Verify the terminal cubic inequalities by integer Bernstein subdivision."""
import json
import sys
from pathlib import Path


def controls(k, tail, b, c, d):
    v = ((5*k+b)*k+c)*k+d
    slope = (15*k+2*b)*k+c
    quad = 15*k+b
    if tail:
        # Compactify s=k+y/(1-y), then multiply by (1-y)^3.
        return (3*v, slope, quad, 15)
    return (3*v,3*v+slope,3*v+2*slope+quad,3*(v+slope+quad+5))


def positive(coefficients, allow_left_zero, level=0):
    a,b,c,d = coefficients
    if min(a,d) < 0 or d == 0 or (a == 0 and not allow_left_zero):
        raise ValueError("invalid endpoint")
    # Bernstein basis functions are positive in the open unit interval.
    if min(coefficients) >= 0:
        return level
    if level >= 40:
        raise ValueError("no positive certificate after forty halvings")
    mid = a+3*b+3*c+d
    left = (8*a,4*(a+b),2*(a+2*b+c),mid)
    right = (mid,2*(b+2*c+d),4*(c+d),8*d)
    return max(positive(left,allow_left_zero,level+1),positive(right,False,level+1))


if __name__ == "__main__":
    rows = [list(map(int,line.split())) for line in Path(sys.argv[1]).read_text().splitlines()]
    assert rows and len(rows)==len(set(map(tuple,rows)))
    depth = max(positive(controls(*row),row[0]==0) for row in rows)
    print(json.dumps({"distinct_terminal_cubics":len(rows),"largest_subdivision_depth":depth,
                      "strictly_positive_for_positive_weights":True}))
