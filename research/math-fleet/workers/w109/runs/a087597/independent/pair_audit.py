"""Verify ordinary A087597 witnesses and the first three samples of reduction R1.

Supply files of whitespace-separated rows (input index, input, output index, output).
With no arguments the adjacent positive/ directory supplies the initial census.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import json
import sys

def triangular(index):
    return index * (index + 1) // 2

def digit_difference(value):
    digits = [int(char) for char in reversed(str(value))]
    return sum(abs(a - b) * 10**i for i, (a,b) in enumerate(zip(digits, digits[1:])))

def word_extensions(first, second, width):
    # Read most-significant digit first. Two inserted blocks end with the preceding anchors.
    for left, right in combinations(range(len(first)), 2):
        if second[:left+1] != first[:left+1]:
            continue
        block1 = second[left+1:left+1+width]
        if block1[-1] != first[left]:
            continue
        if second[left+1+width:right+1+width] != first[left+1:right+1]:
            continue
        block2 = second[right+1+width:right+1+2*width]
        if block2[-1] != first[right] or second[right+1+2*width:] != first[right+1:]:
            continue
        yield first[:left+1] + block1*2 + first[left+1:right+1] + block2*2 + first[right+1:]

def audit(rows):
    assert rows == sorted(set(rows))
    for n, m, j, d in rows:
        assert triangular(n) == m and triangular(j) == digit_difference(m) == d
    bases = Counter()
    matched = []
    word_pairs = []
    lines = defaultdict(set)
    for (n, m, j, _), (n1, m1, j1, _) in combinations(rows, 2):
        if n1 <= n or j1 <= j:
            continue
        slope = Fraction(j1-j, n1-n)
        lines[slope, j-slope*n].update(((n,j),(n1,j1)))
        growth = len(str(m1)) - len(str(m))
        if m == 0 or growth < 2 or growth % 2:
            continue
        width = growth // 2
        base = 10**width
        bases[width] += 1
        n2 = n1 + base*(n1-n)
        j2 = j1 + base*(j1-j)
        if digit_difference(triangular(n2)) == triangular(j2):
            matched.append([n,n1,n2,j,j1,j2])
        extensions = list(word_extensions(str(m),str(m1),width))
        if extensions:
            word_pairs.append(dict(input_indices=[n,n1,n2], output_indices=[j,j1,j2],
                width=width, third_words=extensions, required_output=triangular(j2),
                actual_output=digit_difference(triangular(n2))))
    return dict(witnesses=len(rows), eligible_by_width=dict(sorted(bases.items())),
        total_pairs=sum(bases.values()), third_output_matches=matched, word_pairs=word_pairs,
        positive_slope_lines_with_three_samples=[
            dict(slope=str(slope),intercept=str(b),points=sorted(v))
            for (slope,b),v in sorted(lines.items()) if len(v)>=3])

if __name__ == "__main__":
    paths = list(map(Path,sys.argv[1:])) or sorted((Path(__file__).resolve().parents[1]/"positive").glob("range-*.txt"))
    assert paths
    rows = sorted(tuple(map(int,line.split())) for file in paths for line in file.read_text().splitlines() if line)
    print(json.dumps(audit(rows),indent=2))
