"""Check rank obstructions in the normalized projective realizations of the five maximum marks."""
import argparse
import hashlib
import json
from collections import Counter
from itertools import combinations
from pathlib import Path


def matrix_of_marks(labels):
    return [[label // 3**i % 3 for label in labels] for i in range(7)]


def gram(columns):
    return [[sum(x*y for x, y in zip(left, right)) % 3 for right in columns] for left in columns]


def echelon(matrix):
    rows = [[x % 3 for x in row] for row in matrix]
    r = 0
    for j in range(len(rows[0])):
        pivot = next((i for i in range(r, len(rows)) if rows[i][j]), None)
        if pivot is None:
            continue
        rows[r], rows[pivot] = rows[pivot], rows[r]
        inv = rows[r][j]
        rows[r] = [x*inv % 3 for x in rows[r]]
        for i in range(r+1,len(rows)):
            k=rows[i][j]
            rows[i] = [(x-k*y) % 3 for x,y in zip(rows[i],rows[r])]
        r += 1
        if r == len(rows):
            break
    return r


def determinant(matrix):
    # Independent integer Bareiss elimination, reduced modulo three only at the end.
    a = [row[:] for row in matrix]
    n = len(a)
    prev, sign = 1, 1
    for k in range(n-1):
        if a[k][k] == 0:
            p = next((r for r in range(k+1,n) if a[r][k]),None)
            if p is None:
                return 0
            a[k],a[p]=a[p],a[k]
            sign=-sign
        for i in range(k+1,n):
            for j in range(k+1,n):
                num=a[k][k]*a[i][j]-a[i][k]*a[k][j]
                assert num % prev == 0
                a[i][j]=num//prev
        prev=a[k][k]
    return sign*a[-1][-1]


def inspect(labels, expected_span):
    # Labels 0..4 are the maxima; labels 5..13 are the weight-one points.
    # The spare occupant(s) after them can have weight two or three.
    assert len(labels) in (15,16) and len(set(labels))==len(labels)
    base=matrix_of_marks(labels[:14])
    assert echelon(base)==expected_span
    cov=gram(base)
    r=echelon(cov)
    for indices in combinations(range(7),r):
        submatrix=[[cov[i][j] for j in indices] for i in indices]
        det=determinant(submatrix) % 3
        if det:
            return r, dict(rows=list(indices), determinant_mod_3=det)
    raise ValueError("No invertible principal minor of the claimed rank")


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check(full,lower):
    histogram=Counter()
    for line in full.read_text().splitlines():
        orbit,same,*labels=map(int,line.split())
        assert orbit==3 and same in (0,1)
        rank,_=inspect(labels,7)
        histogram[rank]+=1
    assert histogram=={5:70,6:46,7:140}
    witnesses=[]
    for line in lower.read_text().splitlines():
        if not line.startswith("quotient "):
            continue
        killed,*labels=map(int,line.split()[1:])
        rank,minor=inspect(labels,6)
        assert rank==6
        witnesses.append(dict(kernel=killed,labels=labels,minor=minor))
    assert len(witnesses)==4 and len({tuple(w['labels']) for w in witnesses})==4
    return dict(full_raw_sha256=sha(full),quotient_raw_sha256=sha(lower),
                full_rank_histogram=sorted(histogram.items()),rank_six_images=witnesses)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("full",type=Path)
    parser.add_argument("quotients",type=Path)
    args=parser.parse_args()
    print(json.dumps(check(args.full,args.quotients),indent=2))
