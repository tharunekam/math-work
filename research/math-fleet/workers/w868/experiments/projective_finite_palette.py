"""Enumerate all triangle signatures for the second-sign word on seven ordered positions."""
from itertools import combinations, product
import json


def sig(x, s):
    return x[s[0]] + 3*x[s[1]] + 9*x[s[2]]


def all_patterns():
    supports=list(combinations(range(7),5))
    words={s:tuple(0 if i not in s else 2 if i==s[1] else 1 for i in range(7)) for s in supports}
    by_vector={w:s for s,w in words.items()}
    patterns=set()
    sums=0
    for a, u in words.items():
        for b,v in words.items():
            c=by_vector.get(tuple((i+j)%3 for i,j in zip(u,v)))
            if c is None:continue
            sums+=1
            for x in product(range(3),repeat=7):
                y=tuple((i+j)%3 for i,j in zip(x,u))
                patterns.add(tuple(sorted([sig(x,a),sig(y,b),sig(x,c)])))
    line_rows=set()
    for x in product(range(3),repeat=3):
        line_rows.add(tuple(sorted(sum(((v+j*d)%3)*3**i for i,(v,d) in enumerate(zip(x,(1,2,1)))) for j in range(3))))
    return sums,patterns | line_rows



FOUR = [0,0,0,1,0,1,2,1,2,0,0,0,3,3,1,0,2,2,2,1,3,3,3,1,2,3,2]


def verify():
    summed, rows = all_patterns()
    assert len(FOUR) == 27 and set(FOUR) == set(range(4))
    assert all(len({FOUR[v] for v in face}) >= 2 for face in rows)
    assert summed == 6 
    return {"positive_ordered_faces": summed, "signature_triples": len(rows),
            "colours": 4, "weights": [1, 3, 9], "colour_table": FOUR}


if __name__ == "__main__":
    print(json.dumps(verify(), sort_keys=True))
