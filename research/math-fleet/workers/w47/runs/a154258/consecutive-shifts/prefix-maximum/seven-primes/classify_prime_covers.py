"""Recover every admissible prime realization from exhaustive maximal-mask covers."""
from itertools import product
from math import isqrt
from pathlib import Path
import json
import sys

def is_odd_prime(n):
    return n >= 3 and n % 2 == 1 and all(n % d for d in range(3,isqrt(n)+1,2))

def classify(record):
    fib=[0,1]
    while len(fib)<34: fib.append(fib[-1]+fib[-2])
    points={fib[s]+fib[t]**2 for s in range(2,33) for t in range(2,17) if s%3 or t%3}
    finite=record["finite"]
    width,parity=finite["W"],finite["parity"]
    tuples={}
    for original,slots in zip(finite["covers"],record["slots"],strict=True):
        assert len(original)==len(slots)==7
        options=[]
        for slot in slots:
            offsets=slot["pos"]
            assert len(offsets)>=2 and not slot["sq"] and not slot["lin"]
            actual=[a for a in slot["low"] if a%2==parity]
            assert actual
            options.append(actual)
        for anchors in product(*options):
            if len(set(anchors))!=7: continue
            # Larger indices contribute at least F_33 or F_17 squared.
            assert max(anchors)+width-1 < min(fib[33],fib[17]**2)
            if not all(any(a+j in points for a in anchors) for j in range(width)): continue
            anchors=tuple(sorted(anchors))
            q=next((p for p in (3,5,7) if len({a%p for a in anchors})==p),None)
            if q is not None:
                starts=sorted(a+q for a in anchors if a+q>=5 and all(is_odd_prime(a+q-b) for b in anchors))
                tuples[anchors]={"anchors":list(anchors),"q":q,"starts":starts}
            else:
                # All three resulting constellations have a first realization below 12,100.
                finder=(n for n in range(max(5,max(anchors)+3),12100)
                        if all(is_odd_prime(n-a) for a in anchors))
                first=next(finder)
                tuples[anchors]={"anchors":list(anchors),"q":None,"first_realization":first}
    result=[tuples[a] for a in sorted(tuples)]
    return {"width":width,"anchor_parity":parity,"maximal_covers":len(finite["covers"]),
            "enumeration_calls":finite["calls"],"possible_anchor_tuples":result}

if __name__=="__main__":
    records=[classify(json.loads(Path(p).read_text())) for p in sys.argv[1:]]
    print(json.dumps(sorted(records,key=lambda q:(q["width"],q["anchor_parity"])),indent=2))
