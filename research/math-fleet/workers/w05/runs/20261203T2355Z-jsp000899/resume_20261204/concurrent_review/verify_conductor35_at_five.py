"""Verify the independent-set certificate in an independently constructed F_15625."""
from itertools import combinations, product
import json
from pathlib import Path

# Use the seventh cyclotomic polynomial, irreducible over F5 because 5 mod 7 has order six.
elts = tuple(product(range(5), repeat=6))
zero = (0,0,0,0,0,0)
one = (1,0,0,0,0,0)
def plus(x,y): return tuple((i+j)%5 for i,j in zip(x,y))
def minus(x,y): return tuple((i-j)%5 for i,j in zip(x,y))
def times(x,y):
    # Convolution with u^7=1, followed by removal of u^6 via the seventh cyclotomic polynomial.
    result = [0]*7
    for i, a in enumerate(x):
        for j,b in enumerate(y):
            result[(i+j)%7]+=a*b
    return tuple((v-result[6])%5 for v in result[:6])

def run():
    primitive=None
    for g in elts[1:]:
        powers=[one]
        item=g
        while item!=one:
            powers.append(item)
            item=times(item,g)
        if len(powers)==15624:
            primitive=g
            break
    assert primitive is not None and len(set(powers))==15624
    nonzero=set(powers)
    ninths=set(powers[::9])
    subfield=set(powers[::126])|{zero}
    two=plus(one,one)
    roots=[t for j,t in enumerate(powers) if plus(plus(powers[(6*j)%15624],t),two)==zero]
    assert len(roots)==6
    t=roots[0]
    def map_code(n):
        # Evaluate its degree-five base-five coefficient list at a root t of the other modulus.
        value=zero
        for j in (5,4,3,2,1,0):
            value=plus(times(value,t),((n//5**j)%5,0,0,0,0,0))
        return value
    maps=[map_code(k) for k in range(15625)]
    assert len(set(maps))==15625
    candidates={y for y in nonzero if y in ninths and minus(y,one) in ninths}
    outside=candidates-subfield
    assert (len(ninths),len(subfield),len(candidates),len(outside))==(1736,125,279,156)
    stored=Path(__file__).resolve().parents[1] / "global_forcing" / "conductor35_p5.json"
    rows=json.loads(stored.read_text())["certificates"]
    assert len(rows)==len(outside) and {maps[r["third"]] for r in rows}==outside
    color_counts={}
    for row in rows:
        a=maps[row["third"]]
        neighbors={y for y in candidates if minus(y,a) in ninths}
        blocks=[[maps[n] for n in group] for group in row["independent_sets"]]
        listed=[v for group in blocks for v in group]
        assert len(listed)==len(set(listed))==row["available"]
        assert set(listed)==neighbors
        assert all(minus(x,y) not in ninths for group in blocks for x,y in combinations(group,2))
        color_counts[len(blocks)]=color_counts.get(len(blocks),0)+1
    print("Ninth-power subgroup, pair extensions, non-F125 extensions:",len(ninths),len(candidates),len(outside))
    print("Proper-coloring counts by number of classes:",sorted(color_counts.items()))
    print("Normalized clique containing a non-F125 point has size at most",3+max(color_counts))
    assert 3+max(color_counts)==16
if __name__=="__main__":
    run()
