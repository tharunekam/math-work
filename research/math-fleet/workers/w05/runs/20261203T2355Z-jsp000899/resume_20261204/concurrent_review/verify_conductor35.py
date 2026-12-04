"""Verify the independent-set certificate in an independently constructed F_2401."""
from itertools import combinations, product
import json
from pathlib import Path

# Use the fifth cyclotomic polynomial, irreducible over F7 because 7 mod 5 has order four.
elts = tuple(product(range(7), repeat=4))
zero = (0,0,0,0)
one = (1,0,0,0)
def plus(x,y): return tuple((i+j)%7 for i,j in zip(x,y))
def minus(x,y): return tuple((i-j)%7 for i,j in zip(x,y))
def times(x,y):
    # Convolution with u^5=1, followed by removal of u^4 via 1+u+u²+u³+u⁴=0.
    result = [0]*5
    for i, a in enumerate(x):
        for j,b in enumerate(y):
            result[(i+j)%5]+=a*b
    return tuple((v-result[4])%7 for v in result[:4])

def run():
    primitive=None
    for g in elts[1:]:
        powers=[one]
        item=g
        while item!=one:
            powers.append(item)
            item=times(item,g)
        if len(powers)==2400:
            primitive=g
            break
    assert primitive is not None and len(set(powers))==2400
    nonzero=set(powers)
    fifths=set(powers[::5])
    subfield=set(powers[::50])|{zero}
    roots=[t for t in powers if plus(plus(times(times(t,t),times(t,t)),t),one)==zero]
    assert len(roots)==4
    t=roots[0]
    def map_code(n):
        # Evaluate its degree-three base-seven coefficient list at a root t of the other modulus.
        value=zero
        for j in (3,2,1,0):
            value=plus(times(value,t),((n//7**j)%7,0,0,0))
        return value
    maps=[map_code(k) for k in range(2401)]
    assert len(set(maps))==2401
    candidates={y for y in nonzero if y in fifths and minus(y,one) in fifths}
    outside=candidates-subfield
    assert (len(fifths),len(subfield),len(candidates),len(outside))==(480,49,119,72)
    stored=Path(__file__).resolve().parents[1] / "global_forcing" / "conductor35_residue.json"
    rows=json.loads(stored.read_text())["certificates"]
    assert len(rows)==len(outside) and {maps[r["third"]] for r in rows}==outside
    color_counts={}
    for row in rows:
        a=maps[row["third"]]
        neighbors={y for y in candidates if minus(y,a) in fifths}
        blocks=[[maps[n] for n in group] for group in row["independent_sets"]]
        listed=[v for group in blocks for v in group]
        assert len(listed)==len(set(listed))==row["available"]
        assert set(listed)==neighbors
        assert all(minus(x,y) not in fifths for group in blocks for x,y in combinations(group,2))
        color_counts[len(blocks)]=color_counts.get(len(blocks),0)+1
    print("Fifth-power subgroup, pair extensions, non-F49 extensions:",len(fifths),len(candidates),len(outside))
    print("Proper-coloring counts by number of classes:",sorted(color_counts.items()))
    print("Normalized clique containing a non-F49 point has size at most",3+max(color_counts))
    assert 3+max(color_counts)==12
if __name__=="__main__":
    run()
