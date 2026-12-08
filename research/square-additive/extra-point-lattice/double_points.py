"""Double exact points of the cubic product curve and verify all five rational cells."""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations
from math import gcd, prod
from pathlib import Path
import json

from extra_generators import root

TRIPLES = list(combinations(range(5),3))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("seeds",type=Path)
    ap.add_argument("points",type=Path)
    ap.add_argument("workspace",type=Path)
    args = ap.parse_args()
    source = args.seeds.read_bytes()
    seeds = json.loads(source)
    cols = [sorted(map(F,s[2]["original_five_labels"])) for s in seeds]
    known = [set(map(F,s[2]["original_four_offsets"])) for s in seeds]
    sums,half_counts = Counter(),Counter()
    found = defaultdict(dict)
    extras = defaultdict(set)
    finished = set()
    for line in args.points.read_text().splitlines():
        kind,*raw = line.split()
        if kind == "seed":
            i,n,mod,singular,ok = map(int,raw)
            assert i==len(finished) and half_counts[i]==ok
            finished.add(i)
            for k,v in (("abscissas",n),("prime_survivors",mod),("two_torsion",singular),("nonzero_y_rational_inputs",ok)):
                sums[k]+=v
            continue
        i,k,m,q = map(int,raw)
        assert gcd(m,q)==1
        half_counts[i]+=1
        x = F(m,q*q)
        a,b,c = [cols[i][j] for j in TRIPLES[k]]
        factors = (x+a,x+b,x+c)
        f = prod(factors)
        y = root(f)
        assert y is not None and y>0
        derivative = factors[0]*factors[1]+factors[0]*factors[2]+factors[1]*factors[2]
        doubled = derivative**2/(4*f)-(a+b+c)-2*x
        assert all(root(doubled+z) is not None for z in (a,b,c))
        if doubled in known[i]:
            sums["known_doublings"]+=1
            continue
        if doubled in extras[i,k]:
            sums["duplicate_doublings"]+=1
            continue
        extras[i,k].add(doubled)
        matches=[j for j,col in enumerate(cols[i]) if root(doubled+col) is not None]
        if len(matches)>=4:
            found[i][doubled]={"seed":i,"original_offset":str(doubled),"matching_label_indices":matches,
                "matching_original_labels":[str(cols[i][j]) for j in matches],"triple":k,
                "half_x":str(x),"half_y":str(y)}
    assert len(finished)==len(seeds)
    sums["distinct_extra_curve_points"]=sum(map(len,extras.values()))
    # Every file point uses shifted coordinates making the first cubic root zero.
    # The two remaining coefficients and every point are carried as exact rationals.
    inputs=[]
    for i,c in enumerate(cols):
        for k,ids in enumerate(TRIPLES):
            if not extras[i,k]:continue
            ca,cb,cc=[c[j] for j in ids]
            others=[v-ca for j,v in enumerate(c) if j not in ids]
            rows=sorted(known[i])+sorted(extras[i,k])
            inputs.append(" ".join(map(str,[10*i+k,cb-ca,cc-ca,*others,len(rows)])))
            for x in rows:
                y=prod(root(x+c[idx]) for idx in ids)
                inputs.append(f"{x+ca} {y}")
    content=("\n".join(inputs)+"\n").encode()
    (args.workspace/"half-generators.in").write_bytes(content)
    result=dict(source_sha256=sha256(source).hexdigest(),counts=sums,charts_with_extra_points=len(inputs)-sum(len(v)+4 for v in extras.values() if v),
        exact_half_input_sha256=sha256(args.points.read_bytes()).hexdigest(),exact_group_input_sha256=sha256(content).hexdigest(),
        direct_extra_four=[entry for table in found.values() for row,entry in table.items() if len(entry["matching_label_indices"])==4],
        direct_extra_five=[entry for table in found.values() for row,entry in table.items() if len(entry["matching_label_indices"])==5])
    (args.workspace/"half-points.json").write_text(json.dumps(result,indent=2)+"\n")
    print(sums,len(result["direct_extra_four"]),len(result["direct_extra_five"]),result["charts_with_extra_points"])


if __name__=="__main__":
    main()
