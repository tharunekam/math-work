"""Replay exact positive weighted witnesses and exhaust the smaller offsets at each extremizer."""
import csv
import gzip
import hashlib
import io
import itertools
import json
import math
from pathlib import Path
import sys

previous, prefix = map(Path, sys.argv[1:])
prior = gzip.decompress(previous.read_bytes())
assert hashlib.sha256(prior).hexdigest() == "5a2537022e4caf3a70f452879127c08b9f42c844d175a02da8a80dd903fde618"
rows = gzip.decompress(prefix.with_suffix(".csv.gz").read_bytes())
report = json.loads(prefix.with_suffix(".json").read_text())
assert hashlib.sha256(rows).hexdigest() == report["rowsSHA256"]
keys = [int(r["k"]) for r in csv.DictReader(io.StringIO(prior.decode()))]
assert len(keys) == 136896 and len(set(keys)) == len(keys)
peaks = [[], []]
upper_counts = [{}, {}]
for i, record in enumerate(csv.DictReader(io.StringIO(rows.decode()))):
    k = int(record["k"])
    assert k == keys[i]
    p = 278460*k+1
    for mode, limit in enumerate((69, 54)):
        name = ("first", "either")[mode]
        gap, a, b = (int(record[f"{name}_{z}"]) for z in ("F", "a", "b"))
        branch = int(record["either_branch"]) if mode else 0
        assert branch in (0,1) and gap % 5 == 4 and 4 <= gap <= limit
        x = (p+gap)//5
        num = a + (p if branch else 1)*b
        assert a > 0 and b > 0 and x%a == x%b == num%gap == 0
        assert p < 5*x <= 3*p and 5*x-p == gap
        s = num//gap
        y, z = sorted((p*(x//a)*s, (1 if branch else p)*(x//b)*s))
        assert 0 < x < y < z and 5*x*y*z == p*(x*y+x*z+y*z)
        upper_counts[mode][str(gap)] = upper_counts[mode].get(str(gap),0)+1
        if gap == limit: peaks[mode].append((k,p))
assert i+1 == len(keys) and upper_counts == report["upperHistograms"]
assert peaks == [[(4225084682,1176517080549721)],[(130039238203,36210726270007381)]]

certs = report["primality"]
proved = set()
def prime(n):
    if n in proved: return
    node = certs[str(n)]
    if n == 2:
        assert not node
    else:
        a = int(node["base"])
        assert n>2 and 1<a<n and pow(a,n-1,n)==1
        fac = [(int(q),e) for q,e in node["factors"]]
        assert len({q for q,e in fac})==len(fac) and math.prod(q**e for q,e in fac)==n-1
        for q,e in fac:
            assert 1 < q < n and isinstance(e,int) and e>0
            prime(q)
            assert math.gcd(pow(a,(n-1)//q,n)-1,n)==1
    proved.add(n)

pairs_tested = []
for mode,cases in enumerate(report["lower"]):
    p = peaks[mode][0][1]
    assert int(cases["extremizer"]["p"]) == p
    assert [r["gap"] for r in cases["eliminated"]] == list(range(4,(69,54)[mode],5))
    count = 0
    for r in cases["eliminated"]:
        f, x = r["gap"],int(r["x"])
        assert 5*x-p == f
        factors = [(int(q),e) for q,e in r["factors"]]
        assert len({q for q,_ in factors})==len(factors) and all(e>0 for _,e in factors)
        assert math.prod(q**e for q,e in factors) == x
        for q,_ in factors: prime(q)
        ds=[math.prod(ys) for ys in itertools.product(*([q**u for u in range(e+1)] for q,e in factors))]
        assert len(ds)==r["divisors"] and len(ds)**2==r["orderedPairs"]
        for a,b in itertools.product(ds, repeat=2):
            assert (a+b)%f and (not mode or (a+p*b)%f)
            count += 1
    pairs_tested.append(count)
assert proved==set(map(int,certs))
print(json.dumps({"rows":len(keys),"weighted_positive_witnesses":2*len(keys),
    "sharp_gaps":[69,54],"sharp_denominator_windows":[14,11],
    "unique_extremizers":[str(z[0][1]) for z in peaks],
    "verified_prime_nodes":len(proved),"negative_ordered_divisor_pairs":pairs_tested,
    "strict_egyptian_decompositions_verified":2*len(keys),"rows_sha256":report["rowsSHA256"]},indent=2))
