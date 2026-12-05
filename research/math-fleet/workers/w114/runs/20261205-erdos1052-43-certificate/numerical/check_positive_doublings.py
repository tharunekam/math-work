"""Compare the monotone integer price scan with every exact rational charge in the positive W114 forest."""
import argparse
import gzip
import hashlib
import json
import math
from fractions import Fraction
from pathlib import Path
import re

PRIM = 62423262560583236445063884922828353479917350883776658339787671187864303340718122976851763739386728349367658265960803748319242442708370014514271302946930727872656968737135830828274115079532598206619134320445
EXPECTED = "7942d5a1596d940563df5e39507669be70f31721"

def composite(q):
    if q <= 1:
        return True
    if q > 13 and any(q % f == 0 for f in (3, 5, 7, 11, 13)):
        return True
    if q > 499 and math.gcd(q, PRIM) != 1:
        return True
    if q < 2**128 and (q <= 499 or q > 249001):
        return any(q > a and pow(a, q-1, q) != 1 for a in (2, 3))
    return False

def hinted_classifier(source):
    def array(name):
        pattern = rf"private def {name} : Array ℕ := #\[(.*?)\]"
        values = re.search(pattern,source,re.S).group(1)
        return [int(x.strip(),0) for x in values.split(",") if x.strip()]
    bins, bits_a, bits_b = map(array, ("w47FactorBins","w47BloomA","w47BloomB"))
    assert (len(bins),len(bits_a),len(bits_b)) == (251,255,254)
    def bit(table,mod,q):
        k = q%mod
        return (table[k//128] >> (k%128)) & 1
    def test(q):
        if q > 13 and any(q%f == 0 for f in (3,5,7,11,13)):
            return True
        g = math.gcd(q, PRIM*bins[q%251])
        if 1 < g < q:
            return True
        return (q <= 1 or g == q or (bit(bits_a,32611,q) and bit(bits_b,32423,q))) and composite(q)
    return test

def audit(raw,comp=composite):
    assert hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest() == EXPECTED
    counts = dict(nonterminal_rows=0, base_quantifier_triples=0, rational_comparisons=0,
                  initial_sequences=0, fast_doublings_visited=0, fast_composite_calls=0,
                  horizon_exits=0, price_exits=0)
    for line in gzip.decompress(raw).splitlines():
        row = json.loads(line)
        w = row["witness"]
        if w.get("terminal"):
            continue
        st = row["state"]
        counts["nonterminal_rows"] += 1
        z, H, M, r = (int(w[k]) for k in ("z","H","scale","rate"))
        subsets = [(1,0)]
        for x,a in zip(map(int, st["X"]), map(int, w["costs"]), strict=True):
            subsets += [(x*p,s+a) for p,s in subsets if x*p <= H+1]
        fuel = (H+1).bit_length()
        for j in range(st["c"]+1):
            for p,s in subsets:
                counts["base_quantifier_triples"] += fuel
                if j == 0 and p == 1:
                    continue
                price = j*r+s
                v0 = 2*3**j*p
                frac = Fraction(price,M)
                for k in range(1,fuel):
                    q = (v0 << (k-1))-1
                    if z <= q <= H:
                        counts["rational_comparisons"] += 1
                        cheap = 2*M <= price*(q-1)
                        assert cheap == (Fraction(2,q-1) <= frac)
                        assert cheap or comp(q), (st,q)
                counts["initial_sequences"] += 1
                v = v0
                for _ in range(fuel):
                    counts["fast_doublings_visited"] += 1
                    q = v-1
                    if H < q:
                        counts["horizon_exits"] += 1
                        break
                    if 2*M <= price*(q-1):
                        counts["price_exits"] += 1
                        break
                    if z <= q:
                        counts["fast_composite_calls"] += 1
                        assert comp(q), (st,q)
                    v *= 2
    assert counts == {
        "nonterminal_rows":3267, "base_quantifier_triples":3456928,
        "rational_comparisons":595760, "initial_sequences":103697,
        "fast_doublings_visited":617733, "fast_composite_calls":153029,
        "horizon_exits":19300, "price_exits":84397,
    }
    return {"input_git_blob":EXPECTED, **counts}

if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("positive_jsonl_gz", type=Path)
    p.add_argument("--zero-three", type=Path, help="Use the factor-bin and Bloom hints from the given Lean source")
    args = p.parse_args()
    check = hinted_classifier(args.zero_three.read_text()) if args.zero_three else composite
    print(json.dumps(audit(args.positive_jsonl_gz.read_bytes(),check),indent=2,sort_keys=True))
