"""Cover quartic output indices with one strictly negative internal coefficient."""
from collections import Counter
from fractions import Fraction
from itertools import product
import argparse
import json
from inverse_polynomial import inspect
from search_quadratic import has_square_constant
from fixed_output import decide


def direct_check(f, family):
    """Replay any symbolic hit using ordinary integers and the exact word."""
    records = []
    for k in (10,13,16):
        x = 10**k
        n = sum(v*x**i for i,v in enumerate(f))
        expected = n*(n+1)//2
        root = sum(Fraction(v)*x**i for i,v in enumerate(family["root_low_to_high"]))
        m = (root*root-9)/72
        assert m.denominator == 1
        word = str(m.numerator)
        assert len(word) == family["length_slope"]*k + family["length_offset"]
        actual = int("".join(str(abs(int(r)-int(s))) for r,s in zip(word,word[1:])) or "0")
        assert actual == expected
        records.append({"k":k,"input":word,"output":str(actual)})
    return records


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bound",type=int)
    parser.add_argument("max_constant",type=int)
    parser.add_argument("--audit",action="store_true")
    args = parser.parse_args()
    w, ec = args.bound, args.max_constant
    counts = Counter()
    search = Counter()
    hits = []
    for e in range(ec+1):
        viable = has_square_constant(e)
        for b, c, d in product(range(1,w+1), repeat=3):
            # Exact coefficientwise requirements for 2Q=f^2+f.
            if d*d < (2*e+1)*c or (2*e+1)*b < 2*c*d:
                continue
            low = max(1,(b*c+d-1)//d)
            high = min(w,(b*b)//(2*c))
            if high<low:
                continue
            counts["nonnegative_output"] += high-low+1
            if not viable:
                continue
            for a in range(low,high+1):
                f = [e,d,-c,b,a]
                counts["constant_passed_indices"] += 1
                params = dict(enumerate(f))
                if args.audit:
                    # Independent digit-by-digit implementation, no convolution walk.
                    from audit_inverse import inspect as audit
                    audit(list(params.items()),search)
                else:
                    local_hits = []
                    inspect(params,search,local_hits)
                    if not local_hits:
                        continue
                    q = [Fraction(0) for _ in range(9)]
                    for i,value in enumerate(f):
                        q[i] += Fraction(value,2)
                        for j,other in enumerate(f):
                            q[i+j] += Fraction(value*other,2)
                    for fam in decide(q)["families"]:
                        hits.append({"index":f,"family":fam,"direct_replay":direct_check(f,fam)})
    print(json.dumps({"bound":w,"max_constant":ec,"raw_indices":(ec+1)*w**4,
                      "implementation":"independent" if args.audit else "convolution",
                      "counts":dict(counts),"search":dict(search),"verified_hits":hits},indent=2))


if __name__ == "__main__":
    main()
